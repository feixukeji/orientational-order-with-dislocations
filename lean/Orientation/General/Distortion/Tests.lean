import Orientation.General.Distortion.Transfer
import Orientation.General.Triangular
import Orientation.General.Sublattice
import Orientation.Square.Phase

/-! Scalar stress functionals on the incident array, and the two
reindexings of the triangular comparison used by the fixed models. -/
noncomputable section
open Finset Real MeasureTheory
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region} {α D T M : ℝ}

def loadSum {ι : Type} (g : Geometry) (Λ : Region) (A : Finset ι) (e : ι → Bond) (s : ι → ℝ) :
    ArrayAt g Λ →ₗ[ℝ] ℝ := ∑ i ∈ A, s i • extension g Λ (e i)

lemma loadSum_bound {ι : Type} {A : Finset ι} {e : ι → Bond}
    (he : Function.Injective e) (ha : ∀ i ∈ A, e i ∈ bonds g (.fixed Λ))
    (s : ι → ℝ) (X : ArrayAt g Λ) :
    loadSum g Λ A e s X ^ 2 ≤ (∑ i ∈ A, s i ^ 2) * springForm g Λ X := by
  have hs : A.image e ⊆ bonds g (.fixed Λ) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ha i hi
  have ht : ∑ i ∈ A.image e, extension g Λ i X ^ 2 ≤ springForm g Λ X := by
    rw [springForm_eq]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  rw [sum_image he.injOn] at ht
  simp only [loadSum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact (sum_mul_sq_le_sq_mul_sq A s (fun i => extension g Λ (e i) X)).trans
    (mul_le_mul_of_nonneg_left ht (sum_nonneg fun _ _ => sq_nonneg _))

lemma loadSum_array {ι : Type} {A : Finset ι} {e : ι → Bond}
    (ha : ∀ i ∈ A, e i ∈ bonds g (.fixed Λ)) (s : ι → ℝ) (p : FixedDraw g Λ) :
    loadSum g Λ A e s (array p) =
      ∑ i ∈ A, s i * dot (vector g (e i).2) (field g Λ p (e i)) := by
  simp only [loadSum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro i hi
  have hh : arrayField (array p) (e i) = field g Λ p (e i) :=
    array_on p _ _ ((bond_mem _).mp (ha _ hi)).1
  simp only [extension,LinearMap.coe_mk,AddHom.coe_mk,hh]

def fieldObs {ι : Type} (A : Finset ι) (e : ι → Bond) (G : ι → V) (p : FixedDraw g Λ) :=
  ∑ i ∈ A, dot (G i) (field g Λ p (e i))

lemma observable_field {ι : Type} (A : Finset ι) (e : ι → Bond) (G : ι → V)
    (he : ∀ i ∈ A, (e i).2 ∈ dirs g) :
    Observable (fieldObs (g := g) (Λ := Λ) A e G) := by
  constructor
  · apply Finset.measurable_fun_sum
    intro i _
    have h := measurable_field g Λ (e i)
    exact (measurable_const.mul h.fst).add (measurable_const.mul h.snd)
  · rintro _ ⟨m,rfl⟩ p
    exact sum_congr rfl fun i hi => congrArg (dot (G i)) (field_gauge m p _ (he i hi))
  · intro p q
    rw [fieldObs,fieldObs,fieldObs,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp [field_sub,dot]
    ring

lemma bond_dir_mem (g : Geometry) (e : Edge) : (Square.bond e).2 ∈ dirs g := by
  obtain ⟨x,i⟩ := e
  cases g <;> fin_cases i <;> simp [dirs]

lemma image_active (g : Geometry) (Λ : Region) (e : Edge) (he : e ∈ edges Λ) :
    Square.bond e ∈ bonds g (.fixed Λ) := by
  cases g
  · exact (tri_active _ _).mpr he
  · exact (Square.active_iff _ _).mpr he

def oldDraw (g : Geometry) (Λ : Region) : FixedDraw g Λ → Sample Λ :=
  match g with
  | .tri => toTri
  | .square => Square.triSample

def stretchFactor : Geometry → ℝ
  | .tri => 1
  | .square => 3

lemma old_elong (p : FixedDraw g Λ) (e : Edge) :
    Joint.elong (oldDraw g Λ p) e = stretchFactor g *
      dot (vector g (Square.bond e).2) (field g Λ p (Square.bond e)) := by
  cases g
  · have hv : vector .tri (Square.bond e).2 = dir e := Square.dir_bond e
    simp only [oldDraw,stretchFactor,Joint.elong,P,tri_B,hv,one_mul]
  · exact Square.elong_eq _ _

def oldLoad (g : Geometry) (Λ : Region) (s : Edge → ℝ) :=
  loadSum g Λ (edges Λ) Square.bond (stretchFactor g • s)

lemma oldLoad_bound (s : Edge → ℝ) (X : ArrayAt g Λ) :
    oldLoad g Λ s X ^ 2 ≤ (stretchFactor g ^ 2 * extensionCost Λ s) * springForm g Λ X := by
  have hh := loadSum_bound Square.bond_injective (image_active g Λ) (stretchFactor g • s) X
  rw [← show extensionCost Λ (stretchFactor g • s) = ∑ i ∈ edges Λ,
    (stretchFactor g • s) i ^ 2 from rfl,extensionCost_scale] at hh
  exact hh

lemma oldLoad_eq (s : Edge → ℝ) (h : Face → V) (p : FixedDraw g Λ) :
    Joint.obs s h (oldDraw g Λ p) =
      Joint.obs 0 h (oldDraw g Λ p) + oldLoad g Λ s (array p) := by
  rw [Joint.obs_eq,Joint.obs_eq,oldLoad,loadSum_array (image_active _ _)]
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,old_elong,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm (s _) (stretchFactor g),← mul_assoc]
  ring

/-- The comparison for a pure triangular face test, with the appropriate
reciprocal lattice for the geometry. -/
def faceTransform : Geometry → (Face → V) → (Face → V)
  | .tri => id
  | .square => fun h => Square.backTest ∘ h

def FaceReference (g : Geometry) (α D T : ℝ) : Prop :=
  ∀ (Λ : Region) (h : Face → V) (H : ℝ), phaseBudget Λ (faceTransform g h) H →
    ∀ w : Core, coreOK g 1 w → ∀ b : ℝ, 0 < b → T ≤ b →
    ∀ N : ℕ, ∀ p : Fin N → FixedDraw g Λ,
    Joint.Compare (fun i j => density g (.fixed Λ) (referenceLaw g) w b 0 0 0 (p i-p j))
      (fun i => Joint.obs 0 h (oldDraw g Λ (p i))) (D * exp (-α*b) * H)

lemma FaceReference.resolve (hr : FaceReference g α D T) (hd : 0 < D)
    {s : Edge → ℝ} {h : Face → V} {H : ℝ} {u : FixedDraw g Λ → ℝ}
    (hu : ∀ p, u p = Joint.obs s h (oldDraw g Λ p))
    (hh : phaseBudget Λ (faceTransform g h) H) (hb : H ≤ M)
    (hs : stretchFactor g ^ 2 * extensionCost Λ s ≤ M) : Resolved α D T u M := by
  have hm := (Square.budget_nonneg hh).trans hb
  refine ⟨hm,fun p => Joint.obs 0 h (oldDraw g Λ p),oldLoad g Λ s,fun X => ?_,
    fun p => (hu p).trans (oldLoad_eq s h p),?_⟩
  · have hpos : 0 ≤ springForm g Λ X := by
      rw [springForm_eq]
      exact sum_nonneg fun _ _ => sq_nonneg _
    exact (oldLoad_bound s X).trans (mul_le_mul_of_nonneg_right hs hpos)
  · intro w hw b hb' ht N p
    exact (hr Λ h H hh w hw b hb' ht N p).weaken (mul_le_mul_of_nonneg_left hb (by positivity))

end Orientation.Ext.Range

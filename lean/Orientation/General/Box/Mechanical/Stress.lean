import Orientation.General.Box.Joint
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Represent a functional on closed arrays by a stress on the active
bonds. Only the image of the scalar extension map is finite dimensional.
The closed arrays themselves are defined on the entire cover. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Mechanical

section
variable {ι E : Type} [AddCommGroup E] [Module ℝ E]

private def pairing (A : Finset ι) (W : Submodule ℝ (↥A → ℝ)) :
    W →ₗ[ℝ] W →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => ∑ i : ↥A, x.val i * y.val i
      map_add' := by intro y z; simp [mul_add,sum_add_distrib]
      map_smul' := by intro r y; simp [mul_sum,mul_left_comm] }
  map_add' := by intro x y; ext z; simp [add_mul,sum_add_distrib]
  map_smul' := by intro r x; ext z; simp [mul_assoc,mul_sum]

private lemma pairing_onto (A : Finset ι) (W : Submodule ℝ (↥A → ℝ)) :
    Function.Surjective (pairing A W) := by
  have hd : Module.finrank ℝ W = Module.finrank ℝ (W →ₗ[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
  intro x y h
  have he : pairing A W (x-y) (x-y) = 0 := by
    rw [map_sub (pairing A W),h,sub_self,LinearMap.zero_apply]
  change ∑ i : ↥A, (x-y).val i * (x-y).val i = 0 at he
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext i
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => mul_self_nonneg _)).mp he i (mem_univ _))

theorem represent (A : Finset ι) (P : E →ₗ[ℝ] (↥A → ℝ)) (φ : E →ₗ[ℝ] ℝ)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x, φ x ^ 2 ≤ M * ∑ i : ↥A, P x i ^ 2) :
    ∃ s : ι → ℝ, (∑ i ∈ A, s i ^ 2) ≤ M ∧
      ∀ x : E, ∑ i : ↥A, s i.val * P x i = φ x := by
  classical
  obtain ⟨q,hq⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have hi (y : LinearMap.range P) : P (q y) = y.val := by
    have h : P.rangeRestrict (q y) = y := DFunLike.congr_fun hq y
    exact congrArg Subtype.val h
  obtain ⟨y,hy⟩ := pairing_onto A (LinearMap.range P) (φ.comp q)
  have he (x : E) : ∑ i : ↥A, y.val i * P x i = φ x := by
    change pairing A (LinearMap.range P) y (P.rangeRestrict x) = _
    rw [hy,LinearMap.comp_apply]
    apply sub_eq_zero.mp
    have h := hb (q (P.rangeRestrict x) - x)
    have hp : P (q (P.rangeRestrict x)) = P x := hi _
    rw [map_sub P,hp,sub_self,map_sub φ] at h
    exact sq_eq_zero_iff.mp (le_antisymm (by simpa using h) (sq_nonneg _))
  have hn : ∑ i : ↥A, y.val i ^ 2 ≤ M := by
    have h := hb (q y)
    rw [← he,hi] at h
    simp only [← pow_two] at h
    have hz : 0 ≤ ∑ i : ↥A, y.val i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rcases hz.eq_or_lt with hz|hz
    · exact hz ▸ hm
    · rw [pow_two (∑ i : ↥A, y.val i ^ 2)] at h
      exact le_of_mul_le_mul_right h hz
  refine ⟨fun i => if h : i ∈ A then y.val ⟨i,h⟩ else 0,?_,fun x => ?_⟩
  · rw [← sum_attach]
    simpa using hn
  · simpa using he x

end

def Closed (g : Geometry) (D : Domain) (X : Field) : Prop :=
  ∀ x ∈ cells D, ∀ i ∈ triangles g, circuit (X ∘ rep D) x i = 0

def closedSpace (g : Geometry) (D : Domain) : Submodule ℝ Field where
  carrier := {X | Closed g D X}
  zero_mem' := by
    intro x _ i _
    simp [circuit]
  add_mem' := by
    intro X Y hX hY x hx i hi
    have he : circuit ((X+Y) ∘ rep D) x i =
        circuit (X ∘ rep D) x i + circuit (Y ∘ rep D) x i := by
      simp only [circuit,Function.comp_apply,Pi.add_apply]
      split_ifs <;> abel
    rw [he,hX x hx i hi,hY x hx i hi,add_zero]
  smul_mem' := by
    intro t X hX x hx i hi
    change circuit (t • (X ∘ rep D)) x i = 0
    simp only [circuit,Pi.smul_apply]
    have h := congrArg (fun v : V => t • v) (hX x hx i hi)
    simp only [circuit,smul_zero] at h
    split_ifs at * <;> simpa [smul_sub,smul_add] using h

def extension (g : Geometry) (D : Domain) : closedSpace g D →ₗ[ℝ] (↥(bonds g D) → ℝ) where
  toFun X := fun e => dot (vector g e.val.2) (X.val e)
  map_add' := by intro x y; funext e; simp [dot]; ring
  map_smul' := by intro t x; funext e; simp [dot]; ring

def extSq (g : Geometry) (D : Domain) (X : Field) :=
  ∑ e ∈ bonds g D, dot (vector g e.2) (X e) ^ 2

def stressSq (g : Geometry) (D : Domain) (s : Bond → ℝ) :=
  ∑ e ∈ bonds g D, s e ^ 2

def stressField (g : Geometry) (s : Bond → ℝ) (e : Bond) := s e • vector g e.2

def normSq (g : Geometry) (D : Domain) (X : Field) := ∑ e ∈ bonds g D, sq (X e)

def work (g : Geometry) (D : Domain) (F X : Field) :=
  ∑ e ∈ bonds g D, dot (F e) (X e)

def workL (g : Geometry) (D : Domain) (F : Field) : Field →ₗ[ℝ] ℝ where
  toFun := work g D F
  map_add' := by
    intro X Y
    simp only [work,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp [dot]; ring
  map_smul' := by
    intro t X
    simp only [work,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by simp [dot]; ring

lemma stress_work (g : Geometry) (D : Domain) (s : Bond → ℝ) (X : Field) :
    work g D (stressField g s) X =
      ∑ e ∈ bonds g D, s e * dot (vector g e.2) (X e) := by
  exact sum_congr rfl fun _ _ => by simp [stressField,dot]; ring

variable {g : Geometry} {D : Domain} {M : ℝ}

theorem stress_representation (φ : Field →ₗ[ℝ] ℝ) (hm : 0 ≤ M)
    (hφ : ∀ X, Closed g D X → φ X ^ 2 ≤ M * extSq g D X) :
    ∃ s : Bond → ℝ, stressSq g D s ≤ M ∧
      ∀ X, Closed g D X → work g D (stressField g s) X = φ X := by
  have hh (X : closedSpace g D) :
      (φ.comp (closedSpace g D).subtype) X ^ 2 ≤
        M * ∑ e : ↥(bonds g D), extension g D X e ^ 2 := by
    have h := hφ X.val X.property
    rw [extSq,← sum_attach] at h
    simpa [extension] using h
  obtain ⟨s,hs,he⟩ := represent (bonds g D) (extension g D) (φ.comp (closedSpace g D).subtype) hm hh
  refine ⟨s,hs,fun X hx => ?_⟩
  rw [stress_work,← sum_attach]
  simpa [extension] using he ⟨X,hx⟩

end Orientation.Ext.Mechanical

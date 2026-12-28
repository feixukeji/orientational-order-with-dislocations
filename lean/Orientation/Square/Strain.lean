import Orientation.Square.Direction
import Orientation.General.SquareNormalization

/-! The affine spring observable has a pure face representation. Its cost
is bounded by the squared symmetric part, uniformly in the fixed set. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Square

variable {ν : Dir → ℝ}

def affineLoad (ν : Dir → ℝ) (F : Strain) (i : Dir) : V :=
  (spring ν i * dot (vector .square i) (affine .square F i)) • vector .square i

lemma affineLoad_dot (hν : ∀ i, 0 < ν i) (F : Strain) (i : Dir) (u : V) :
    dot (affineLoad ν F i) u =
      projection .square ν i (affine .square F i) * projection .square ν i u := by
  rw [projection,projection,div_mul_div_comm,mul_mul_mul_comm (√(ν i)) _ (√(ν i)),
    ← pow_two,← pow_two,Real.sq_sqrt (hν i).le,Real.sq_sqrt (length_pos i).le]
  simp [affineLoad,spring,dot]
  ring

lemma action_sq (F : Strain) (u : V) :
    dot u (action F u) ^ 2 ≤ sq u ^ 2 * symSq F := by
  let r := (F 0 1 + F 1 0)/2
  let p : V := (F 0 0,r)
  let q : V := (r,F 1 1)
  have he : dot u (action F u) = dot u (dot p u,dot q u) := by
    simp [p,q,r,dot,action]
    ring
  have hs : sq p + sq q = symSq F := by
    simp [p,q,r,sq,dot,symSq,Fin.sum_univ_two]
    ring
  have hv : sq (dot p u,dot q u) ≤ symSq F * sq u := by
    rw [← hs,add_mul]
    simpa only [sq,dot,pow_two] using add_le_add (sq_dot_le p u) (sq_dot_le q u)
  rw [he]
  apply (sq_dot_le _ _).trans
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg' u)).trans_eq (by ring)

lemma affineLoad_sq (ν : Dir → ℝ) (F : Strain) (i : Dir) :
    sq (affineLoad ν F i) ≤ 2 * ν i ^ 2 * symSq F := by
  have hp := length_pos i
  have hq : sq (vector .square i) ≤ 2 := by
    fin_cases i <;> norm_num [sq,dot]
  have hs : 0 ≤ ν i ^ 2 * symSq F := mul_nonneg (sq_nonneg _) (sym_nonneg F)
  rw [affineLoad,sq_scale,mul_pow,affine]
  calc
    _ ≤ spring ν i ^ 2 * (sq (vector .square i)^2 * symSq F) * sq (vector .square i) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (action_sq F _) (sq_nonneg _)) hp.le
    _ = ν i ^ 2 * symSq F * sq (vector .square i) := by
      rw [spring]
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hq hs).trans_eq (by ring)

lemma strainWork_eq (hν : ∀ i, 0 < ν i) {Λ : Region} (F : Strain) (p : FixedDraw Λ) :
    Ext.strainWork .square (.fixed Λ) (.springs ν) F (state p) =
      ∑ e ∈ active Λ, dot (affineLoad ν F e.2) (raw .square (state p) e) := by
  rw [Ext.strainWork,fixed_distortion,work]
  exact sum_congr rfl fun e _ => (affineLoad_dot hν F e.2 _).symm

def strainConstant (ν : Dir → ℝ) := 2600 * ∑ i, ν i ^ 2

lemma strainConstant_pos (hν : ∀ i, 0 < ν i) : 0 < strainConstant ν :=
  mul_pos (by norm_num) (sum_pos (fun i _ => pow_pos (hν i) _) univ_nonempty)

theorem strain_phase_bound (hν : ∀ i, 0 < ν i) (Λ : Region) (F : Strain) :
    ∃ (h g : Face → V) (H : ℝ), 0 ≤ H ∧
      (∀ p : FixedDraw Λ, Ext.strainWork .square (.fixed Λ) (.springs ν) F (state p) =
        phase 0 h g p) ∧
      (∀ t : ℝ, phaseBudget Λ (faceMap ∘ (t • h)) (t^2*H)) ∧
      H + siteCost Λ g ≤ strainConstant ν * Λ.card * symSq F := by
  let K := 2 * (∑ i, ν i ^ 2) * symSq F
  have hk (i : Dir) : sq (affineLoad ν F i) ≤ K := by
    apply (affineLoad_sq ν F i).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => ν j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
      (by norm_num)) (sym_nonneg F)
  obtain ⟨h,g,H,hH,he,hb,hc⟩ := direction_phase Λ _ hk
  refine ⟨h,g,H,hH,fun p => (strainWork_eq hν F p).trans (he p),hb,hc.trans_eq ?_⟩
  unfold K strainConstant
  ring

theorem strain_phase (hν : ∀ i, 0 < ν i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Region) (F : Strain),
    ∃ (h g : Face → V) (H : ℝ), 0 ≤ H ∧
      (∀ p : FixedDraw Λ, Ext.strainWork .square (.fixed Λ) (.springs ν) F (state p) =
        phase 0 h g p) ∧
      (∀ t : ℝ, phaseBudget Λ (faceMap ∘ (t • h)) (t^2*H)) ∧
      H + siteCost Λ g ≤ C * Λ.card * symSq F :=
  ⟨strainConstant ν,strainConstant_pos hν,strain_phase_bound hν⟩

end Orientation.Ext.Square

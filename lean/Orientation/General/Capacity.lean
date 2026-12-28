import Orientation.General.Translation

/-! Cost of a logarithmic displacement for finite-range interactions.
The row estimate is unchanged by an arbitrary translation of its support. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Range
variable {g : Geometry} {Λ : Region}

def normBound (g : Geometry) (K : Kernel) :=
  1 + ∑ z ∈ K.support, ∑ i ∈ dirs g, ∑ j ∈ dirs g, ∑ l, ∑ m, |K.block z i j l m|

lemma normBound_pos (g : Geometry) (K : Kernel) : 0 < normBound g K :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

lemma coord_sq (v : V) (l : Axis) : coord v l ^ 2 ≤ sq v := by
  unfold coord sq dot
  split <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]

lemma test_row (g : Geometry) (Λ : Region) (x : T) (n : ℕ) (v : V) (i : Dir) (l : Axis)
    (z : T) :
    ∑ y ∈ tails g Λ,
      coord (arrayField (testArray g Λ (testDisp x n v)) (y+z,i)) l ^ 2 ≤
      600 * n * sq v := by
  let A := tails g Λ
  have hu := Square.profile_direction x n (A.image fun y => y+z) i
  rw [sum_image (by intro u _ w _ h; simpa using h : Set.InjOn (fun y => y+z) ↑A)] at hu
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (sq_nonneg' _))
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  by_cases he : (y+z,i) ∈ bonds g (.fixed Λ)
  · apply (coord_sq _ _).trans
    simp only [arrayField,he,↓reduceDIte,testArray,inc,testDisp,← sub_smul,Square.sq_scale]
    exact le_rfl
  · rw [outside _ _ he]
    simpa [coord] using mul_nonneg (sq_nonneg (inc (profile x n) (y+z,i))) (sq_nonneg' v)

lemma cross (u v r : ℝ) : u*r*v ≤ |r|/2 * (u^2+v^2) := by
  rw [abs_eq_max_neg]
  rcases le_total r (-r) with h|h
  · rw [max_eq_right h]
    linarith only [mul_nonneg (by linarith : 0 ≤ -r) (sq_nonneg (u+v))]
  · rw [max_eq_left h]
    linarith only [mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg (u-v))]

theorem profile_form (g : Geometry) (K : Kernel) (Λ : Region) (x : T) (n : ℕ) (v : V) :
    elasticForm g Λ K (testArray g Λ (testDisp x n v)) ≤
      normBound g K * (600*n*sq v) := by
  let X := arrayField (testArray g Λ (testDisp x n v))
  rw [elasticForm_eq,← energy_expand,normBound,add_mul,one_mul]
  have h₀ := sq_nonneg' v
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  simp only [sum_mul]
  refine sum_le_sum fun z _ => sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_le_sum fun l _ => sum_le_sum fun m _ => ?_
  let r := K.block z i j l m
  apply (sum_le_sum (s := tails g Λ) fun y _ =>
    cross (coord (X (y,i)) l) (coord (X (y+z,j)) m) r).trans
  rw [← mul_sum,sum_add_distrib]
  have hi := test_row g Λ x n v i l 0
  simp only [add_zero] at hi
  have hj := test_row g Λ x n v j m z
  apply (mul_le_mul_of_nonneg_left (add_le_add hi hj)
    (by positivity : 0 ≤ |r|/2)).trans_eq
  unfold r
  ring

end Orientation.Ext.Range

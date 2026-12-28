import Orientation.Square.Translation
import Orientation.PositionUpper

/-! The dyadic profile controls both diagonals: the falling diagonal is
already a triangular edge, and the rising one uses a two-edge path. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Square

variable {ν : Dir → ℝ}

def springSum (ν : Dir → ℝ) := ∑ i, ν i

lemma springSum_pos (hν : ∀ i, 0 < ν i) : 0 < springSum ν :=
  sum_pos (fun i _ => hν i) univ_nonempty

lemma projection_bound (hν : ∀ i, 0 < ν i) (i : Dir) (u : V) :
    projection .square ν i u ^ 2 ≤ ν i * sq u := by
  rw [projection,div_pow,mul_pow,Real.sq_sqrt (hν i).le,Real.sq_sqrt (length_pos i).le,
    div_le_iff₀ (length_pos i)]
  exact (mul_le_mul_of_nonneg_left (sq_dot_le _ _) (hν i).le).trans_eq (by ring)

private lemma profile_row (x : T) (n : ℕ) (L : Region) (z : T) (i : Fin 3) :
    ∑ y ∈ L, bondCost (profile x n) (y+z,i) ≤ 150 * n := by
  have hi : Function.Injective (fun y : T => (y+z,i)) := by intro y u h; simpa using h
  have h := profile_cost x n (L.image (fun y => (y+z,i)))
  rw [totalCost,sum_image hi.injOn] at h
  exact h

lemma profile_direction (x : T) (n : ℕ) (L : Region) (i : Dir) :
    ∑ y ∈ L, inc (profile x n) (y,i) ^ 2 ≤ 600 * n := by
  have h₀ : ∑ y ∈ L, inc (profile x n) (y,0) ^ 2 ≤ 150 * n := by
    simpa [inc,step,bondCost,head,tail] using profile_row x n L 0 0
  have h₁ (z : T) : ∑ y ∈ L, inc (profile x n) (y+z,1) ^ 2 ≤ 150 * n := by
    simpa [inc,step,bondCost,head,tail] using profile_row x n L z 1
  have hsmall : (150:ℝ) * n ≤ 600 * n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  fin_cases i
  · exact h₀.trans hsmall
  · simpa using (h₁ 0).trans hsmall
  · apply le_trans _ hsmall
    simpa [inc,step,bondCost,head,tail,← sub_eq_add_neg,
      show ∀ y : T, y+(b-a) = y-a+b from fun _ => by abel] using profile_row x n L (-a) 2
  · have he (y : T) : inc (profile x n) (y,3) =
        inc (profile x n) (y,0) + inc (profile x n) (y+a,1) := by
      simp [inc,step,← add_assoc]
    have hh (y : T) : inc (profile x n) (y,3) ^ 2 ≤
        2 * inc (profile x n) (y,0) ^ 2 + 2 * inc (profile x n) (y+a,1) ^ 2 := by
      rw [he]
      linarith only [sq_nonneg (inc (profile x n) (y,0) - inc (profile x n) (y+a,1))]
    apply (sum_le_sum (s := L) fun y _ => hh y).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith only [h₀,h₁ a]

lemma test_stiffness (hν : ∀ i, 0 < ν i) (Λ : Region) (x : T) (n : ℕ) (v : V) :
    stiffness Λ ν (testDisp x n v) ≤ 600 * springSum ν * n * sq v := by
  let L := (active Λ).image Prod.fst
  have hs : active Λ ⊆ L ×ˢ (univ : Finset Dir) :=
    fun e he => mem_product.mpr ⟨mem_image_of_mem _ he,mem_univ _⟩
  have he (e : Bond) : inc (testDisp x n v) e = inc (profile x n) e • v := by
    simp [inc,testDisp,sub_smul]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
  rw [sum_product,sum_comm,springSum,mul_sum,sum_mul,sum_mul]
  apply sum_le_sum
  intro i _
  have hp (y : T) : projection .square ν i (inc (testDisp x n v) (y,i)) ^ 2 ≤
      (ν i * sq v) * inc (profile x n) (y,i) ^ 2 := by
    apply (projection_bound hν i _).trans
    rw [he]
    exact le_of_eq (by simp [sq,dot]; ring)
  apply (sum_le_sum (s := L) fun y _ => hp y).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (profile_direction x n L i)
    (mul_nonneg (hν i).le (sq_nonneg' v))).trans_eq (by ring)

lemma distance_le_radius (x y : T) : distance .square x y ≤ 2 * radius x y := by
  rw [distance,radius,← lat_sub]
  generalize x-y = m
  apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (sq_nonneg' _),mul_pow,Real.sq_sqrt (sq_nonneg' _),lattice_square]
  simp [point,phys,sq,dot]
  nlinarith [sq_nonneg ((m.1:ℝ)+m.2)]

lemma distance_symm (x y : T) : distance .square y x = distance .square x y := by
  simp [distance,point_sub,sq,dot]
  congr 1
  ring

end Orientation.Ext.Square

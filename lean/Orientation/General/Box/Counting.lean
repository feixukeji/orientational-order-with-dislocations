import Orientation.General.Box.Selection

/-! The strides in the two packing sums are independent of the stopping
rule. The final value may exceed the diameter scale in a free box. -/
noncomputable section
open Finset
namespace Orientation.Ext.Grid
open Joint

variable (G : Grid) (S : Finset Face)

lemma fees_mono {i j : ℕ} (h : i ≤ j) : G.fees S i ≤ G.fees S j :=
  sum_le_sum_of_subset (range_mono h)

lemma fees_le (i : ℕ) : G.fees S i ≤ i * S.card := by
  calc
    _ ≤ ∑ _ ∈ range i, S.card := sum_le_sum fun j _ => G.num_le S j
    _ = _ := by simp

lemma rectangles (a b : ℕ) :
    G.fees S a + b * G.num S (a+b) ≤ G.fees S (a+b) ∧
    G.fees S (a+b) ≤ G.fees S a + b * G.num S a := by
  unfold fees
  rw [sum_range_add]
  have hh : ∀ n, ∑ _ ∈ range b, G.num S n = b * G.num S n := by simp
  constructor
  · rw [← hh]
    exact Nat.add_le_add_left (sum_le_sum fun i hi => G.num_anti S
      (Nat.add_le_add_left (mem_range.mp hi).le _)) _
  · rw [← hh]
    exact Nat.add_le_add_left (sum_le_sum fun i _ => G.num_anti S (by omega)) _

private lemma outer_sum (k n : ℕ) :
    G.fees S (k+26+18*n) ≤ G.fees S (k+26) +
      18 * ∑ t ∈ range n, G.num S (k+18*t+26) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← add_assoc,sum_range_succ,mul_add,← add_assoc]
    apply (G.rectangles S _ 18).2.trans
    rw [show k+18*n+26 = k+26+18*n by omega]
    exact Nat.add_le_add_right ih _

private lemma inner_sum (n : ℕ) :
    12 * ∑ t ∈ range n, G.num S (12*t) ≤ 12 * S.card + G.fees S (12*n) := by
  have aux (m : ℕ) : 12 * ∑ t ∈ range (m+1), G.num S (12*t) ≤
      12 * S.card + G.fees S (12*m) := by
    induction m with
    | zero => simpa [fees] using Nat.mul_le_mul_left 12 (G.num_le S 0)
    | succ m ih =>
      rw [sum_range_succ,mul_add,Nat.mul_succ]
      have h := (G.rectangles S (12*m) 12).1
      omega
  exact (Nat.mul_le_mul_left 12 (sum_le_sum_of_subset (range_mono (Nat.le_succ n)))).trans
    (aux n)

theorem count_tests (k : ℕ) (b : Block) :
    G.totalFee k b ≤ (4*k+5000) * (b.S.card + G.countAt k b) := by
  let n := G.order b / 12
  let L := G.totalFee k b
  let M := G.countAt k b
  let I := ∑ t ∈ range n, G.num b.S (12*t)
  let O := ∑ t ∈ range n, G.num b.S (k+18*t+26)
  have hm : 2*O ≤ M+I := by
    unfold O M I countAt events
    rw [card_sigma,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun t _ => G.center_count b.S k t
  have hi : 12*I ≤ 12*b.S.card + L := by
    apply (G.inner_sum b.S n).trans
    exact Nat.add_le_add_left (G.fees_mono b.S (by unfold last freeze n; omega)) _
  have ho : L ≤ (k+44)*b.S.card + 18*O := by
    have ht : G.last k b+1 ≤ k+26+18*n+18 := by unfold last freeze n; omega
    apply (G.fees_mono b.S ht).trans
    apply (G.rectangles b.S _ 18).2.trans
    have hu : G.fees b.S (k+26+18*n) ≤ G.fees b.S (k+26)+18*O := G.outer_sum b.S k n
    have h₁ := G.fees_le b.S (k+26)
    have h₂ := G.num_le b.S (k+26+18*n)
    rw [add_mul] at h₁ ⊢
    omega
  change L ≤ (4*k+5000)*(b.S.card+M)
  rw [add_mul] at ho
  nlinarith only [hi,ho,hm,Nat.zero_le (k*M),Nat.zero_le M,Nat.zero_le b.S.card]

theorem order_fee {b : Block} (k : ℕ) (hb : b.S.Nonempty) :
    G.order b ≤ G.totalFee k b :=
  (freeze_ge k (G.order b)).trans ((Nat.le_succ _).trans (G.fees_ge hb _))

variable {G}
lemma final_bounds {u : ℝ} {k : ℕ} {b : Block} (h : G.finalAt u k b)
    {A : ℝ} (ha : ↑(4*k+5000:ℕ) ≤ A) (hl : localLoss ≤ A) :
    (G.totalFee k b:ℝ) ≤ A * (weightSq G.F b.q + G.countAt k b) ∧
    |b.K| ≤ Real.exp (A * G.totalFee k b - (u-A) * weightSq G.F b.q) := by
  have hw := card_weight h.1
  have hh : (0:ℝ) ≤ weightSq G.F b.q := (Nat.cast_nonneg _).trans hw
  have ht : 2704 ≤ A := (by exact_mod_cast (show 2704 ≤ 4*k+5000 by omega) :
    (2704:ℝ) ≤ ↑(4*k+5000:ℕ)).trans ha
  constructor
  · apply (Nat.cast_le.mpr (G.count_tests k b)).trans
    rw [Nat.cast_mul,Nat.cast_add b.S.card]
    exact mul_le_mul ha (add_le_add_left hw _) (by positivity) (by linarith)
  · apply h.2.1.trans
    apply Real.exp_le_exp.mpr
    have hf : (b.fee:ℝ) ≤ 1352*(G.totalFee k b:ℝ) := by exact_mod_cast h.2.2.2.2
    linarith only [hf,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (G.totalFee k b)),
      mul_le_mul_of_nonneg_right hl hh]

end Orientation.Ext.Grid

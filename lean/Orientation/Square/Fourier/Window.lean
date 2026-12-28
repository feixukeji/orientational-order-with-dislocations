import Orientation.Square.Fourier.Tests
import Orientation.Infinite.Window
import Orientation.Free.Waves

/-! The square-boundary test is controlled by its two nearest-neighbour
differences. Only the two layers at the edge of the window pay the full
amplitude. The other slots are compared to the center of their own square. -/
noncomputable section
open MeasureTheory Filter Topology Real Finset
open Orientation.Infinite (D vol vol_pos vol_ratio polSq pol_nn diff_bound)
namespace Orientation.Ext.Square.Fourier

lemma inside {n : ℕ} {x : T} (h : x ∈ D n) :
    x ∈ D (n+1) ∧ x-a ∈ D (n+1) ∧ x-b ∈ D (n+1) := by
  simp [D,Orientation.box,a,b] at *
  omega

lemma outside {n : ℕ} {x : T} (h : x ∉ D (n+1)) :
    x ∉ D n ∧ x-a ∉ D n ∧ x-b ∉ D n := by
  simp [D,Orientation.box,a,b] at *
  omega

lemma inner_sub (n : ℕ) : D n ⊆ D (n+1) := fun _ h => (inside h).1

lemma vol_mono (n : ℕ) : vol n ≤ vol (n+1) := by
  exact_mod_cast card_le_card (inner_sub n)

def margin (n : ℕ) := vol (n+2) - vol n

lemma margin_nn (n : ℕ) : 0 ≤ margin n :=
  sub_nonneg.mpr ((vol_mono n).trans (vol_mono (n+1)))

lemma margin_limit : Tendsto (fun n => margin n / vol (n+1)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => div_nonneg (margin_nn n) (vol_pos _).le)
    (fun n => div_le_div_of_nonneg_left (margin_nn n) (vol_pos n) (vol_mono n))
  exact vol_ratio 2

lemma cost_window (n : ℕ) (h : Face → V) {M L : ℝ} (hh : Free.regular .square h M L) :
    cost .square (.fixed ∅) (D (n+1)) h ≤ 2 * vol n * L + 8 * margin n * M := by
  let H := extend (.fixed ∅) (D (n+1)) h
  let d := dualCost .square H
  have he (x : T) : H (x,true) = if x ∈ D (n+1) then h (x,true) else 0 := by
    by_cases hx : x ∈ D (n+1) <;> simp [H,extend,faceSites,reduce,hx]
  have hs : Function.support d ⊆ (D (n+2) : Set T) := by
    intro x hx
    by_contra h'
    obtain ⟨h₁,h₂,h₃⟩ := outside (n := n+1) (x := x) h'
    exact hx (by simp [d,dualCost,he,h₁,h₂,h₃])
  have hm (x : T) : sq (H (x,true)) ≤ M := by
    rw [he]
    split
    · exact hh.1 _
    · rw [sq_zero]
      exact (sq_nonneg' _).trans (hh.1 (x,true))
  have hu : D n ⊆ D (n+2) := (inner_sub n).trans (inner_sub (n+1))
  have hi : (∑ x ∈ D n, d x) ≤ 2 * vol n * L := by
    refine (sum_le_sum (g := fun _ => L+L) fun x hx => ?_).trans_eq ?_
    · obtain ⟨h₁,h₂,h₃⟩ := inside hx
      simp only [d,dualCost,reduceCtorEq,↓reduceIte,he,h₁,h₂,h₃]
      exact add_le_add (hh.2 x a (by simp)) (hh.2 x b (by simp))
    · rw [sum_const,nsmul_eq_mul,vol]
      ring
  have ho : (∑ x ∈ D (n+2) \ D n, d x) ≤ 8 * margin n * M := by
    refine (sum_le_sum (g := fun _ => 4*M+4*M) fun x _ => ?_).trans_eq ?_
    · exact add_le_add (diff_bound (hm x) (hm (x-a))) (diff_bound (hm x) (hm (x-b)))
    · rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]
      unfold margin vol
      ring
  change (∑ᶠ x, d x) ≤ _
  rw [finsum_eq_sum_of_support_subset _ hs,← sum_sdiff hu,add_comm]
  exact add_le_add hi ho

def slotWave (k : V) (ξ : Pol) (p : ℂ → ℝ) (i : Slot) (x : T) : V :=
  Free.polar ξ p (Orientation.phase (dot k (point .square x + offset .square i)))

def correctionWave (k : V) (ξ : Pol) (p : ℂ → ℝ) (i : Slot) (x : T) : V :=
  slotWave k ξ p i x - slotWave k ξ p 4 x

lemma slot_distance (i : Slot) : sq (offset .square i - offset .square 4) ≤ 1/16 := by
  fin_cases i <;> norm_num [sq,dot,offset,phys]

lemma correction_le (k : V) (ξ : Pol) {p : ℂ → ℝ} (hp : ∀ x y, |p x - p y| ≤ ‖x-y‖)
    (i : Slot) (x : T) :
    sq (correctionWave k ξ p i x) ≤ sq k * (1/16) * polSq ξ := by
  unfold correctionWave slotWave
  apply (Free.polar_phase ξ p hp k _ _).trans
  rw [add_sub_add_left_eq_sub]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (slot_distance i)
    (sq_nonneg' k)) (pol_nn ξ)

abbrev centerMode (n : ℕ) (k : V) (ξ : Pol) (p : ℂ → ℝ) :=
  slotTest 4 (D (n+1)) (slotWave k ξ p 4)

abbrev errorMode (n : ℕ) (k : V) (ξ : Pol) (p : ℂ → ℝ) (i : Slot) :=
  slotTest i (D (n+1)) (correctionWave k ξ p i)

variable {μ : Measure Config} {ε : ℝ}

lemma center_bound (H : ChargeData μ ε) (n : ℕ) (k : V) (ξ : Pol) {p : ℂ → ℝ}
    (hp : ∀ x y, |p x - p y| ≤ ‖x-y‖) (hz : p 0 = 0) :
    (∫ s, centerMode n k ξ p s ^ 2 ∂μ) ≤
      ε * (2 * vol (n+1) * (sq k * polSq ξ) + 8 * margin n * polSq ξ) := by
  have hh := Free.regular_test .square k ξ p hz hp
  have h₁ := boundary_test H (D (n+1)) (Free.test .square k ξ p)
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ H.nonneg
  apply (cost_window n _ hh).trans
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (vol_mono n) (by norm_num))
    (mul_nonneg (sq_nonneg' k) (pol_nn ξ))) le_rfl

lemma error_bound (H : ChargeData μ ε) (n : ℕ) (k : V) (ξ : Pol) {p : ℂ → ℝ}
    (hp : ∀ x y, |p x - p y| ≤ ‖x-y‖) (i : Slot) :
    (∫ s, errorMode n k ξ p i s ^ 2 ∂μ) ≤
      100 * ε * (vol (n+1) * (sq k * (1/16) * polSq ξ)) :=
  slot_estimate H i (D (n+1)) _ (correction_le k ξ hp i)

end Orientation.Ext.Square.Fourier

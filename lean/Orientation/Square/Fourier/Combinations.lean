import Orientation.Square.Fourier.Window
import Orientation.Square.Korn

/-! A complete subdivision has boundary charge as its sum, independently
of the diagonal slip. Centering the weights at the square barycenter
leaves only small single-slot tests. -/
noncomputable section
open MeasureTheory Finset
open Orientation.Infinite (D vol vol_pos polSq pol_nn)
namespace Orientation.Ext.Square.Fourier

variable {I : Finset Slot} {μ : Measure Config} {ε : ℝ}

lemma charge_pairs (s : Config) (x : T) :
    charge .square s x 4 = charge .square s x 0 + charge .square s x 1 ∧
    charge .square s x 4 = charge .square s x 2 + charge .square s x 3 := by
  constructor
  · change point .square (boundary s.2 x) =
      point .square (circuit s.2 x 0) + point .square (circuit s.2 x 1)
    rw [← point_add,(circuit_pair _ _).1]
  · change point .square (boundary s.2 x) =
      point .square (circuit s.2 x 2) + point .square (circuit s.2 x 3)
    rw [← point_add,(circuit_pair _ _).2]

def copies (I : Finset Slot) : ℝ := if 0 ∈ I ∧ 2 ∈ I then 2 else 1

lemma copies_sq (I : Finset Slot) : copies I ^ 2 ≤ 4 := by
  unfold copies
  split <;> norm_num

lemma slots_card (hI : I ∈ spectra .square) : (I.card : ℝ) ≤ 4 := by
  simp [spectra] at hI
  rcases hI with rfl|rfl|rfl|rfl <;> norm_num

lemma common_test (hI : I ∈ spectra .square) (s : Config) (x : T) (v : V) :
    ∑ i ∈ I, dot v (charge .square s x i) = copies I * dot v (charge .square s x 4) := by
  have h₁ : dot v (charge .square s x 0) + dot v (charge .square s x 1) =
      dot v (charge .square s x 4) := by
    rw [(charge_pairs s x).1]; simp [dot]; ring
  have h₂ : dot v (charge .square s x 2) + dot v (charge .square s x 3) =
      dot v (charge .square s x 4) := by
    rw [(charge_pairs s x).2]; simp [dot]; ring
  simp [spectra] at hI
  rcases hI with rfl|rfl|rfl|rfl <;> norm_num [copies,sum_insert] <;> linarith only [h₁,h₂]

def wavePart (I : Finset Slot) (n : ℕ) (k : V) (ξ : Pol) (p : ℂ → ℝ) (s : Config) :=
  ∑ i ∈ I, slotTest i (D (n+1)) (slotWave k ξ p i) s

lemma wavePart_decomp (hI : I ∈ spectra .square) (n : ℕ) (k : V) (ξ : Pol)
    (p : ℂ → ℝ) (s : Config) :
    wavePart I n k ξ p s = copies I * centerMode n k ξ p s +
      ∑ i ∈ I, errorMode n k ξ p i s := by
  have he (x : T) (i : Slot) :
      dot (correctionWave k ξ p i x) (charge .square s x i) =
      dot (slotWave k ξ p i x) (charge .square s x i) -
      dot (slotWave k ξ p 4 x) (charge .square s x i) := by
    simp [correctionWave,dot]; ring
  simp only [wavePart,centerMode,errorMode,slotTest,he,sum_sub_distrib]
  rw [sum_comm (s := I) (t := D (n+1))
    (f := fun i x => dot (slotWave k ξ p 4 x) (charge .square s x i))]
  simp_rw [common_test hI,← mul_sum]
  ring

lemma wavePart_sq (H : ChargeData μ ε) (I : Finset Slot) (n : ℕ) (k : V) (ξ : Pol)
    (p : ℂ → ℝ) : Integrable (fun s => wavePart I n k ξ p s ^ 2) μ := by
  have ht : MemLp (wavePart I n k ξ p) 2 μ :=
    memLp_finsetSum I (f := fun i => slotTest i (D (n+1)) (slotWave k ξ p i))
      fun i _ => slotTest_mem H _ _ _
  exact ht.integrable_sq

private lemma combine (hI : I ∈ spectra .square) (a : ℝ) (b : Slot → ℝ) :
    (copies I * a + ∑ i ∈ I, b i)^2 ≤ 8 * (a^2 + ∑ i ∈ I, b i^2) := by
  have hc : (copies I * a)^2 ≤ 4 * a^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (copies_sq _) (sq_nonneg _)
  have hb : (∑ i ∈ I, b i)^2 ≤ 4 * ∑ i ∈ I, b i^2 := by
    have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul I
      (r := b) (f := fun _ => (1:ℝ)) (g := fun i => b i ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    rw [sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (slots_card hI)
      (sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [hc,hb,sq_nonneg (copies I * a - ∑ i ∈ I, b i)]

lemma wavePart_bound (H : ChargeData μ ε) (hI : I ∈ spectra .square)
    (n : ℕ) (k : V) (ξ : Pol) {p : ℂ → ℝ}
    (hp : ∀ x y, |p x - p y| ≤ ‖x-y‖) (hz : p 0 = 0) :
    (∫ s, wavePart I n k ξ p s ^ 2 ∂μ) ≤
      (216 * ε * vol (n+1) * sq k + 64 * ε * margin n) * polSq ξ := by
  let A := centerMode n k ξ p
  let B := errorMode n k ξ p
  have ha : Integrable (fun s => A s ^ 2) μ := slotTest_sq H _ _ _
  have hb (i) : Integrable (fun s => B i s ^ 2) μ := slotTest_sq H _ _ _
  have hs : Integrable (fun s => ∑ i ∈ I, B i s ^ 2) μ :=
    integrable_finsetSum _ fun i _ => hb i
  have hh (s : Config) : wavePart I n k ξ p s ^ 2 ≤
      8 * (A s ^ 2 + ∑ i ∈ I, B i s ^ 2) := by
    rw [wavePart_decomp hI]
    exact combine hI _ (fun i => B i s)
  apply (integral_mono (wavePart_sq H I n k ξ p) ((ha.add hs).const_mul 8) hh).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add ha hs,integral_finsetSum _ (fun i _ => hb i)]
  let U := 100 * ε * (vol (n+1) * (sq k * (1/16) * polSq ξ))
  have hu : 0 ≤ U := by
    have := H.nonneg
    have := vol_pos (n+1)
    have := sq_nonneg' k
    have := pol_nn ξ
    unfold U
    positivity
  have he : (∑ i ∈ I, ∫ s, B i s ^ 2 ∂μ) ≤ 4 * U := by
    apply (sum_le_sum (g := fun _ => U) fun i _ => error_bound H n k ξ hp i).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (slots_card hI) hu
  apply (mul_le_mul_of_nonneg_left (add_le_add (center_bound H n k ξ hp hz) he)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq
  unfold U
  ring

end Orientation.Ext.Square.Fourier

import Orientation.Infinite.Fourier
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Strong convergence of suitable averages in a Hilbert space via the parallelogram identity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Orientation.Infinite

/-- Averages of pairs suffice. The norm minima increase along the tails. -/
lemma hilbert_selection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (S : ℕ → Set E) (hS : Antitone S)
    (hm : ∀ n, ∀ f ∈ S n, ∀ g ∈ S n, (1/2:ℝ) • (f+g) ∈ S n)
    (hb : ∃ C : ℝ, ∀ n, ∃ f ∈ S n, ‖f‖ ≤ C) :
    ∃ (f : ℕ → E) (x : E), (∀ n, f n ∈ S n) ∧ Tendsto f atTop (𝓝 x) := by
  obtain ⟨C,hC⟩ := hb
  let s n := (fun x : E => ‖x‖^2) '' S n
  have hs (n) : (s n).Nonempty := by
    obtain ⟨x,hx,_⟩ := hC n
    exact ⟨_,x,hx,rfl⟩
  let L := ⨆ n, sInf (s n)
  have hl (n) : BddBelow (s n) := ⟨0,by rintro _ ⟨x,_,rfl⟩; exact sq_nonneg _⟩
  have hu (n) : sInf (s n) ≤ L := by
    apply le_ciSup _ n
    use C^2
    rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx,h⟩ := hC i
    exact (csInf_le (hl i) (show ‖x‖^2 ∈ s i from ⟨x,hx,rfl⟩)).trans
      (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have h (n : ℕ) : ∃ x ∈ S n, ‖x‖^2 < L+1/(n+1:ℝ) := by
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := exists_lt_of_csInf_lt (hs n)
      ((hu n).trans_lt (lt_add_of_pos_right L (by positivity : 0 < 1/(n+1:ℝ))))
    exact ⟨x,hx,he⟩
  choose f hf h' using h
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have hp : 0 < ε^2/10 := by positivity
    obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup (show L-ε^2/10 < ⨆ n, sInf (s n) from
      sub_lt_self _ hp)
    obtain ⟨j,hj⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp))
    refine ⟨max i j,fun m hm' n hn' => ?_⟩
    have hmid := hm i (f m) (hS (by omega : i ≤ m) (hf m))
      (f n) (hS (by omega : i ≤ n) (hf n))
    have hlow := hi.trans_le (csInf_le (hl i)
      (show ‖(1/2:ℝ) • (f m+f n)‖^2 ∈ s i from ⟨_,hmid,rfl⟩))
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hlow
    have hx := (h' m).trans (add_lt_add_right (hj m (by omega)) L)
    have hy := (h' n).trans (add_lt_add_right (hj n (by omega)) L)
    rw [dist_eq_norm]
    nlinarith [parallelogram_law_with_norm ℝ (f m) (f n)]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨f,x,hf,hx⟩

def halfSpec (F G : Spectral) : Spectral :=
  fun θ => Matrix.of fun i j => (F θ i j + G θ i j)/2

inductive Blend (F : ℕ → Spectral) (n : ℕ) : Spectral → Prop
  | base (m : ℕ) (h : n ≤ m) : Blend F n (F m)
  | half {R S} : Blend F n R → Blend F n S → Blend F n (halfSpec R S)

variable {F : ℕ → Spectral} {R : Spectral} {m n : ℕ}

lemma Blend.weaken (h : Blend F n R) (hm : m ≤ n) : Blend F m R := by
  induction h with
  | base i hi => exact .base _ (hm.trans hi)
  | half _ _ a b => exact .half a b

lemma Blend.bound (h : Blend F n R) {M : ℝ} (hb : ∀ n θ i j, ‖F n θ i j‖ ≤ M)
    (θ : V) (i j : Channel) : ‖R θ i j‖ ≤ M := by
  induction h with
  | base m _ => exact hb m θ i j
  | @half R S _ _ a b =>
    simp only [halfSpec,Matrix.of_apply,norm_div,Complex.norm_ofNat]
    linarith [norm_add_le (R θ i j) (S θ i j)]

lemma Blend.cont (h : Blend F n R) (hc : ∀ n i j, Continuous fun θ => F n θ i j)
    (i j : Channel) : Continuous fun θ => R θ i j := by
  induction h with
  | base m _ => exact hc m i j
  | half _ _ a b => exact (a.add b).div_const _

lemma Blend.period (h : Blend F n R)
    (hp : ∀ n θ a b, F n (θ+(2*Real.pi*(a:ℤ),2*Real.pi*(b:ℤ))) = F n θ)
    (θ : V) (a b : ℤ) : R (θ+(2*Real.pi*a,2*Real.pi*b)) = R θ := by
  induction h with
  | base m _ => exact hp m θ a b
  | half _ _ a b => simp only [halfSpec,a,b]

end Orientation.Infinite

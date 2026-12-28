import Orientation.Variance
import Orientation.General.Weights

/-! Second moments from characteristic functions, with no moment
hypothesis on the observable. Fatou's lemma also proves integrability. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology ENNReal
namespace Orientation.Ext

private lemma cos_limit (x : ℝ) :
    Tendsto (fun t : ℝ => 2 * (1 - cos (t*x)) / t^2) (𝓝[≠] 0) (𝓝 (x^2)) := by
  have h : Tendsto (fun t : ℝ => x^2 - t^2 * x^4/12) (𝓝[≠] 0) (𝓝 (x^2)) := by
    have hc : Continuous (fun t : ℝ => x^2 - t^2 * x^4/12) := by fun_prop
    simpa using hc.continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [le_div_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from ht))]
    linarith only [cos_upper (t*x)]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [div_le_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from ht))]
    linarith only [one_sub_sq_div_two_le_cos (x := t*x)]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ρ u : X → ℝ}

lemma moment_limit {A : ℝ} {f : ℝ → X → ℝ} {g : X → ℝ}
    (ha : 0 ≤ A) (hm : Measurable g) (hg : ∀ x, 0 ≤ g x)
    (hn : ∀ t x, 0 ≤ f t x) (hi : ∀ t, Integrable (f t) μ)
    (ht : ∀ x, Tendsto (fun t => f t x) (𝓝[≠] 0) (𝓝 (g x)))
    (hu : ∀ t, t ≠ 0 → (∫ x, f t x ∂μ) ≤ A) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ A := by
  have he (x : X) : liminf (fun t => ENNReal.ofReal (f t x)) (𝓝[≠] 0) =
      ENNReal.ofReal (g x) := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (ht x)).liminf_eq
  have hl := lintegral_liminf_le' (μ := μ) (u := 𝓝[≠] 0)
    (f := fun t x => ENNReal.ofReal (f t x)) (fun t => (hi t).aemeasurable.ennreal_ofReal)
  simp_rw [he] at hl
  have hb : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal A := by
    apply hl.trans
    apply liminf_le_of_le (by isBoundedDefault)
    intro b hb
    obtain ⟨t,hbt,ht'⟩ := (hb.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    apply hbt.trans
    rw [← ofReal_integral_eq_lintegral_ofReal (hi t) (Eventually.of_forall (hn t))]
    exact ENNReal.ofReal_le_ofReal (hu t ht')
  constructor
  · refine ⟨hm.aestronglyMeasurable,?_⟩
    simp only [HasFiniteIntegral,Real.enorm_eq_ofReal_abs,abs_of_nonneg (hg _)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg) hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal ha)

theorem variance_of_cosine {M : ℝ} (hm : Measurable ρ) (hi : Integrable ρ μ)
    (hn : ∀ p, 0 ≤ ρ p) (hp : 0 < ∫ p, ρ p ∂μ) (hu : Measurable u) (hM : 0 ≤ M)
    (hc : ∀ t : ℝ, exp (-M * t^2) ≤ (∫ p, ρ p * cos (t * u p) ∂μ) / ∫ p, ρ p ∂μ) :
    Integrable (fun p => ρ p * u p ^ 2) μ ∧
      (∫ p, ρ p * u p ^ 2 ∂μ) / (∫ p, ρ p ∂μ) ≤ 2*M := by
  let f (t : ℝ) (p : X) := 2 * (ρ p - ρ p * cos (t * u p)) / t^2
  have hcos (t : ℝ) : Integrable (fun p => ρ p * cos (t * u p)) μ := by
    refine hi.norm.mono' (hm.mul (measurable_const.mul hu).cos).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  rw [div_le_iff₀ hp]
  apply moment_limit (f := f) (by positivity) (hm.mul (hu.pow_const 2))
    (fun p => mul_nonneg (hn p) (sq_nonneg _))
  · intro t p
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
      (mul_le_of_le_one_right (hn p) (cos_le_one _)))) (sq_nonneg _)
  · exact fun t => ((hi.sub (hcos t)).const_mul 2).div_const _
  · intro p
    convert (cos_limit (u p)).const_mul (ρ p) using 1
    funext t
    unfold f
    ring
  · intro t ht
    have h := (le_div_iff₀ hp).mp ((add_one_le_exp _).trans (hc t))
    unfold f
    rw [integral_div,integral_const_mul,integral_sub hi (hcos t),div_le_iff₀ (sq_pos_of_ne_zero ht)]
    linarith only [h]

end Orientation.Ext

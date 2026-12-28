import Orientation.Square.Gibbs.Continuity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! Weak consistency determines the resampled measure. Singleton updates
recover the half-open cell and the hard constraints almost surely. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BoundedContinuousFunction
namespace Orientation.Ext.Square.Gibbs

variable {ν : Dir → ℝ} {w : Core} {w₀ β R : ℝ} {g : Config → ℝ}

def WeakSpec (μ : Measure Config) (ν : Dir → ℝ) (w : Core) (β : ℝ) :=
  ∀ Λ : Region, Λ.Nonempty → ∀ f : Config → ℝ, Continuous f →
    ∀ R, (∀ s, |f s| ≤ R) →
      (∫ s, sample .square (.fixed Λ) (.springs ν) w β s f ∂μ) = ∫ s, f s ∂μ

def draw (Λ : Region) (ν : Dir → ℝ) (w : Core) (β : ℝ) (μ : Measure Config) : Measure Config :=
  ((μ.prod (ref Λ)).withDensity fun z => ENNReal.ofReal
    (dens Λ ν w β z.1 z.2 / massAt Λ ν w β z.1)).map (fun z => fill Λ z.1 z.2)

lemma draw_integral (Λ : Region) (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    (μ : Measure Config) [IsFiniteMeasure μ] (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) :
    (∫ s, g s ∂draw Λ ν w β μ) = ∫ s, kernel Λ ν w β s g ∂μ := by
  let d := fun z : Config × FixedDraw Λ => dens Λ ν w β z.1 z.2 / massAt Λ ν w β z.1
  have hd : Measurable d := (cont_dens Λ ν w β).measurable.div
    ((meas_mass Λ ν w β).comp measurable_fst)
  have hn (z) : 0 ≤ d z :=
    div_nonneg (dens_nn _ _ _ _ _ _) (integral_nonneg (dens_nn _ _ _ _ _))
  have hi : Integrable (fun z => d z * g (fill Λ z.1 z.2)) (μ.prod (ref Λ)) := by
    apply (integrable_prod_iff (hd.mul (hg.comp (cont_fill Λ).measurable)).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with s
      simp only [Pi.mul_apply,Function.comp_apply,d,div_mul_eq_mul_div]
      exact (int_num Λ hν hw hb hg hR s).div_const _
    · simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Real.norm_of_nonneg (hn _)]
      simp only [d,div_mul_eq_mul_div,integral_div]
      exact int_kernel Λ hν hw hb hg.norm (R := R) (fun s => by simpa using hR s) μ
  unfold draw
  rw [integral_map (cont_fill Λ).measurable.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  rw [integral_prod _ hi]
  simp only [d,div_mul_eq_mul_div,integral_div,kernel_eq]

lemma prob_of_one {μ : Measure Config} (h : (∫ _s, (1:ℝ) ∂μ) = 1) : IsProbabilityMeasure μ := by
  rw [integral_const,smul_eq_mul,mul_one,Measure.real] at h
  have ht : μ Set.univ ≠ ⊤ := by intro ht; simp [ht] at h
  exact ⟨(ENNReal.toReal_eq_toReal_iff' ht ENNReal.one_ne_top).mp (by simpa using h)⟩

variable {μ : Measure Config} [IsProbabilityMeasure μ]

lemma draw_eq (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    (H : WeakSpec μ ν w β) (Λ : Region) (hΛ : Λ.Nonempty) : draw Λ ν w β μ = μ := by
  have eq (g : Config → ℝ) (hg : Continuous g) (R : ℝ) (hR : ∀ s, |g s| ≤ R) :
      (∫ s, g s ∂draw Λ ν w β μ) = ∫ s, g s ∂μ :=
    (draw_integral Λ hν hw hb μ hg.measurable hR).trans (H Λ hΛ g hg R hR)
  have : IsProbabilityMeasure (draw Λ ν w β μ) :=
    prob_of_one ((eq (fun _ => 1) continuous_const 1 (by simp)).trans (by simp))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  exact fun f => eq f f.continuous ‖f‖ (fun x => f.norm_coe_le_norm x)

lemma spec_ae (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    (H : WeakSpec μ ν w β) (Λ : Region) (hΛ : Λ.Nonempty)
    {P : Config → Prop} (hm : MeasurableSet {s | P s})
    (hp : ∀ s, ∀ p : FixedDraw Λ, p.2 ∈ cell Λ →
      coreCost .square (.fixed Λ) w (fill Λ s p) ≠ ⊤ → P (fill Λ s p)) :
    ∀ᵐ s ∂μ, P s := by
  let g := {s | P s}ᶜ.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hm.compl
  have hR : ∀ s, |g s| ≤ 1 := by intro s; simp [g,Set.indicator]; split <;> simp
  have he := draw_integral Λ hν hw hb μ hg hR
  rw [draw_eq hν hw hb H Λ hΛ] at he
  have hz : (∫ s, g s ∂μ) = 0 := by
    rw [he]
    apply integral_eq_zero_of_ae
    filter_upwards with s
    have hz : ∀ᵐ p ∂ref Λ, dens Λ ν w β s p * g (fill Λ s p) = 0 := by
      filter_upwards [ae_cell Λ] with p hc
      by_cases h : coreCost .square (.fixed Λ) w (fill Λ s p) = ⊤
      · simp [dens_eq,weightAt,boltzmann,h]
      simp [g,hp s p hc h]
    rw [kernel_eq,integral_eq_zero_of_ae hz,zero_div,Pi.zero_apply]
  have hn : 0 ≤ g := fun s => by simp [g,Set.indicator]; split <;> simp
  have hi : Integrable g μ := .of_bound hg.aestronglyMeasurable 1 (.of_forall hR)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with s hs
  simpa [g,Set.indicator] using hs

lemma allowed_ae (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    (H : WeakSpec μ ν w β) : ∀ᵐ s ∂μ, allowed .square w s := by
  have hv : ∀ᵐ s ∂μ, ∀ x, s.1 x ∈ unitCell := by
    apply ae_all_iff.mpr
    intro x
    apply spec_ae hν hw hb H {x} (Finset.singleton_nonempty _)
      (((measurable_pi_apply x).comp measurable_fst) (measurableSet_Ico.prod measurableSet_Ico))
    intro s p hp _
    change (fill {x} s p).1 x ∈ unitCell
    simp only [fill,Finset.mem_singleton,eq_self,↓reduceDIte]
    exact hp ⟨x,by simp⟩
  have hq : ∀ᵐ s ∂μ, ∀ x i, w (circuit s.2 x i) ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro x
    apply ae_all_iff.mpr
    intro i
    apply spec_ae hν hw hb H {x} (Finset.singleton_nonempty _)
      ((cont_circuit x i).measurable (t := {z | w z ≠ ⊤}) (Set.to_countable _).measurableSet)
    intro s p _ hs
    exact ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp hs x (by simp [cell_mem]))
      i (by simp [triangles])
  filter_upwards [hv,hq] with s hs h
  exact ⟨hs,by simp [dirs],fun x i _ => h x i⟩

theorem dlr_of_weak (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    (H : WeakSpec μ ν w β) : DLR .square (.springs ν) w β μ := by
  have ha := allowed_ae hν hw hb H
  refine ⟨inferInstance,ha,fun Λ hΛ =>
    ⟨ha.mono (fun _ hs => local_normalized Λ hν hw hb hs),?_⟩⟩
  rintro g hg ⟨R,hR⟩
  have hi := draw_integral Λ hν hw hb μ hg hR
  rw [draw_eq hν hw hb H Λ hΛ] at hi
  exact ⟨int_kernel Λ hν hw hb hg hR _,hi.symm⟩

end Orientation.Ext.Square.Gibbs

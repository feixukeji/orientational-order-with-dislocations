import Orientation.General.Gibbs.Continuity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! Weak consistency determines the resampled measure. Singleton updates
recover the half-open cell and the hard constraints almost surely. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BoundedContinuousFunction
namespace Orientation.Ext.Range.Gibbs

variable {g : Geometry}

variable {K : Kernel} {w : Core} {w₀ β R : ℝ} {φ : Config → ℝ}

def WeakSpec (g : Geometry) (μ : Measure Config) (K : Kernel) (w : Core) (β : ℝ) :=
  ∀ Λ : Region, Λ.Nonempty → ∀ f : Config → ℝ, Continuous f →
    ∀ R, (∀ s, |f s| ≤ R) →
      (∫ s, sample g (.fixed Λ) (.quadratic K) w β s f ∂μ) = ∫ s, f s ∂μ

def draw (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) (μ : Measure Config) : Measure Config :=
  ((μ.prod (ref g Λ)).withDensity fun z => ENNReal.ofReal
    (dens g Λ K w β z.1 z.2 / massAt g Λ K w β z.1)).map (fun z => fill g Λ z.1 z.2)

lemma draw_integral (Λ : Region) (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (μ : Measure Config) [IsFiniteMeasure μ] (hg : Measurable φ) (hR : ∀ s, |φ s| ≤ R) :
    (∫ s, φ s ∂draw g Λ K w β μ) = ∫ s, kernel g Λ K w β s φ ∂μ := by
  let d := fun z : Config × FixedDraw g Λ => dens g Λ K w β z.1 z.2 / massAt g Λ K w β z.1
  have hd : Measurable d := (cont_dens g Λ K w β).measurable.div
    ((meas_mass (g := g) Λ K w β).comp measurable_fst)
  have hn (z) : 0 ≤ d z :=
    div_nonneg (dens_nn g _ _ _ _ _ _) (integral_nonneg (dens_nn g _ _ _ _ _))
  have hi : Integrable (fun z => d z * φ (fill g Λ z.1 z.2)) (μ.prod (ref g Λ)) := by
    apply (integrable_prod_iff (hd.mul (hg.comp (cont_fill g Λ).measurable)).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with s
      simp only [Pi.mul_apply,Function.comp_apply,d,div_mul_eq_mul_div]
      exact (int_num Λ hk hw hb hg hR s).div_const _
    · simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Real.norm_of_nonneg (hn _)]
      simp only [d,div_mul_eq_mul_div,integral_div]
      exact int_kernel Λ hk hw hb hg.norm (R := R) (fun s => by simpa using hR s) μ
  unfold draw
  rw [integral_map (cont_fill g Λ).measurable.aemeasurable hg.aestronglyMeasurable,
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

lemma draw_eq (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (H : WeakSpec g μ K w β) (Λ : Region) (hΛ : Λ.Nonempty) : draw g Λ K w β μ = μ := by
  have eq (φ : Config → ℝ) (hg : Continuous φ) (R : ℝ) (hR : ∀ s, |φ s| ≤ R) :
      (∫ s, φ s ∂draw g Λ K w β μ) = ∫ s, φ s ∂μ :=
    (draw_integral Λ hk hw hb μ hg.measurable hR).trans (H Λ hΛ φ hg R hR)
  have : IsProbabilityMeasure (draw g Λ K w β μ) :=
    prob_of_one ((eq (fun _ => 1) continuous_const 1 (by simp)).trans (by simp))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  exact fun f => eq f f.continuous ‖f‖ (fun x => f.norm_coe_le_norm x)

lemma spec_ae (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (H : WeakSpec g μ K w β) (Λ : Region) (hΛ : Λ.Nonempty)
    {P : Config → Prop} (hm : MeasurableSet {s | P s})
    (hp : ∀ s, ∀ p : FixedDraw g Λ, p.2 ∈ cell Λ →
      coreCost g (.fixed Λ) w (fill g Λ s p) ≠ ⊤ → P (fill g Λ s p)) :
    ∀ᵐ s ∂μ, P s := by
  let φ := {s | P s}ᶜ.indicator (fun _ => (1:ℝ))
  have hg : Measurable φ := measurable_const.indicator hm.compl
  have hR : ∀ s, |φ s| ≤ 1 := by intro s; simp [φ,Set.indicator]; split <;> simp
  have he := draw_integral Λ hk hw hb μ hg hR
  rw [draw_eq hk hw hb H Λ hΛ] at he
  have hz : (∫ s, φ s ∂μ) = 0 := by
    rw [he]
    apply integral_eq_zero_of_ae
    filter_upwards with s
    have hz : ∀ᵐ p ∂ref g Λ, dens g Λ K w β s p * φ (fill g Λ s p) = 0 := by
      filter_upwards [ae_cell g Λ] with p hc
      by_cases h : coreCost g (.fixed Λ) w (fill g Λ s p) = ⊤
      · simp [dens_eq,weightAt,boltzmann,h]
      simp [φ,hp s p hc h]
    rw [kernel_eq,integral_eq_zero_of_ae hz,zero_div,Pi.zero_apply]
  have hn : 0 ≤ φ := fun s => by simp [φ,Set.indicator]; split <;> simp
  have hi : Integrable φ μ := .of_bound hg.aestronglyMeasurable 1 (.of_forall hR)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with s hs
  simpa [φ,Set.indicator] using hs

lemma allowed_ae (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (H : WeakSpec g μ K w β)
    (hd : ∀ᵐ s ∂μ, ∀ e : Bond, e.2 ∉ dirs g → s.2 e = 0) :
    ∀ᵐ s ∂μ, allowed g w s := by
  have hv : ∀ᵐ s ∂μ, ∀ x, s.1 x ∈ unitCell := by
    apply ae_all_iff.mpr
    intro x
    apply spec_ae hk hw hb H {x} (Finset.singleton_nonempty _)
      (((measurable_pi_apply x).comp measurable_fst) (measurableSet_Ico.prod measurableSet_Ico))
    intro s p hp _
    change (fill g {x} s p).1 x ∈ unitCell
    simp only [fill,Finset.mem_singleton,eq_self,↓reduceDIte]
    exact hp ⟨x,by simp⟩
  have hq : ∀ᵐ s ∂μ, ∀ x, ∀ i ∈ triangles g, w (circuit s.2 x i) ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro x
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i ∈ triangles g
    · have ha : ∀ᵐ s ∂μ, w (circuit s.2 x i) ≠ ⊤ := by
        apply spec_ae hk hw hb H {x} (Finset.singleton_nonempty _)
          ((cont_circuit x i).measurable (t := {z | w z ≠ ⊤}) (Set.to_countable _).measurableSet)
        intro s p _ hs
        exact ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp hs x (by simp [cell_mem])) i hi
      exact ha.mono fun _ h _ => h
    · exact .of_forall fun _ h => (hi h).elim
  filter_upwards [hv,hd,hq] with s hs hd' h
  exact ⟨hs,hd',h⟩

theorem dlr_of_weak (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (H : WeakSpec g μ K w β)
    (hd : ∀ᵐ s ∂μ, ∀ e : Bond, e.2 ∉ dirs g → s.2 e = 0) :
    DLR g (.quadratic K) w β μ := by
  have ha := allowed_ae hk hw hb H hd
  refine ⟨inferInstance,ha,fun Λ hΛ =>
    ⟨ha.mono (fun _ hs => local_normalized Λ hk hw hb hs),?_⟩⟩
  rintro φ hg ⟨R,hR⟩
  have hi := draw_integral Λ hk hw hb μ hg hR
  rw [draw_eq hk hw hb H Λ hΛ] at hi
  exact ⟨int_kernel Λ hk hw hb hg hR _,hi.symm⟩

/- Unused slots are never resampled. Their support condition passes
through weak convergence by a single bounded continuous test per bond. -/
def dummyTest (e : Bond) (s : Config) : ℝ := if s.2 e = 0 then 0 else 1

lemma dummy_cont (e : Bond) : Continuous (dummyTest e) :=
  (continuous_of_discreteTopology (f := fun z : T => if z = 0 then (0:ℝ) else 1)).comp
    ((continuous_apply e).comp continuous_snd)

lemma dummy_bound (e : Bond) (s : Config) : |dummyTest e s| ≤ 1 := by
  unfold dummyTest; split <;> simp

lemma dummy_fill {Λ : Region} (p : FixedDraw g Λ) {e : Bond} (he : e.2 ∉ dirs g) :
    (fill g Λ 0 p).2 e = 0 := by
  have h : e ∉ active g Λ := fun h => he ((bond_mem _).mp h).1
  simp [fill,h]

lemma dummy_law (Λ : Region) (K : Kernel) (w : Core) (β : ℝ)
    {e : Bond} (he : e.2 ∉ dirs g) : lawAt g Λ K w β (dummyTest e) = 0 := by
  change kernel g Λ K w β 0 (dummyTest e) = 0
  rw [kernel_eq]
  simp [dummyTest,dummy_fill _ he]

lemma dummy_ae (h : ∀ e : Bond, e.2 ∉ dirs g → (∫ s, dummyTest e s ∂μ) = 0) :
    ∀ᵐ s ∂μ, ∀ e : Bond, e.2 ∉ dirs g → s.2 e = 0 := by
  apply ae_all_iff.mpr
  intro e
  by_cases he : e.2 ∈ dirs g
  · exact .of_forall fun _ h' => (h' he).elim
  have hi : Integrable (dummyTest e) μ :=
    .of_bound (dummy_cont e).measurable.aestronglyMeasurable 1 (.of_forall (dummy_bound e))
  have hn : 0 ≤ dummyTest e := fun _ => by unfold dummyTest; split <;> norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp (h e he)] with s hs
  intro _
  simpa [dummyTest] using hs

end Orientation.Ext.Range.Gibbs

import Orientation.General.Gibbs.Exchange
import Orientation.General.Gibbs.Variation

/-! Detailed balance for the finite-range conditional law. The sum of the core
costs is compared in `ℝ≥0∞`, including forbidden configurations. -/
noncomputable section
open MeasureTheory Real Filter
open scoped ENNReal
namespace Orientation.Ext.Range.Gibbs

variable {g : Geometry}

variable {Λ Δ : Region} {K : Kernel} {w : Core} {w₀ β R : ℝ} {φ : Config → ℝ}

lemma outer_circuit (s : Config) (p : FixedDraw g Λ) {x : T} (hx : x ∉ cells (.fixed Λ))
    (i : Dir) : circuit (fill g Λ s p).2 x i = circuit s.2 x i := by
  have h := circuit_outside (g := g) ((fill g Λ s p).2 - s.2) (by
    intro e he
    simp [fill,show e ∉ active g Λ from he]) x hx i
  rw [circuit_sub] at h
  exact sub_eq_zero.mp h

lemma permitted (hw : coreOK g w₀ w) (p : FixedDraw g Δ)
    (h : dens g Δ K w β 0 p ≠ 0) :
    ∀ x, ∀ i ∈ triangles g, w (circuit (fill g Δ 0 p).2 x i) ≠ ⊤ := by
  intro x i hi
  by_cases hx : x ∈ cells (.fixed Δ)
  · have hc : coreCost g (.fixed Δ) w (fill g Δ 0 p) ≠ ⊤ :=
      fun he => h (by simp [dens_eq,weightAt,boltzmann,he])
    exact ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp hc x hx) i hi
  rw [outer_circuit 0 p hx]
  simp [circuit,hw.2.1]

private def W (β e : ℝ) (c : ℝ≥0∞) := if c = ⊤ then (0:ℝ) else exp (-β*(e+c.toReal))

private lemma W_mul (x y : ℝ) (u v : ℝ≥0∞) :
    W β x u * W β y v = W β (x+y) (u+v) := by
  by_cases hu : u = ⊤
  · simp [W,hu]
  by_cases hv : v = ⊤
  · simp [W,hv]
  simp only [W,hu,hv,ENNReal.add_ne_top.mpr ⟨hu,hv⟩,↓reduceIte,← exp_add,ENNReal.toReal_add hu hv]
  congr 1
  ring

private lemma sum_swap {ι M : Type} [DecidableEq ι] [AddCommMonoid M] {D E : Finset ι}
    (h : D ⊆ E) (φ k : ι → M) (he : ∀ i, i ∉ D → φ i = k i) :
    ∑ i ∈ E, φ i + ∑ i ∈ D, k i = ∑ i ∈ E, k i + ∑ i ∈ D, φ i := by
  have hh : ∑ i ∈ E \ D, φ i = ∑ i ∈ E \ D, k i :=
    Finset.sum_congr rfl fun i hi => he i (Finset.mem_sdiff.mp hi).2
  rw [← Finset.sum_sdiff h,← Finset.sum_sdiff h,hh]
  ac_rfl

private def el (g : Geometry) (Λ : Region) (K : Kernel) (s : Config) :=
  localElastic g (.fixed Λ) (.quadratic K) (raw g s)

private lemma weight_eq (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) (s : Config) :
    weightAt g Λ K w β s = W β (el g Λ K s) (coreCost g (.fixed Λ) w s) := by
  simp [W,el,weightAt,boltzmann,fixed_distortion]

lemma balance (h : Λ ⊆ Δ) (hk : stable g K) (w : Core) (β : ℝ) (s : Config) (p : FixedDraw g Λ) :
    weightAt g Δ K w β (fill g Λ s p) * weightAt g Λ K w β s =
    weightAt g Δ K w β s * weightAt g Λ K w β (fill g Λ s p) := by
  have he : el g Δ K (fill g Λ s p) + el g Λ K s = el g Δ K s + el g Λ K (fill g Λ s p) := by
    unfold el
    linarith only [variation_region hk h (outer_raw s p)]
  have hc : coreCost g (.fixed Δ) w (fill g Λ s p) + coreCost g (.fixed Λ) w s =
      coreCost g (.fixed Δ) w s + coreCost g (.fixed Λ) w (fill g Λ s p) :=
    sum_swap (cells_sub h) _ _ (fun i hi => by simp only [outer_circuit s p hi])
  simp only [weight_eq,W_mul,he,hc]

def pairWeight (g : Geometry) (Δ Λ : Region) (K : Kernel) (w : Core) (β : ℝ)
    (z : FixedDraw g Δ × FixedDraw g Λ) :=
  dens g Δ K w β 0 z.1 * dens g Λ K w β (fill g Δ 0 z.1) z.2 / massAt g Λ K w β (fill g Δ 0 z.1)

lemma pair_exchange (h : Λ ⊆ Δ) (hk : stable g K) (w : Core) (β : ℝ)
    (z : FixedDraw g Δ × FixedDraw g Λ) :
    pairWeight g Δ Λ K w β (exchange z) = pairWeight g Δ Λ K w β z := by
  have hm (s : Config) (p : FixedDraw g Λ) : massAt g Λ K w β (fill g Λ s p) = massAt g Λ K w β s := by
    change (∫ q, dens g Λ K w β (fill g Λ s p) q ∂ref g Λ) = ∫ q, dens g Λ K w β s q ∂ref g Λ
    simp only [dens_eq,fill_fill]
  simp only [pairWeight,dens_eq,exchange,fill_sub h,fill_fill,fill_self,hm,balance h hk]

lemma cont_free (g : Geometry) (D : Region) : Continuous (fill g D 0) :=
  (cont_fill g D).comp (continuous_const.prodMk continuous_id)

lemma pair_meas (g : Geometry) (Δ Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :
    Measurable (pairWeight g Δ Λ K w β) := by
  have hm : Measurable (fun z : FixedDraw g Δ × FixedDraw g Λ => fill g Δ 0 z.1) :=
    (cont_free g Δ).measurable.comp measurable_fst
  exact (((density_measurable _ _ _ _ _ _ _ _).comp measurable_fst).mul
    ((cont_dens g Λ K w β).measurable.comp (hm.prodMk measurable_snd))).div
      ((meas_mass (g := g) Λ K w β).comp hm)

lemma pair_int (Δ Λ : Region) (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β) :
    Integrable (pairWeight g Δ Λ K w β) ((ref g Δ).prod (ref g Λ)) ∧
      ∀ p, (∫ r, pairWeight g Δ Λ K w β (p,r) ∂ref g Λ) = dens g Δ K w β 0 p := by
  have hi (p : FixedDraw g Δ) : (∫ r, pairWeight g Δ Λ K w β (p,r) ∂ref g Λ) =
      dens g Δ K w β 0 p := by
    simp only [pairWeight,integral_div,integral_const_mul]
    by_cases hp : dens g Δ K w β 0 p = 0
    · simp [hp]
    exact mul_div_cancel_right₀ _ (fixed_local (strictLocal Λ hk hw.1) hw hb (fill g Δ 0 p)
      (permitted hw p hp) 0 0).1.ne'
  refine ⟨(integrable_prod_iff (pair_meas g Δ Λ K w β).aestronglyMeasurable).mpr ⟨?_,?_⟩,hi⟩
  · filter_upwards with p
    simp only [pairWeight]
    exact ((int_dens Λ hk hw hb _).const_mul _).div_const _
  · have hn (z : FixedDraw g Δ × FixedDraw g Λ) :
        ‖pairWeight g Δ Λ K w β z‖ = pairWeight g Δ Λ K w β z :=
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (dens_nn g _ _ _ _ _ _)
        (dens_nn g _ _ _ _ _ _)) (integral_nonneg (dens_nn g _ _ _ _ _)))
    simp only [hn,hi]
    exact int_dens Δ hk hw hb 0

theorem gibbs_consistent (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (h : Λ ⊆ Δ) (hg : Measurable φ) (hR : ∀ s, |φ s| ≤ R) :
    lawAt g Δ K w β (fun s => sample g (.fixed Λ) (.quadratic K) w β s φ) =
      lawAt g Δ K w β φ := by
  let μ := (ref g Δ).prod (ref g Λ)
  let D := pairWeight g Δ Λ K w β
  let X : FixedDraw g Δ × FixedDraw g Λ → Config := fun z => fill g Δ 0 z.1
  let F := fun z => D z * φ (X z)
  have hm : Measurable F := (pair_meas g Δ Λ K w β).mul
    (hg.comp ((cont_free g Δ).measurable.comp measurable_fst))
  obtain ⟨hi,hi'⟩ := pair_int Δ Λ hk hw hb
  have hf : Integrable F μ := by
    refine (hi.norm.mul_const R).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [show F z = D z * φ (X z) from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (hR _) (norm_nonneg _)
  have he := exchange_ref g h
  have hh : (∫ z, F (exchange z) ∂μ) = (∫ z, F z ∂μ) := by
    rw [← integral_map he.measurable.aemeasurable hm.aestronglyMeasurable,he.map_eq]
  change (∫ z, (F ∘ exchange) z ∂(ref g Δ).prod (ref g Λ)) =
    (∫ z, F z ∂(ref g Δ).prod (ref g Λ)) at hh
  rw [integral_prod _ (he.integrable_comp_of_integrable hf),integral_prod F hf] at hh
  change kernel g Δ K w β 0 (fun s => kernel g Λ K w β s φ) = kernel g Δ K w β 0 φ
  simp only [kernel_eq]
  congr 1
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    simp only [Function.comp_apply,F,X,D,pair_exchange h hk]
    simp only [exchange,fill_sub h,pairWeight,div_mul_eq_mul_div,mul_assoc,
      integral_div,integral_const_mul]
    rw [mul_div_assoc]
  · apply integral_congr_ae
    filter_upwards with p
    simp only [F,D,X,integral_mul_const,hi']

end Orientation.Ext.Range.Gibbs

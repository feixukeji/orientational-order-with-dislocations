import Orientation.Square.Gibbs.Exchange

/-! Detailed balance for the square conditional law. The sum of the core
costs is compared in `ℝ≥0∞`, including forbidden configurations. -/
noncomputable section
open MeasureTheory Real Filter
open scoped ENNReal
namespace Orientation.Ext.Square.Gibbs

variable {Λ Δ : Region} {ν : Dir → ℝ} {w : Core} {w₀ β R : ℝ} {g : Config → ℝ}

lemma outer_raw (s : Config) (p : FixedDraw Λ) {e : Bond} (he : e ∉ active Λ) :
    raw .square (fill Λ s p) e = raw .square s e := by
  have h := mt (bond_mem_iff Λ e).mpr he
  rw [not_or] at h
  simp [raw,inc,fill,h,he]

lemma outer_circuit (s : Config) (p : FixedDraw Λ) {x : T} (hx : x ∉ cells (.fixed Λ))
    (i : Dir) : circuit (fill Λ s p).2 x i = circuit s.2 x i := by
  have h := circuit_outside (g := .square) ((fill Λ s p).2 - s.2) (by
    intro e he
    simp [fill,show e ∉ active Λ from he]) x hx i
  rw [circuit_sub] at h
  exact sub_eq_zero.mp h

lemma permitted (hw : coreOK .square w₀ w) (p : FixedDraw Δ)
    (h : dens Δ ν w β 0 p ≠ 0) :
    ∀ x, ∀ i ∈ triangles .square, w (circuit (fill Δ 0 p).2 x i) ≠ ⊤ := by
  intro x i hi
  by_cases hx : x ∈ cells (.fixed Δ)
  · have hc : coreCost .square (.fixed Δ) w (fill Δ 0 p) ≠ ⊤ :=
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
    (h : D ⊆ E) (g k : ι → M) (he : ∀ i, i ∉ D → g i = k i) :
    ∑ i ∈ E, g i + ∑ i ∈ D, k i = ∑ i ∈ E, k i + ∑ i ∈ D, g i := by
  have hh : ∑ i ∈ E \ D, g i = ∑ i ∈ E \ D, k i :=
    Finset.sum_congr rfl fun i hi => he i (Finset.mem_sdiff.mp hi).2
  rw [← Finset.sum_sdiff h,← Finset.sum_sdiff h,hh]
  ac_rfl

private def el (Λ : Region) (ν : Dir → ℝ) (s : Config) :=
  localElastic .square (.fixed Λ) (.springs ν) (raw .square s)

private lemma weight_eq (Λ : Region) (ν : Dir → ℝ) (w : Core) (β : ℝ) (s : Config) :
    weightAt Λ ν w β s = W β (el Λ ν s) (coreCost .square (.fixed Λ) w s) := by
  simp [W,el,weightAt,boltzmann,fixed_distortion]

lemma balance (h : Λ ⊆ Δ) (ν : Dir → ℝ) (w : Core) (β : ℝ) (s : Config) (p : FixedDraw Λ) :
    weightAt Δ ν w β (fill Λ s p) * weightAt Λ ν w β s =
    weightAt Δ ν w β s * weightAt Λ ν w β (fill Λ s p) := by
  have he : el Δ ν (fill Λ s p) + el Λ ν s = el Δ ν s + el Λ ν (fill Λ s p) := by
    simp only [el,localElastic]
    rw [← add_div,← add_div]
    congr 1
    exact sum_swap (active_sub h) _ _ (fun i hi => by rw [outer_raw s p hi])
  have hc : coreCost .square (.fixed Δ) w (fill Λ s p) + coreCost .square (.fixed Λ) w s =
      coreCost .square (.fixed Δ) w s + coreCost .square (.fixed Λ) w (fill Λ s p) :=
    sum_swap (cells_sub h) _ _ (fun i hi => by simp only [outer_circuit s p hi])
  simp only [weight_eq,W_mul,he,hc]

def pairWeight (Δ Λ : Region) (ν : Dir → ℝ) (w : Core) (β : ℝ)
    (z : FixedDraw Δ × FixedDraw Λ) :=
  dens Δ ν w β 0 z.1 * dens Λ ν w β (fill Δ 0 z.1) z.2 / massAt Λ ν w β (fill Δ 0 z.1)

lemma pair_exchange (h : Λ ⊆ Δ) (ν : Dir → ℝ) (w : Core) (β : ℝ)
    (z : FixedDraw Δ × FixedDraw Λ) :
    pairWeight Δ Λ ν w β (exchange z) = pairWeight Δ Λ ν w β z := by
  have hm (s : Config) (p : FixedDraw Λ) : massAt Λ ν w β (fill Λ s p) = massAt Λ ν w β s := by
    change (∫ q, dens Λ ν w β (fill Λ s p) q ∂ref Λ) = ∫ q, dens Λ ν w β s q ∂ref Λ
    simp only [dens_eq,fill_fill]
  simp only [pairWeight,dens_eq,exchange,fill_sub h,fill_fill,fill_self,hm,balance h]

lemma cont_free (D : Region) : Continuous (fill D 0) :=
  (cont_fill D).comp (continuous_const.prodMk continuous_id)

lemma pair_meas (Δ Λ : Region) (ν : Dir → ℝ) (w : Core) (β : ℝ) :
    Measurable (pairWeight Δ Λ ν w β) := by
  have hm : Measurable (fun z : FixedDraw Δ × FixedDraw Λ => fill Δ 0 z.1) :=
    (cont_free Δ).measurable.comp measurable_fst
  exact (((density_measurable _ _ _ _ _ _ _ _).comp measurable_fst).mul
    ((cont_dens Λ ν w β).measurable.comp (hm.prodMk measurable_snd))).div
      ((meas_mass Λ ν w β).comp hm)

lemma pair_int (Δ Λ : Region) (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β) :
    Integrable (pairWeight Δ Λ ν w β) ((ref Δ).prod (ref Λ)) ∧
      ∀ p, (∫ r, pairWeight Δ Λ ν w β (p,r) ∂ref Λ) = dens Δ ν w β 0 p := by
  have hi (p : FixedDraw Δ) : (∫ r, pairWeight Δ Λ ν w β (p,r) ∂ref Λ) =
      dens Δ ν w β 0 p := by
    simp only [pairWeight,integral_div,integral_const_mul]
    by_cases hp : dens Δ ν w β 0 p = 0
    · simp [hp]
    exact mul_div_cancel_right₀ _ (fixed_local (strictLocal Λ hν hw.1) hw hb (fill Δ 0 p)
      (permitted hw p hp) 0 0).1.ne'
  refine ⟨(integrable_prod_iff (pair_meas Δ Λ ν w β).aestronglyMeasurable).mpr ⟨?_,?_⟩,hi⟩
  · filter_upwards with p
    simp only [pairWeight]
    exact ((int_dens Λ hν hw hb _).const_mul _).div_const _
  · have hn (z : FixedDraw Δ × FixedDraw Λ) :
        ‖pairWeight Δ Λ ν w β z‖ = pairWeight Δ Λ ν w β z :=
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (dens_nn _ _ _ _ _ _)
        (dens_nn _ _ _ _ _ _)) (integral_nonneg (dens_nn _ _ _ _ _)))
    simp only [hn,hi]
    exact int_dens Δ hν hw hb 0

theorem gibbs_consistent (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    (h : Λ ⊆ Δ) (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) :
    law Δ ν w β (fun s => sample .square (.fixed Λ) (.springs ν) w β s g) =
      law Δ ν w β g := by
  let μ := (ref Δ).prod (ref Λ)
  let D := pairWeight Δ Λ ν w β
  let X : FixedDraw Δ × FixedDraw Λ → Config := fun z => fill Δ 0 z.1
  let F := fun z => D z * g (X z)
  have hm : Measurable F := (pair_meas Δ Λ ν w β).mul
    (hg.comp ((cont_free Δ).measurable.comp measurable_fst))
  obtain ⟨hi,hi'⟩ := pair_int Δ Λ hν hw hb
  have hf : Integrable F μ := by
    refine (hi.norm.mul_const R).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [show F z = D z * g (X z) from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (hR _) (norm_nonneg _)
  have he := exchange_ref h
  have hh : (∫ z, F (exchange z) ∂μ) = (∫ z, F z ∂μ) := by
    rw [← integral_map he.measurable.aemeasurable hm.aestronglyMeasurable,he.map_eq]
  change (∫ z, (F ∘ exchange) z ∂(ref Δ).prod (ref Λ)) =
    (∫ z, F z ∂(ref Δ).prod (ref Λ)) at hh
  rw [integral_prod _ (he.integrable_comp_of_integrable hf),integral_prod F hf] at hh
  change kernel Δ ν w β 0 (fun s => kernel Λ ν w β s g) = kernel Δ ν w β 0 g
  simp only [kernel_eq]
  congr 1
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    simp only [Function.comp_apply,F,X,D,pair_exchange h]
    simp only [exchange,fill_sub h,pairWeight,div_mul_eq_mul_div,mul_assoc,
      integral_div,integral_const_mul]
    rw [mul_div_assoc]
  · apply integral_congr_ae
    filter_upwards with p
    simp only [F,D,X,integral_mul_const,hi']

end Orientation.Ext.Square.Gibbs

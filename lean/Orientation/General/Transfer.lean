import Orientation.Joint.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Transfer a finite matrix comparison to integration on an additive quotient.
The reference measure is given in representatives. Only integrals of invariant
functions have to be translation invariant. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Orientation.Ext
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {μ : Measure X}

def Invariant (Γ : AddSubgroup X) (f : X → ℝ) := ∀ v ∈ Γ, ∀ p, f (v+p) = f p

structure QuotientData (μ : Measure X) (Γ : AddSubgroup X) (Q : X → ℝ) : Prop where
  translate : ∀ f : X → ℝ, Invariant Γ f → ∀ v,
    (∫ p, f (v+p) ∂μ) = ∫ p, f p ∂μ
  translate_int : ∀ f : X → ℝ, Invariant Γ f → ∀ v, Integrable f μ →
    Integrable (fun p => f (v+p)) μ
  gauge : Invariant Γ Q
  measurable : Measurable Q
  nn : ∀ x, 0 ≤ Q x
  pair : ∀ x y, Q (x+y) + Q (-x+y) = 2*Q x + 2*Q y
  integrable : ∀ t : ℝ, 0 < t → Integrable (fun x => exp (-t * Q x)) μ
  pos : ∀ t : ℝ, 0 < t → 0 < ∫ x, exp (-t * Q x) ∂μ

namespace QuotientData
variable {Γ : AddSubgroup X} {Q f : X → ℝ} (h : QuotientData μ Γ Q)
  [SFinite μ] [MeasurableAdd₂ X]

def bell (Q : X → ℝ) (t : ℝ) (x : X) := exp (-t * Q x)
def overlap (μ : Measure X) (Q : X → ℝ) (t : ℝ) (x : X) :=
  (∫ y, bell Q t y * bell Q t (x+y) ∂μ) / ∫ y, bell Q (2*t) y ∂μ

omit [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] in
lemma bell_square (t : ℝ) (p : X) : bell Q t p ^ 2 = bell Q (2*t) p := by
  rw [pow_two,bell,← exp_add,bell]
  congr 1
  ring

include h
omit [SFinite μ] [MeasurableAdd₂ X] in
lemma bell_pair (t : ℝ) (x y : X) :
    2 * bell Q t x * bell Q t y ≤ bell Q t (x+y) + bell Q t (-x+y) := by
  have he : (bell Q t x * bell Q t y)^2 = bell Q t (x+y) * bell Q t (-x+y) := by
    simp only [bell,pow_two,← exp_add]
    congr 1
    linarith only [congrArg (fun a => t*a) (h.pair x y)]
  apply (sq_le_sq₀ (by unfold bell; positivity) (by unfold bell; positivity)).mp
  nlinarith only [sq_nonneg (bell Q t (x+y) - bell Q t (-x+y)),he]

omit [SFinite μ] [MeasurableAdd₂ X] in
lemma bell_le {t : ℝ} (ht : 0 < t) (p : X) : bell Q t p ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (h.nn _))

omit [SFinite μ] [MeasurableAdd₂ X] in
lemma measurable_bell (t : ℝ) : Measurable (bell Q t) :=
  (measurable_const.mul h.measurable).exp

omit [SFinite μ] [MeasurableAdd₂ X] in
lemma invariant_bell (t : ℝ) : Invariant Γ (bell Q t) := by
  intro m hm p
  simp [bell,h.gauge m hm]

omit [SFinite μ] [MeasurableAdd₂ X] in
private lemma times {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {F : Y → ℝ}
    {a : Y → X} {t : ℝ} (ht : 0 < t) (ha : Measurable a) (hi : Integrable F ν) :
    Integrable (fun x => bell Q t (a x) * F x) ν := by
  refine hi.norm.mono' (((h.measurable_bell t).comp ha).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  change ‖bell Q t (a x) * F x‖ ≤ ‖F x‖
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0 < bell Q t (a x) from exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.bell_le ht _)

omit [SFinite μ] [MeasurableAdd₂ X] in
lemma overlap_bounds {t : ℝ} (ht : 0 < t) (x : X) :
    bell Q t x ≤ overlap μ Q t x ∧ overlap μ Q t x ≤ 1 := by
  have hp : 0 < ∫ y, bell Q (2*t) y ∂μ := h.pos _ (by positivity)
  have hi : Integrable (bell Q (2*t)) μ := h.integrable _ (by positivity)
  have prod (v : X) : Integrable (fun y => bell Q t y * bell Q t (v+y)) μ :=
    h.times ht measurable_id (h.translate_int _ (h.invariant_bell _) v (h.integrable t ht))
  have he : (∫ y, bell Q t y * bell Q t (-x+y) ∂μ) =
      ∫ y, bell Q t y * bell Q t (x+y) ∂μ := by
    rw [← h.translate (fun y => bell Q t y * bell Q t (-x+y))
      (by intro m hm p; dsimp only; rw [h.invariant_bell t m hm,add_left_comm,h.invariant_bell t m hm]) x]
    simp only [neg_add_cancel_left,mul_comm (bell Q t (x+_))]
  unfold overlap
  rw [le_div_iff₀ hp,div_le_iff₀ hp,one_mul]
  constructor
  · have H := integral_mono (hi.const_mul (2*bell Q t x))
      ((prod x).add (prod (-x))) (fun y => by
        simp only [Pi.add_apply]
        rw [← bell_square]
        linarith only [mul_le_mul_of_nonneg_left (h.bell_pair t x y)
          (show 0 ≤ bell Q t y from exp_nonneg _)])
    simp only [Pi.add_apply] at H
    rw [integral_add (prod x) (prod (-x)),integral_const_mul,he] at H
    linarith only [H]
  · have H := integral_mono ((prod x).const_mul 2)
      (hi.add (h.translate_int _ (h.invariant_bell _) x hi)) (fun y => by
        simp only [Pi.add_apply]
        rw [← bell_square,← bell_square]
        nlinarith [sq_nonneg (bell Q t y - bell Q t (x+y))])
    simp only [Pi.add_apply] at H
    rw [integral_const_mul,integral_add hi (h.translate_int _ (h.invariant_bell _) x hi),
      h.translate _ (h.invariant_bell _) x] at H
    linarith only [H]

lemma positive_overlap (hi : Integrable f μ) (hg : Invariant Γ f) (he : ∀ p, f (-p) = f p)
    (hs : ∀ n : ℕ, ∀ x : Fin n → X, 0 ≤ ∑ i, ∑ j, f (x i - x j))
    {t : ℝ} (ht : 0 < t) : 0 ≤ ∫ p, overlap μ Q t p * f p ∂μ := by
  have hw : Integrable (bell Q t) μ := h.integrable t ht
  have hsub (x : X) : Integrable (fun y => bell Q t y * f (y-x)) μ := by
    simpa only [id_eq,sub_eq_neg_add] using
      h.times ht measurable_id (h.translate_int f hg (-x) hi)
  have hswap (x : X) :
      bell Q t x * (∫ y, bell Q t y * f (y-x) ∂μ) =
        ∫ y, bell Q t (y+x) * (bell Q t x * f y) ∂μ := by
    have hh : Invariant Γ (fun y => bell Q t y * f (y-x)) := by
      intro m hm y
      dsimp only
      rw [h.invariant_bell t m hm,add_sub_assoc,hg m hm]
    rw [← h.translate _ hh x,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only
      rw [add_sub_cancel_left,add_comm x y,mul_left_comm])
  have hprod : Integrable (fun z : X × X =>
      bell Q t (z.2+z.1) * (bell Q t z.1 * f z.2)) (μ.prod μ) :=
    h.times ht (measurable_snd.add measurable_fst) (hw.mul_prod hi)
  have houter : Integrable (fun x => bell Q t x * ∫ y, bell Q t y * f (y-x) ∂μ) μ := by
    simp_rw [hswap]
    exact hprod.integral_prod_left
  have ha := Joint.average (fun x y => f (y-x)) (bell Q t)
    (fun _ => exp_nonneg _) hw (h.pos t ht) (fun x y => by rw [← he (y-x),neg_sub])
    (f 0) (by simp) (fun n x => by rw [Finset.sum_comm]; exact hs n x) hsub houter
  change 0 ≤ ∫ x, bell Q t x * (∫ y, bell Q t y * f (y-x) ∂μ) ∂μ at ha
  simp_rw [hswap] at ha
  rw [integral_integral_swap hprod] at ha
  have hh (x y : X) : bell Q t (y+x) * (bell Q t x * f y) =
      bell Q t x * bell Q t (y+x) * f y := by ring
  simp_rw [hh,integral_mul_const] at ha
  unfold overlap
  simp_rw [div_mul_eq_mul_div,integral_div]
  exact div_nonneg ha (h.pos _ (by positivity)).le

theorem positive_integral (hm : Measurable f) (hi : Integrable f μ)
    (hg : Invariant Γ f) (he : ∀ p, f (-p) = f p)
    (hs : ∀ n : ℕ, ∀ x : Fin n → X, 0 ≤ ∑ i, ∑ j, f (x i - x j)) :
    0 ≤ ∫ p, f p ∂μ := by
  have hm' (t : ℝ) : Measurable (overlap μ Q t) := by
    have hm₂ : Measurable (fun z : X × X => bell Q t z.2 * bell Q t (z.1+z.2)) :=
      ((h.measurable_bell t).comp measurable_snd).mul
        ((h.measurable_bell t).comp (measurable_fst.add measurable_snd))
    exact (hm₂.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.div_const _
  have ht : Tendsto (fun t : ℝ => ∫ p, overlap μ Q t p * f p ∂μ)
      (𝓝[>] 0) (𝓝 (∫ p, f p ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖)
    · exact Eventually.of_forall fun t => ((hm' t).mul hm).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall fun x => by
        have hb := h.overlap_bounds (show 0 < t from ht) x
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ((exp_nonneg _).trans hb.1)]
        exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    · exact hi.norm
    · apply Eventually.of_forall
      intro p
      have hh : Tendsto (fun t => bell Q t p) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun t => bell Q t p) := by unfold bell; fun_prop
        simpa [bell] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      have hl : Tendsto (fun t => overlap μ Q t p) (𝓝[>] 0) (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (h.overlap_bounds ht p).1)
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (h.overlap_bounds ht p).2)
      simpa using hl.mul_const (f p)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.positive_overlap hi hg he hs ht

theorem comparison {ρ u : X → ℝ} (hm : Measurable ρ) (hi : Integrable ρ μ)
    (hg : Invariant Γ ρ) (he : ∀ p, ρ (-p) = ρ p)
    (hu : Measurable u) (hv : Invariant Γ u) (hd : ∀ x y, u (x-y) = u x - u y)
    (hpos : 0 < ∫ p, ρ p ∂μ) {r : ℝ}
    (hc : ∀ n : ℕ, ∀ x : Fin n → X, Joint.Compare (fun i j => ρ (x i-x j)) (u ∘ x) r) :
    exp (-r) ≤ (∫ p, ρ p * cos (u p) ∂μ) / ∫ p, ρ p ∂μ := by
  have hi' : Integrable (fun p => ρ p * cos (u p)) μ := by
    refine hi.norm.mono' (hm.mul hu.cos).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  rw [le_div_iff₀ hpos,mul_comm,← integral_mul_const,← sub_nonneg,
    ← integral_sub hi' (hi.mul_const _)]
  simp only [← mul_sub]
  apply h.positive_integral (f := fun p => ρ p * (cos (u p) - exp (-r)))
    (hm.mul (hu.cos.sub measurable_const))
  · simp only [mul_sub]
    exact hi'.sub (hi.mul_const _)
  · intro m h' p
    dsimp only
    rw [hg m h',hv m h']
  · intro p
    have hu₀ := hd p p
    rw [sub_self,sub_self] at hu₀
    have hn : u (-p) = -u p := by simpa [hu₀] using hd 0 p
    rw [he,hn,cos_neg]
  · intro n x
    simpa only [Function.comp_apply,hd] using (hc n x).test

end QuotientData
end Orientation.Ext

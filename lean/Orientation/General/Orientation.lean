import Orientation.General.Weights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! From rotation second moments to both orientation characters. -/
noncomputable section
open MeasureTheory Real
namespace Orientation.Ext

variable {g : Geometry} {D : Domain} {L : Law} {w : Core} {β : ℝ}

lemma orientation_of_moments (hn : Normalized g D L w β) (hb : 0 < β)
    {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x, sites D x →
      Integrable (fun p => density g D L w β 0 0 0 p * omega g D x (install g D 0 p)^2)
        (measure g D) ∧ sample g D L w β 0 (fun s => omega g D x s ^ 2) ≤ C/β) :
    OrientationBound g D (sample g D L w β 0) (72*C) β := by
  let ρ := density g D L w β 0 0 0
  let μ := measure g D
  let Z := mass g D L w β 0 0 0
  let u := fun x p => omega g D x (install g D 0 p)
  have hu (x : T) : Measurable (u x) := by
    apply measurable_from_prod_countable_right
    intro m
    apply Continuous.measurable
    apply Continuous.div_const
    refine continuous_finsetSum _ fun e _ => ?_
    have h := distortion_cont g D 0 m e
    exact (continuous_const.mul h.fst).add (continuous_const.mul h.snd)
  have hz : 0 < Z := hn.mass_pos 0 0
  have hi : Integrable ρ μ := hn.integrable 0 0
  have hρ (p) : 0 ≤ ρ p := density_nn _ _ _ _ _ _ _ _ _
  have hk : 0 ≤ C/β := div_nonneg hC hb.le
  have hs : symmetry g ^ 2 ≤ 36 := by cases g <;> norm_num [symmetry]
  have hcos (x y : Draw g D → ℝ) (hx : Measurable x) (hy : Measurable y)
      (ix : Integrable (fun p => ρ p * x p ^ 2) μ) (iy : Integrable (fun p => ρ p * y p ^ 2) μ)
      (mx : (∫ p, ρ p * x p ^ 2 ∂μ) / Z ≤ C/β) (my : (∫ p, ρ p * y p ^ 2 ∂μ) / Z ≤ C/β) :
      1 - 72*C/β ≤ (∫ p, ρ p * cos (symmetry g * (x p - y p)) ∂μ) / Z := by
    have ic : Integrable (fun p => ρ p * cos (symmetry g * (x p - y p))) μ := by
      refine hi.norm.mono' ((density_measurable _ _ _ _ _ _ _ _).mul
        (measurable_const.mul (hx.sub hy)).cos).aestronglyMeasurable (Filter.Eventually.of_forall
          fun p => ?_)
      rw [norm_mul,Real.norm_eq_abs (cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
    have H := integral_mono (hi.sub ((ix.add iy).const_mul 36)) ic (fun p => by
      have h := one_sub_sq_div_two_le_cos (x := symmetry g * (x p - y p))
      rw [mul_pow] at h
      have h' : 1 - 36 * (x p ^ 2 + y p ^ 2) ≤ cos (symmetry g * (x p - y p)) := by
        linarith only [h,mul_le_mul_of_nonneg_right hs (sq_nonneg (x p-y p)),sq_nonneg (x p+y p)]
      simp only [Pi.sub_apply,Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_left h' (hρ p)])
    simp only [Pi.sub_apply,Pi.add_apply] at H
    erw [integral_sub hi ((ix.add iy).const_mul _),integral_const_mul,integral_add ix iy] at H
    rw [div_le_iff₀ hz] at mx my
    rw [le_div_iff₀ hz,mul_div_assoc]
    have hZ : (∫ p, ρ p ∂μ) = Z := rfl
    linarith only [H,mx,my,hZ]
  intro x y hx hy
  obtain ⟨ix,mx⟩ := hr x hx
  obtain ⟨iy,my⟩ := hr y hy
  have h₁ := hcos (u x) 0 (hu x) measurable_const ix (by simp) mx (by simpa using hk)
  refine ⟨mx.trans (by rw [mul_div_assoc]; linarith),?_,hcos _ _ (hu x) (hu y) ix iy mx my⟩
  simp only [Pi.zero_apply,sub_zero] at h₁
  exact h₁

end Orientation.Ext

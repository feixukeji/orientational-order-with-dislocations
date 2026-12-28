import Orientation.General.Box.Waves.Slots

/-! All structure factors on a free or periodic grid. For a square array
the boundary wave may occur twice; the local error, including the four-slot
case, is controlled in a single application of the local comparison. -/
noncomputable section
open Real Finset MeasureTheory
open Orientation.Ext.Square.Fourier (copies copies_sq)
namespace Orientation.Ext.Grid

variable {G : Grid} {g : Geometry} {L : Law} {w : Core} {β ε : ℝ}
  {I : Finset Slot} {k : V}

private lemma combine_moment {D : Domain} (hn : Normalized g D L w β)
    {a b f : Config → ℝ} {c : ℝ} (hc : c^2 ≤ 4)
    (hf : ∀ s, f s = c * a s + b s)
    (hm : Measurable (fun z => f (install g D 0 z)))
    (ha : Integrable (fun z => source g D L w β z * a (install g D 0 z)^2) (measure g D))
    (hb : Integrable (fun z => source g D L w β z * b (install g D 0 z)^2) (measure g D)) :
    Integrable (fun z => source g D L w β z * f (install g D 0 z)^2) (measure g D) ∧
    sample g D L w β 0 (fun s => f s ^ 2) ≤
      5 * (sample g D L w β 0 (fun s => a s ^ 2) + sample g D L w β 0 (fun s => b s ^ 2)) := by
  let ρ := source g D L w β
  let u := install g D 0
  have hρ (z) : 0 ≤ ρ z := density_nn _ _ _ _ _ _ _ _ _
  have hs (s : Config) : f s ^ 2 ≤ 5 * (a s ^ 2 + b s ^ 2) := by
    rw [hf]
    linarith only [sq_nonneg (a s - c * b s),
      mul_le_mul_of_nonneg_right hc (sq_nonneg (a s)),
      mul_le_mul_of_nonneg_right hc (sq_nonneg (b s))]
  have hle (z) : ρ z * f (u z)^2 ≤
      5 * (ρ z * a (u z)^2 + ρ z * b (u z)^2) := by
    rw [← mul_add,mul_left_comm (5:ℝ)]
    exact mul_le_mul_of_nonneg_left (hs _) (hρ z)
  have hi : Integrable (fun z => ρ z * f (u z)^2) (measure g D) := by
    apply ((ha.add hb).const_mul 5).mono'
    · exact ((density_measurable _ _ _ _ _ _ _ _).mul (hm.pow_const 2)).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hρ _) (sq_nonneg _))]
    exact hle z
  refine ⟨hi,?_⟩
  have hu := integral_mono hi ((ha.add hb).const_mul 5) hle
  simp only [Pi.add_apply,integral_const_mul,integral_add ha hb] at hu
  unfold sample
  rw [← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hu (hn.mass_pos 0 0).le

lemma square_wave_part (hn : Normalized .square G.dom L w β)
    (hq : ChargeBound .square G.dom (sample .square G.dom L w β 0) ε)
    (hl : G.LocalBound .square L w β ε) (he : 0 ≤ ε)
    (hI : I ∈ spectra .square) (hk : waveOK .square G.dom k)
    (ξ : Pol) (p : ℂ → ℝ) (hz : p 0 = 0) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖)
    (ha : ∀ s, p (amplitude .square G.dom I k ξ s) = G.squarePart I k ξ p s) :
    WavePart .square G.dom L w β I k
      (64 * ε * size G.dom * (sq k + correction G.dom)) ξ p := by
  obtain ⟨hi₁,h₁⟩ := primary_moment hn hq he hk ξ p hz hp
  obtain ⟨hi₂,h₂⟩ := correction_moment hl he I k ξ hp
  have hm : Measurable (fun z => G.squarePart I k ξ p (install .square G.dom 0 z)) := by
    apply measurable_from_prod_countable_right
    intro m
    exact measurable_const (a := G.squarePart I k ξ p (install .square G.dom 0 (m,0)))
  have hh := combine_moment hn (copies_sq I) (G.squarePart_decomp hI k ξ p) hm hi₁ hi₂
  unfold WavePart
  simp only [ha]
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hpos : 0 ≤ ε * size G.dom * (sq k + correction G.dom) * ∑ i, ‖ξ i‖^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg he (Nat.cast_nonneg _))
      (add_nonneg (sq_nonneg' _) G.wave_correction_nn)) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [h₁,h₂,hpos]

theorem square_spectrum (hn : Normalized .square G.dom L w β)
    (hq : ChargeBound .square G.dom (sample .square G.dom L w β 0) ε)
    (hl : G.LocalBound .square L w β ε) (he : 0 ≤ ε) :
    SpectrumBound .square G.dom (sample .square G.dom L w β 0) 128 ε := by
  intro I hI k hk
  refine spectrum_of_parts G.wave_size_pos ?_
    (fun ξ => square_wave_part hn hq hl he hI hk ξ Complex.re rfl
      (fun z u => Complex.abs_re_le_norm (z-u)) (square_re G I k ξ))
    (fun ξ => square_wave_part hn hq hl he hI hk ξ Complex.im rfl
      (fun z u => Complex.abs_im_le_norm (z-u)) (square_im G I k ξ))
  exact le_of_eq (by ring)

theorem tri_spectrum (hn : Normalized .tri G.dom L w β)
    (hq : ChargeBound .tri G.dom (sample .tri G.dom L w β 0) ε) (he : 0 ≤ ε) :
    SpectrumBound .tri G.dom (sample .tri G.dom L w β 0) 24 ε := by
  intro I hI k hk
  have hi : I = Free.primary .tri := mem_singleton.mp hI
  rw [hi]
  exact primary_spectrum hn hq he hk

theorem spectrum_bound (hl : G.LocalBound g L w β ε) (hn : Normalized g G.dom L w β)
    (hq : ChargeBound g G.dom (sample g G.dom L w β 0) ε) (he : 0 ≤ ε) :
    SpectrumBound g G.dom (sample g G.dom L w β 0) 128 ε := by
  cases g
  · intro I hI k hk ξ
    obtain ⟨him,hlo,hhi⟩ := tri_spectrum hn hq he I hI k hk ξ
    refine ⟨him,hlo,hhi.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) he)
        (add_nonneg (sq_nonneg' _) G.wave_correction_nn)) (sum_nonneg fun _ _ => sq_nonneg _)
  · exact square_spectrum hn hq hl he

end Orientation.Ext.Grid

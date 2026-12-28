import Orientation.Square.Waves
import Orientation.General.SquareIntegral

/-! Simultaneous spectral bounds for the square boundary, either diagonal
pair, and the sum of all four triangles, at their respective centers. -/
noncomputable section
open MeasureTheory Finset
namespace Orientation.Ext.Square

variable {Λ : Region} {ν : Dir → ℝ} {w : Core} {β C ε : ℝ}

lemma wave_part (hc : Characteristic Λ ν w β C ε)
    (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hb : 0 < β) (hC : 0 ≤ C) (he : 0 ≤ ε)
    {I : Finset Slot} (hI : I ∈ spectra .square) (k : V) (ξ : Pol) (p : ℂ → ℝ)
    (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖)
    (ha : ∀ s, p (amplitude .square (.fixed Λ) I k ξ s) = slotSum Λ I (waveTest k ξ p) s) :
    WavePart .square (.fixed Λ) (.springs ν) w β I k
      (1400 * ε * Λ.card * sq k) ξ p := by
  let u := waveTest k ξ p
  let h := primaryTest I u
  let g := secondaryTest I u
  obtain ⟨H,hH,hcost⟩ := wave_budget Λ I k ξ hp
  obtain ⟨hi,hm⟩ := hc.moment hn hb hC he 0 h g H hH
  have hh (z : FixedDraw Λ) :
      p (amplitude .square (.fixed Λ) I k ξ (state z)) ^ 2 = phase 0 h g z ^ 2 := by
    rw [ha,slot_phase hI,neg_sq]
  change (Integrable (fun z => ρ Λ ν w β z *
    p (amplitude .square (.fixed Λ) I k ξ (state z)) ^ 2) (ref Λ)) ∧
    avg ν w β (fun z : FixedDraw Λ =>
      p (amplitude .square (.fixed Λ) I k ξ (state z)) ^ 2) ≤ _
  simp_rw [hh]
  refine ⟨hi,hm.trans ?_⟩
  rw [show stressCost Λ 0 = 0 by simp [stressCost],mul_zero,zero_add]
  change H + siteCost Λ g ≤ 700 * Λ.card * waveSize k ξ at hcost
  unfold waveSize at hcost
  linarith only [mul_le_mul_of_nonneg_left hcost he]

theorem spectrum_bound (hc : Characteristic Λ ν w β C ε)
    (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hb : 0 < β) (hC : 0 ≤ C) (he : 0 ≤ ε) (hΛ : Λ.Nonempty) :
    SpectrumBound .square (.fixed Λ) (law Λ ν w β) 2800 ε := by
  intro I hI k _
  refine spectrum_of_parts (M := 1400 * ε * Λ.card * sq k) ?_ ?_
    (fun ξ => wave_part hc hn hb hC he hI k ξ Complex.re
      (fun z u => Complex.abs_re_le_norm (z-u)) (amplitude_re _ _ _ ξ))
    (fun ξ => wave_part hc hn hb hC he hI k ξ Complex.im
      (fun z u => Complex.abs_im_le_norm (z-u)) (amplitude_im _ _ _ ξ))
  · exact card_pos.mpr hΛ
  · simp only [correction,size]
    exact le_of_eq (by ring)

lemma spectrum_bound_of_le (hc : Characteristic Λ ν w β C ε)
    (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hb : 0 < β) (hC : 0 ≤ C) (he : 0 ≤ ε) (hΛ : Λ.Nonempty)
    {D η : ℝ} (hd : 2800 * ε ≤ D * η) :
    SpectrumBound .square (.fixed Λ) (law Λ ν w β) D η := by
  intro I hI k hk ξ
  obtain ⟨him,hlo,hhi⟩ := spectrum_bound hc hn hb hC he hΛ I hI k hk ξ
  refine ⟨him,hlo,hhi.trans ?_⟩
  simp only [correction,add_zero]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (sq_nonneg' _))
    (sum_nonneg fun _ _ => sq_nonneg _)

end Orientation.Ext.Square

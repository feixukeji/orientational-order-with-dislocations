import Orientation.General.Distortion.Edges
import Orientation.General.Distortion.Position
import Orientation.General.Symbol.Stability

/-! Simultaneous distortion and positional estimates under the stability
hypotheses of the finite-range model. -/
noncomputable section
open Finset Real MeasureTheory
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region} {K : Kernel} {w : Core} {β D E : ℝ}

lemma EdgeMoment.integrable (h : EdgeMoment g Λ K w β D) (A : Finset Bond)
    (ha : ∀ e ∈ A, observes g (.fixed Λ) e) (G : Field) :
    Integrable (fun p => density g (.fixed Λ) (.quadratic K) w β 0 0 0 p *
      (∑ e ∈ A, dot (G e) (distortion g (.fixed Λ) (install g (.fixed Λ) 0 p) e))^2)
      (measure g (.fixed Λ)) :=
  (h A ha G).1

lemma EdgeMoment.mono (h : EdgeMoment g Λ K w β D) (hb : 0 ≤ β) (hde : D ≤ E) :
    EdgeMoment g Λ K w β E := by
  intro A ha G
  obtain ⟨hi,hu⟩ := h A ha G
  exact ⟨hi,hu.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hde hb)
    (sum_nonneg fun _ _ => sq_nonneg' _))⟩

theorem distortion_bounds (hk : stable g K) :
    ∃ C₀ D : ℝ, 0 < C₀ ∧ 0 < D ∧
    ∀ w₀ w, coreOK g w₀ w → let l := min 1 w₀
    ∀ β : ℝ, C₀*l⁻¹*log (2/l) ≤ β → ∀ Λ : Region,
      EdgeMoment g Λ K w β D ∧
      EdgeBound g (.fixed Λ) (sample g (.fixed Λ) (.quadratic K) w β 0) D β ∧
      ∀ v, dualVector g v → ∀ x y,
        (2+distance g x y)^(-D * sq v / β) ≤
          sample g (.fixed Λ) (.quadratic K) w β 0 (position g (.fixed Λ) v x y) := by
  obtain ⟨C,hc,hs⟩ := symbol_stability g K hk
  obtain ⟨T₁,D₁,ht₁,hd₁,h₁⟩ := edge_moments hk hs hc
  obtain ⟨T₂,D₂,_,_,h₂⟩ := position_lower hk hs hc
  refine ⟨max T₁ T₂,max D₁ D₂,lt_max_of_lt_left ht₁,lt_max_of_lt_left hd₁,?_⟩
  intro w₀ w hw l β ht Λ
  have hl : 0 < l := lt_min zero_lt_one hw.1
  have hlog : 0 ≤ log (2/l) := by
    apply log_nonneg
    rw [le_div_iff₀ hl]
    linarith only [show l ≤ 1 from min_le_left _ _]
  have htemp (t : ℝ) (hle : t ≤ max T₁ T₂) : t*l⁻¹*log (2/l) ≤ β :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (inv_nonneg.mpr hl.le)) hlog) ht
  have hb : 0 ≤ β := le_trans (by positivity) (htemp T₁ (le_max_left _ _))
  have hedge := (h₁ w₀ w hw β (htemp T₁ (le_max_left _ _)) Λ).mono hb (le_max_left D₁ D₂)
  refine ⟨hedge,hedge.bound,?_⟩
  intro v hv x y
  apply le_trans _ (h₂ w₀ w hw β (htemp T₂ (le_max_right _ _)) Λ v hv x y)
  have hr : 0 ≤ distance g x y := sqrt_nonneg _
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) (sq_nonneg' _)) hb

end Orientation.Ext.Range

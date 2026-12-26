import Orientation.Infinite.Net
import Orientation.Infinite.Centering

/-!
# Infinite-volume Gibbs state

The averaged laws use a double-sized box around each possible center. Weak
limits initially live in the product of the closed cells and discrete slips.
The single-site conditional laws give the half-open representative convention
back. The spectral construction averages finite-volume Fourier polynomials of
the limiting field, keeping the two face offsets until the final contraction.
-/
noncomputable section
open MeasureTheory
namespace Orientation

lemma spectrum_mono {μ : Measure State} {C ε C' ε' : ℝ} (h : InfiniteSpectrum μ C ε)
    (hle : C*ε ≤ C'*ε') : InfiniteSpectrum μ C' ε' := by
  obtain ⟨R,hR,hp,hi,hm⟩ := h
  refine ⟨R,hR,hp,hi,?_⟩
  filter_upwards [hm] with k hk
  intro ξ
  have hh := hk ξ
  exact ⟨hh.1,hh.2.1,hh.2.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (sq_nonneg' _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

/-- Explicit version for combination with finite-volume estimates. -/
theorem infinite_of_finite_explicit {K : Prefactor} {w₀ : ℝ} {w : Core} {β C c ε : ℝ}
    (hw : admissibleCore w₀ w) (hb : 0 < β) (hC : 0 < C) (he : 0 ≤ ε)
    (ht : 144*C < β) (H : FiniteBounds w β C c ε K) :
    InfiniteState w β (144*C) c (144*ε) K := by
  obtain ⟨μ,hμ⟩ := Infinite.state_exists hw hb hC H
  have hq : Infinite.ChargeData μ ε := ⟨he,hμ.invariant,hμ.charge,hμ.face_int⟩
  apply Infinite.assemble (by norm_num : (12:ℝ) ≤ 144) hw hb hC he ht hμ
  apply spectrum_mono (Infinite.spectrum hq)
  have hmin := Infinite.min_C hw hb hC H
  linarith only [mul_le_mul_of_nonneg_right hmin he,he]

/-- Theorem E. The universal factor is 144 and the prefactor is unchanged. -/
theorem infinite_of_finite :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ K : Prefactor, (∀ δ v, 0 < K δ v) →
    ∃ K' : Prefactor, (∀ δ v, 0 < K' δ v) ∧
    ∀ w₀ : ℝ, ∀ w : Core, admissibleCore w₀ w → ∀ β C c ε : ℝ,
    0 < β → 0 < C → 0 < c → 0 ≤ ε → A*C < β →
    FiniteBounds w β C c ε K → InfiniteState w β (A*C) c (A*ε) K' := by
  refine ⟨144,by norm_num,fun K hK => ⟨K,hK,?_⟩⟩
  intro w₀ w hw β C c ε hb hC _ he ht H
  exact infinite_of_finite_explicit hw hb hC he ht H

end Orientation

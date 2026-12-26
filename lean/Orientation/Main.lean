import Orientation.Joint.Results
import Orientation.Infinite

/-!
# Theorem 1

The finite-volume estimates and the infinite-volume state share one set of
constants. The finite-volume constant is multiplied by 144, the factor lost in
the limit, and the temperature threshold is raised accordingly.
-/
noncomputable section
open Real
namespace Orientation

lemma sq_nn (v : V) : 0 ≤ sq v := by
  simp only [sq,dot]; nlinarith [mul_self_nonneg v.1,mul_self_nonneg v.2]

lemma EdgeBound.mono {E : Expectation} {C D β : ℝ} (h : EdgeBound E C β)
    (hb : 0 < β) (hCD : C ≤ D) : EdgeBound E D β := fun S G =>
  (h S G).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCD hb.le)
    (Finset.sum_nonneg fun _ _ => sq_nn _))

lemma OrientationBound.mono {E : Expectation} {C D β : ℝ} (h : OrientationBound E C β)
    (hb : 0 < β) (hCD : C ≤ D) : OrientationBound E D β := by
  intro x y
  have hd : C/β ≤ D/β := div_le_div_of_nonneg_right hCD hb.le
  obtain ⟨h1,h2,h3⟩ := h x y
  exact ⟨h1.trans hd,by linarith,by linarith⟩

lemma ChargeBound.mono {E : Expectation} {ε δ : ℝ} (h : ChargeBound E ε)
    (he : ε ≤ δ) : ChargeBound E δ := fun D u =>
  (h D u).trans (mul_le_mul_of_nonneg_right he (finsum_nonneg fun _ => sq_nn _))

lemma SpectrumBound.mono {Λ : Region} {E : Expectation} {C D ε δ : ℝ}
    (h : SpectrumBound Λ E C ε) (hle : C*ε ≤ D*δ) : SpectrumBound Λ E D δ := by
  intro k ξ
  have hh := h k ξ
  exact ⟨hh.1,hh.2.1,hh.2.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (sq_nn _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

lemma PositionBound.mono {E : Expectation} {C D c β : ℝ} {K : Prefactor}
    {bulk : T → ℝ → Prop} (h : PositionBound E C c β K bulk)
    (hb : 0 < β) (hCD : C ≤ D) : PositionBound E D c β K bulk := by
  intro v hv hnv x y hr
  obtain ⟨h1,h2⟩ := h v hv hnv x y hr
  refine ⟨le_trans (rpow_le_rpow_of_exponent_le (by linarith) ?_) h1,h2⟩
  apply div_le_div_of_nonneg_right _ hb.le
  nlinarith [mul_le_mul_of_nonneg_right hCD (sq_nn v)]

lemma Response.mono {Λ : Region} {w : Core} {β C D ε δ : ℝ} (h : Response Λ w β C ε)
    (hb : 0 < β) (hle : C*ε ≤ D*δ) : Response Λ w β D δ := by
  intro F
  obtain ⟨h1,h2,h3⟩ := h F
  refine ⟨h1,h2,h3.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · nlinarith [mul_le_mul_of_nonneg_right hle hb.le]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Theorem 1** of the paper, triangular crystal. -/
theorem main : Theorem1 := by
  obtain ⟨C₀,C,c,h₀,hC,hc,K,hK,H⟩ := finite_volume
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C₀ + (144*C+1)/log 2,144*C,c,by positivity,by positivity,hc,K,hK,?_⟩
  intro w₀ w hw l β ht ε
  have hl : 0 < l := lt_min zero_lt_one hw.1
  have hl1 : l ≤ 1 := min_le_left _ _
  have hinv : 1 ≤ l⁻¹ := (one_le_inv₀ hl).2 hl1
  have hlog : log 2 ≤ log (2/l) := by
    apply log_le_log (by norm_num)
    rw [le_div_iff₀ hl]; linarith
  have hprod : log 2 ≤ l⁻¹ * log (2/l) := by nlinarith
  have hsplit : (C₀ + (144*C+1)/log 2) * l⁻¹ * log (2/l) =
      C₀ * l⁻¹ * log (2/l) + (144*C+1)/log 2 * (l⁻¹ * log (2/l)) := by ring
  have hextra : 144*C+1 ≤ (144*C+1)/log 2 * (l⁻¹ * log (2/l)) := by
    calc 144*C+1 = (144*C+1)/log 2 * log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hbase : 0 ≤ C₀ * l⁻¹ * log (2/l) := by
    have := hl2.trans_le hlog
    positivity
  have hb1 : C₀ * l⁻¹ * log (2/l) ≤ β := by linarith [hC]
  have hb2 : 144*C < β := by linarith
  have hb : 0 < β := by linarith
  have hexp : 0 < exp (-c*l*β) := exp_pos _
  have he : ε = 144 * (C * exp (-c*l*β)) := by simp only [ε]; ring
  have hCD : C ≤ 144*C := by linarith
  have hed : C * exp (-c*l*β) ≤ ε := by rw [he]; nlinarith [mul_pos hC hexp]
  have hCe : C * (C * exp (-c*l*β)) ≤ 144*C*ε := by
    have := mul_pos hC hexp
    exact mul_le_mul hCD hed this.le (by positivity)
  have HF := H w₀ w hw β hb1
  refine ⟨fun Λ hn => ?_,?_⟩
  · obtain ⟨n,e,o,q,s,p,r⟩ := HF Λ hn
    exact ⟨n,e.mono hb hCD,o.mono hb hCD,q.mono hed,s.mono hCe,p.mono hb hCD,r.mono hb hCe⟩
  · rw [he]
    refine infinite_of_finite_explicit hw hb hC (by positivity) hb2 fun Λ hn => ?_
    obtain ⟨-,e,-,q,-,p,-⟩ := HF Λ hn
    exact ⟨e,q,p⟩

end Orientation

import Orientation.Infinite.Modes

/-! The second moments in InfiniteSpectrum are covariances. Stationarity
and the charge estimate force the mean of each channel to vanish. -/
noncomputable section
open MeasureTheory
namespace Orientation.Infinite

variable {μ : Measure State} [IsProbabilityMeasure μ] {ε : ℝ}

private lemma mean_sq_le {f : State → ℂ} (h : MemLp f 2 μ) :
    ‖∫ s, f s ∂μ‖^2 ≤ ∫ s, ‖f s‖^2 ∂μ := by
  let m := ∫ s, ‖f s‖ ∂μ
  have hi := (h.integrable (by norm_num)).norm
  have hs := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have he := integral_mono ((hi.const_mul (2*m)).sub (integrable_const (m^2))) hs
    (fun s => by dsimp; nlinarith [sq_nonneg (‖f s‖-m)])
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hi.const_mul (2*m)) (integrable_const (m^2)),integral_const_mul,
    integral_const] at he
  simp only [probReal_univ,one_smul] at he
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans
  unfold m at he
  linarith only [he]

lemma mode_zero_integral (H : ChargeData μ ε) (n : ℕ) (i : Channel) :
    (∫ s, mode n 0 i s ∂μ) = (vol n : ℂ) * ∫ s, Q 0 i s ∂μ := by
  have h (x : T) : (∫ s, Q x i s ∂μ) = ∫ s, Q 0 i s ∂μ := by
    have he := integral_map (μ := μ) (cont_shift x).measurable.aemeasurable
      (Q_cont 0 i).measurable.aestronglyMeasurable
    rw [H.invariant] at he
    simpa only [Q_shift,zero_add] using he.symm
  have hz (x : T) : chi 0 x = 1 := by simp [chi,dot]
  simp only [mode,lin,hz,one_mul]
  rw [integral_finsetSum _ (fun x _ => (Q_mem H x i).integrable (by norm_num))]
  simp [h,vol]

theorem channel_mean_zero (H : ChargeData μ ε) (x : T) (i : Channel) :
    (∫ s, channelQ x i s ∂μ) = 0 := by
  have hzero : (∫ s, Q 0 i s ∂μ) = 0 := by
    by_contra hn
    have hm := pow_pos (norm_pos_iff.mpr hn) 2
    obtain ⟨n,hn'⟩ := exists_nat_gt (600*ε/‖∫ s, Q 0 i s ∂μ‖^2)
    have hv : (n:ℝ) ≤ vol (n+1) := by
      simp only [vol,D,box_card]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt := (div_lt_iff₀ hm).mp (hn'.trans_le hv)
    have hu := (mean_sq_le (mode_mem H (n+1) 0 i)).trans (mode_est H n 0 i)
    rw [mode_zero_integral H,norm_mul,Complex.norm_real,Real.norm_of_nonneg (vol_pos _).le] at hu
    linarith only [hu,mul_lt_mul_of_pos_right hlt (vol_pos (n+1))]
  have he := integral_map (μ := μ) (cont_shift x).measurable.aemeasurable
    (Q_cont 0 i).measurable.aestronglyMeasurable
  rw [H.invariant,hzero] at he
  simp only [Q_shift,zero_add] at he
  simpa [Q,integral_complex_ofReal] using he.symm

end Orientation.Infinite

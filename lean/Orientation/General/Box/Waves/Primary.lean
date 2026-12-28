import Orientation.General.Box.Moments
import Orientation.Free.Spectrum
import Orientation.Periodic.Position
import Orientation.Infinite.Fourier

/-! The primary face test for a free or periodic array. An admissible
frequency on the torus makes the phase independent of the lift, so the
test has the interior difference estimate even across a periodic seam. -/
noncomputable section
open Real Finset MeasureTheory
namespace Orientation.Ext.Grid

variable {G : Grid} {g : Geometry} {k : V} {n : ℕ}
  {L : Law} {w : Core} {β ε : ℝ}

lemma phase_torus (hk : waveOK g (.periodic n) k) (d : V) :
    Periodic.Torus n (fun x => phase (dot k (point g x + d))) := by
  intro x z
  obtain ⟨m,hm⟩ := Periodic.dual_integer
    (show dualVector g ((n:ℝ) • k) from hk) z
  have hz : point g (n • z) = (n:ℝ) • point g z := by
    rw [Nat.cast_smul_eq_nsmul]
    exact map_nsmul (Periodic.lattice g) n z
  have he : dot k (point g (x+n • z) + d) =
      dot k (point g x + d) + 2*π*m := by
    rw [point_add,hz]
    simp [dot] at hm ⊢
    linarith only [hm]
  dsimp only
  rw [he,Orientation.Infinite.phase_add,Orientation.Infinite.phase_period,mul_one]

lemma test_extend_periodic (hn : 0 < n) (hk : waveOK g (.periodic n) k)
    (ξ : Pol) (p : ℂ → ℝ) :
    extend (.periodic n) ∅ (Free.test g k ξ p) = Free.test g k ξ p := by
  funext f
  obtain ⟨x,j⟩ := f
  have hx : reduce (.periodic n) x ∈ faceSites (.periodic n) ∅ := Periodic.red_mem hn x
  simp only [extend,hx,↓reduceIte,Free.test,Free.pos]
  exact congrArg (Free.polar ξ p) ((phase_torus hk (offset g (Free.slot g j))).red_eq x)

lemma periodic_wave_cost (hn : 0 < n) (hk : waveOK g (.periodic n) k)
    (ξ : Pol) (p : ℂ → ℝ) (hz : p 0 = 0) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) :
    cost g (.periodic n) ∅ (Free.test g k ξ p) ≤
      3 * (n:ℝ)^2 * sq k * ∑ i, ‖ξ i‖^2 := by
  let H := Free.test g k ξ p
  let d := sq k * ∑ i, ‖ξ i‖^2
  have hd : 0 ≤ d := mul_nonneg (sq_nonneg' _) (sum_nonneg fun _ _ => sq_nonneg _)
  have ht := (Free.regular_test g k ξ p hz hp).2
  have he (x : T) : dualCost g H x ≤ 3*d := by
    have ha := ht x a (by simp)
    have hb := ht x b (by simp)
    have h₀ := ht x 0 (by simp)
    rw [sub_zero] at h₀
    rw [Free.dual_formula]
    unfold H d
    split
    · linarith only [ha,hb,h₀]
    · linarith only [ha,hb,hd]
  rw [cost,test_extend_periodic hn hk]
  apply (sum_le_sum (s := box n) fun x _ => he x).trans_eq
  rw [sum_const,nsmul_eq_mul,Free.card_box,Nat.cast_pow]
  unfold d
  ring

lemma wave_size_pos (G : Grid) : 0 < size G.dom := by
  have h := G.pos
  unfold dom
  split <;> exact pow_pos h _

lemma wave_card (G : Grid) : (cells G.dom).card = size G.dom := by
  unfold dom
  split <;> exact Free.card_box _

lemma wave_correction_nn (G : Grid) : 0 ≤ correction G.dom := by
  unfold dom
  split <;> simp only [correction] <;> positivity

lemma primary_cost (hk : waveOK g G.dom k) (ξ : Pol) (p : ℂ → ℝ)
    (hz : p 0 = 0) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) :
    cost g G.dom ∅ (Free.test g k ξ p) ≤
      12 * (size G.dom : ℝ) * (sq k + correction G.dom) * ∑ i, ‖ξ i‖^2 := by
  unfold dom at hk ⊢
  split <;> rename_i h
  · simp only [h,↓reduceIte] at hk
    simp only [size,correction,add_zero,Nat.cast_pow]
    apply (periodic_wave_cost G.pos hk ξ p hz hp).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
        (sq_nonneg' _)) (sum_nonneg fun _ _ => sq_nonneg _)
  · simp only [size,correction,Nat.cast_pow]
    exact Free.wave_cost G.pos g k ξ p hz hp

lemma primary_moment (hn : Normalized g G.dom L w β)
    (hq : ChargeBound g G.dom (sample g G.dom L w β 0) ε) (he : 0 ≤ ε)
    (hk : waveOK g G.dom k) (ξ : Pol) (p : ℂ → ℝ)
    (hz : p 0 = 0) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) :
    let f := faceWork g G.dom ∅ (Free.test g k ξ p)
    Integrable (fun z => source g G.dom L w β z * f (install g G.dom 0 z)^2) (measure g G.dom) ∧
    sample g G.dom L w β 0 (fun s => f s ^ 2) ≤
      12 * ε * size G.dom * (sq k + correction G.dom) * ∑ i, ‖ξ i‖^2 := by
  intro f
  refine ⟨hn.face _ _,(hq ∅ (Free.test g k ξ p)).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (primary_cost hk ξ p hz hp) he).trans_eq (by ring)

lemma primary_re (G : Grid) (g : Geometry) (k : V) (ξ : Pol) (s : Config) :
    (amplitude g G.dom (Free.primary g) k ξ s).re =
      faceWork g G.dom ∅ (Free.test g k ξ Complex.re) s := by
  unfold dom
  split <;> exact Free.amplitude_re g G.n k ξ s

lemma primary_im (G : Grid) (g : Geometry) (k : V) (ξ : Pol) (s : Config) :
    (amplitude g G.dom (Free.primary g) k ξ s).im =
      faceWork g G.dom ∅ (Free.test g k ξ Complex.im) s := by
  unfold dom
  split <;> exact Free.amplitude_im g G.n k ξ s

theorem primary_spectrum (hn : Normalized g G.dom L w β)
    (hq : ChargeBound g G.dom (sample g G.dom L w β 0) ε)
    (he : 0 ≤ ε) (hk : waveOK g G.dom k) :
    MatrixBound (S g G.dom (sample g G.dom L w β 0) (Free.primary g) k)
      (24 * ε * (sq k + correction G.dom)) := by
  let M := 12 * ε * size G.dom * (sq k + correction G.dom)
  have part (ξ : Pol) (p : ℂ → ℝ) (hz : p 0 = 0) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖)
      (ha : ∀ s, p (amplitude g G.dom (Free.primary g) k ξ s) =
        faceWork g G.dom ∅ (Free.test g k ξ p) s) :
      WavePart g G.dom L w β (Free.primary g) k M ξ p := by
    unfold WavePart
    simp only [ha]
    exact primary_moment hn hq he hk ξ p hz hp
  refine spectrum_of_parts G.wave_size_pos ?_
    (fun ξ => part ξ Complex.re rfl (fun z u => Complex.abs_re_le_norm (z-u))
      (primary_re _ _ _ ξ))
    (fun ξ => part ξ Complex.im rfl (fun z u => Complex.abs_im_le_norm (z-u))
      (primary_im _ _ _ ξ))
  exact le_of_eq (by unfold M; ring)

end Orientation.Ext.Grid

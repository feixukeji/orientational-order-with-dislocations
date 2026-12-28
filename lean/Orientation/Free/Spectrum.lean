import Orientation.Free.Waves
import Orientation.General.FaceMoment

/-! The surface correction for the net Burgers vector, including k = 0. -/
noncomputable section
open Real MeasureTheory
namespace Orientation.Ext.Free

def primary (g : Geometry) : Finset Slot := if g = .tri then {0,1} else {4}

lemma amplitude_re (g : Geometry) (n : ℕ) (k : V) (ξ : Pol) (s : Config) :
    (amplitude g (.free n) (primary g) k ξ s).re =
    faceWork g (.free n) ∅ (test g k ξ Complex.re) s := by
  simp only [amplitude,Fin.sum_univ_two,qHat,Finset.mul_sum,← Finset.sum_add_distrib,
    faceWork,faceSites,Complex.re_sum,← mul_assoc]
  apply Finset.sum_congr rfl
  intro x _
  cases g <;>
    norm_num [test,polar,pos,slot,primary,coord,dot,charge,Finset.sum_insert]

lemma amplitude_im (g : Geometry) (n : ℕ) (k : V) (ξ : Pol) (s : Config) :
    (amplitude g (.free n) (primary g) k ξ s).im =
    faceWork g (.free n) ∅ (test g k ξ Complex.im) s := by
  simp only [amplitude,Fin.sum_univ_two,qHat,Finset.mul_sum,← Finset.sum_add_distrib,
    faceWork,faceSites,Complex.im_sum,← mul_assoc]
  apply Finset.sum_congr rfl
  intro x _
  cases g <;>
    norm_num [test,polar,pos,slot,primary,coord,dot,charge,Finset.sum_insert]

variable {g : Geometry} {n : ℕ} {L : Law} {w : Core} {β ε : ℝ}

theorem net_spectrum (hn : 1 ≤ n) (he : 0 ≤ ε)
    (hz : Normalized g (.free n) L w β)
    (hq : ChargeBound g (.free n) (sample g (.free n) L w β 0) ε) (k : V) :
    MatrixBound (S g (.free n) (sample g (.free n) L w β 0) (primary g) k)
      (24 * ε * (sq k + (n:ℝ)⁻¹)) := by
  let M := ε * (12 * (n:ℝ)^2 * (sq k + (n:ℝ)⁻¹))
  have part (ξ : Pol) (p : ℂ → ℝ) (hp : p 0 = 0) (hp' : ∀ z u, |p z - p u| ≤ ‖z-u‖)
      (ha : ∀ s, p (amplitude g (.free n) (primary g) k ξ s) =
        faceWork g (.free n) ∅ (test g k ξ p) s) :
      WavePart g (.free n) L w β (primary g) k M ξ p := by
    unfold WavePart
    simp only [ha]
    refine ⟨hz.face _ _,(hq _ _).trans ?_⟩
    unfold M
    rw [mul_assoc ε]
    exact mul_le_mul_of_nonneg_left (wave_cost hn g k ξ p hp hp') he
  refine spectrum_of_parts (M := M) ?_ ?_
    (fun ξ => part ξ Complex.re rfl (fun z u => Complex.abs_re_le_norm (z-u))
      (amplitude_re _ _ _ ξ))
    (fun ξ => part ξ Complex.im rfl (fun z u => Complex.abs_im_le_norm (z-u))
      (amplitude_im _ _ _ ξ))
  · change 0 < n^2
    exact pow_pos hn _
  · simp only [size,Nat.cast_pow,M]
    exact le_of_eq (by ring)

theorem triangular_spectrum (hn : 1 ≤ n) (he : 0 ≤ ε)
    (hz : Normalized .tri (.free n) L w β)
    (hq : ChargeBound .tri (.free n) (sample .tri (.free n) L w β 0) ε) :
    SpectrumBound .tri (.free n) (sample .tri (.free n) L w β 0) 24 ε := by
  intro I hI k _
  have hi : I = primary .tri := Finset.mem_singleton.mp hI
  rw [hi]
  exact net_spectrum hn he hz hq k

end Orientation.Ext.Free

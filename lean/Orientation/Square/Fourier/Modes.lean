import Orientation.Square.Fourier.Passage
import Orientation.Square.Fourier.Tests

/-! Box modes of the ten channels and the uniform entry bound. -/
noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
open Orientation.Infinite (chi chi_sub norm_chi D vol vol_pos)
namespace Orientation.Ext.Square.Fourier

variable {μ : Measure Config} {ε : ℝ}

def pair (μ : Measure Config) (f g : Config → ℂ) :=
  ∫ s, f s * star (g s) ∂μ

def lin {ι : Type} (I : Finset ι) (a : ι → ℂ) (f : ι → Config → ℂ) (s : Config) :=
  ∑ i ∈ I, a i * f i s

lemma lin_mem {ι : Type} (I : Finset ι) (a : ι → ℂ) {f : ι → Config → ℂ}
    (hf : ∀ i, MemLp (f i) 2 μ) : MemLp (lin I a f) 2 μ :=
  memLp_finsetSum I (fun i _ => (hf i).const_mul (a i))

lemma lin_pair {ι : Type} (I : Finset ι) (a b : ι → ℂ) {f g : ι → Config → ℂ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    pair μ (lin I a f) (lin I b g) =
      ∑ i ∈ I, ∑ j ∈ I, (a i * star (b j)) * pair μ (f i) (g j) := by
  let F := fun i j (s : Config) => (a i * star (b j)) * (f i s * star (g j s))
  have hi (i j) : Integrable (F i j) μ :=
    ((hf i).integrable_mul (hg j).star).const_mul (a i * star (b j))
  have he (s : Config) : lin I a f s * star (lin I b g s) = ∑ i ∈ I, ∑ j ∈ I, F i j s := by
    simp only [lin,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum,F]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold pair
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [F,integral_const_mul]

def Q (x : T) (i : Component) (s : Config) : ℂ := ↑(channel .square x i s)

lemma Q_cont (x : T) (i : Component) : Continuous (Q x i) :=
  Complex.continuous_ofReal.comp (channel_cont x i)

lemma Q_mem (H : ChargeData μ ε) (x : T) (i : Component) : MemLp (Q x i) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (Q_cont x i).measurable.aestronglyMeasurable]
  simpa [Q] using H.moment x i

lemma Q_shift (x r : T) (i : Component) (s : Config) :
    Q x i (Ext.shift r s) = Q (x+r) i s := by simp only [Q,channel_shift]

lemma Q_pair (H : ChargeData μ ε) (x y : T) (i j : Component) :
    pair μ (Q x i) (Q y j) = cov μ (x-y) i j := by
  let _ : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)
  let f := fun s => Q (x-y) i s * star (Q 0 j s)
  have hm : Continuous f := (Q_cont _ _).mul (Q_cont _ _).star
  have h := integral_map (μ := μ) (cont_shift y).measurable.aemeasurable
    hm.measurable.aestronglyMeasurable
  rw [H.invariant] at h
  simp only [f,Q_shift,sub_add_cancel,zero_add] at h
  rw [pair,← h]
  simp only [Q,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    integral_complex_ofReal,cov]

def mode (n : ℕ) (θ : V) (i : Component) := lin (D n) (chi θ) (fun x => Q x i)

lemma mode_mem (H : ChargeData μ ε) (n : ℕ) (θ : V) (i : Component) :
    MemLp (mode n θ i) 2 μ := lin_mem _ _ (fun x => Q_mem H x i)

lemma poly_pair (H : ChargeData μ ε) (n : ℕ) (θ : V) (i j : Component) :
    poly μ n θ i j = pair μ (mode n θ i) (mode n θ j) / (vol n:ℂ) := by
  rw [mode,mode,lin_pair _ _ _ (fun x => Q_mem H x i) (fun y => Q_mem H y j),Finset.sum_comm]
  simp only [poly,Matrix.of_apply,chi_sub,Q_pair H]

def axisTest (θ : V) (i : Component) (p : ℂ → ℝ) (x : T) :=
  axisVec i.2 (p (chi θ x))

lemma axisTest_le (θ : V) (i : Component) (p : ℂ → ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) (x : T) :
    sq (axisTest θ i p x) ≤ 1 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (hp (chi θ x)) 2
  rw [sq_abs,norm_chi,one_pow] at h
  unfold axisTest axisVec
  split <;> simp [sq,dot] <;> nlinarith

lemma mode_est (H : ChargeData μ ε) (n : ℕ) (θ : V) (i : Component) :
    (∫ s, ‖mode (n+1) θ i s‖^2 ∂μ) ≤ 200*ε*vol (n+1) := by
  let h := axisTest θ i Complex.re
  let t := axisTest θ i Complex.im
  have hr (s) : (mode (n+1) θ i s).re = slotTest i.1 (D (n+1)) h s := by
    simp [slotTest,h,axisTest,axis_dot,mode,lin,Q,channel,Complex.re_sum]
  have hi (s) : (mode (n+1) θ i s).im = slotTest i.1 (D (n+1)) t s := by
    simp [slotTest,t,axisTest,axis_dot,mode,lin,Q,channel,Complex.im_sum]
  simp_rw [complex_sq,hr,hi]
  rw [integral_add (slotTest_sq H _ _ _) (slotTest_sq H _ _ _)]
  apply (add_le_add (slot_estimate H _ _ h (axisTest_le θ i _ Complex.abs_re_le_norm))
    (slot_estimate H _ _ t (axisTest_le θ i _ Complex.abs_im_le_norm))).trans_eq
  unfold vol
  ring

lemma poly_bound (H : ChargeData μ ε) (n : ℕ) (θ : V) (i j : Component) :
    ‖poly μ (n+1) θ i j‖ ≤ 400*ε := by
  have hi (i : Component) := (memLp_two_iff_integrable_sq_norm
    (mode_mem H (n+1) θ i).aestronglyMeasurable).mp (mode_mem H (n+1) θ i)
  have hp := vol_pos (n+1)
  rw [poly_pair H,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,pair]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (((mode_mem H _ θ i).integrable_mul (mode_mem H _ θ j).star).norm)
      ((hi i).add (hi j)) ?_).trans ?_)
  · intro s
    simp only [Pi.add_apply,Pi.mul_apply,Pi.star_apply,norm_mul,norm_star]
    nlinarith [sq_nonneg (‖mode (n+1) θ i s‖ - ‖mode (n+1) θ j s‖)]
  · simp only [Pi.add_apply]
    rw [integral_add (hi i) (hi j)]
    linarith [mode_est H n θ i,mode_est H n θ j]

end Orientation.Ext.Square.Fourier

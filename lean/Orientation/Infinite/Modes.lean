import Orientation.Infinite.Window
import Orientation.Infinite.Passage

/-! Second moments of Fourier sums and a uniform bound on all four-channel entries. -/
noncomputable section
open MeasureTheory Filter Topology Real
namespace Orientation.Infinite

structure ChargeData (μ : Measure State) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  invariant : ∀ z, μ.map (shift z) = μ
  bound : ChargeBound (expect μ) ε
  moment : ∀ D h, Integrable (fun s => faceTest D h s ^ 2) μ

variable {μ : Measure State} {ε : ℝ}

def pair (μ : Measure State) (f g : State → ℂ) :=
  ∫ s, f s * star (g s) ∂μ

def lin {ι : Type} (I : Finset ι) (a : ι → ℂ) (f : ι → State → ℂ) (s : State) :=
  ∑ i ∈ I, a i * f i s

lemma lin_mem {ι : Type} (I : Finset ι) (a : ι → ℂ) {f : ι → State → ℂ}
    (hf : ∀ i, MemLp (f i) 2 μ) : MemLp (lin I a f) 2 μ :=
  memLp_finsetSum I (fun i _ => (hf i).const_mul (a i))

lemma lin_pair {ι : Type} (I : Finset ι) (a b : ι → ℂ) {f g : ι → State → ℂ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    pair μ (lin I a f) (lin I b g) =
      ∑ i ∈ I, ∑ j ∈ I, (a i * star (b j)) * pair μ (f i) (g j) := by
  let F := fun i j (s : State) => (a i * star (b j)) * (f i s * star (g j s))
  have hi (i j) : Integrable (F i j) μ :=
    ((hf i).integrable_mul (hg j).star).const_mul (a i * star (b j))
  have he (s : State) : lin I a f s * star (lin I b g s) = ∑ i ∈ I, ∑ j ∈ I, F i j s := by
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

def Q (x : T) (i : Channel) (s : State) : ℂ := ↑(channelQ x i s)
lemma Q_cont (x : T) (i : Channel) : Continuous (Q x i) :=
  (continuous_of_discreteTopology (f := fun m => (coord (lat m) i.2:ℂ))).comp (cont_q (x,i.1))

lemma Q_mem (H : ChargeData μ ε) (x : T) (i : Channel) : MemLp (Q x i) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (Q_cont x i).measurable.aestronglyMeasurable]
  simpa [Q,channelQ,faceTest,axis_dot] using
    H.moment {(x,i.1)} (fun _ => axisVec i.2 1)

lemma Q_shift (x r : T) (i : Channel) (s : State) :
    Q x i (shift r s) = Q (x+r) i s := by simp [Q,channelQ,shift_q,move]

lemma Q_pair (H : ChargeData μ ε) (x y : T) (i j : Channel) :
    pair μ (Q x i) (Q y j) = cov μ (x-y) i j := by
  let f := fun s => Q (x-y) i s * star (Q 0 j s)
  have hm : Continuous f := (Q_cont _ _).mul (Q_cont _ _).star
  have h := integral_map (μ := μ) (cont_shift y).measurable.aemeasurable
    hm.measurable.aestronglyMeasurable
  rw [H.invariant] at h
  simp only [f,Q_shift,sub_add_cancel,zero_add] at h
  rw [pair,← h]
  simp only [Q,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    integral_complex_ofReal,cov]

def mode (n : ℕ) (θ : V) (i : Channel) := lin (D n) (chi θ) (fun x => Q x i)

lemma mode_mem (H : ChargeData μ ε) (n : ℕ) (θ : V) (i : Channel) :
    MemLp (mode n θ i) 2 μ := lin_mem _ _ (fun x => Q_mem H x i)

lemma raw_pair (H : ChargeData μ ε) (n : ℕ) (θ : V) (i j : Channel) :
    raw μ n θ i j = pair μ (mode n θ i) (mode n θ j) / (vol n:ℂ) := by
  rw [mode,mode,lin_pair _ _ _ (fun x => Q_mem H x i) (fun y => Q_mem H y j),Finset.sum_comm]
  simp only [raw,Matrix.of_apply,chi_sub,Q_pair H]

def oneField (θ : V) (i : Channel) (p : ℂ → ℝ) (f : Face) :=
  if f.2 = i.1 then axisVec i.2 (p (chi θ f.1)) else 0

lemma oneField_le (θ : V) (i : Channel) (p : ℂ → ℝ) (hp : ∀ x, |p x| ≤ ‖x‖) (f : Face) :
    sq (oneField θ i p f) ≤ 1 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (hp (chi θ f.1)) 2
  rw [sq_abs,norm_chi,one_pow] at h
  unfold oneField axisVec
  split_ifs <;> simp [sq,dot] <;> nlinarith

lemma oneField_sum (n : ℕ) (θ : V) (i : Channel) (p : ℂ → ℝ) (s : State) :
    faceTest (window n) (oneField θ i p) s =
      ∑ x ∈ D n, p (chi θ x) * channelQ x i s := by
  rw [faceTest,window,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (i.1)]
  · simp [oneField,axis_dot,channelQ]
  · intro b _ h
    simp [oneField,h,dot]
  · simp

lemma charge_complex (H : ChargeData μ ε) (A : Finset Face) (h g : Face → V)
    {X : State → ℂ} (he : ∀ s, (X s).re = faceTest A h s)
    (hi : ∀ s, (X s).im = faceTest A g s)
    {L : ℝ} (hh : dualSq A h ≤ L) (hg : dualSq A g ≤ L) :
    (∫ s, ‖X s‖^2 ∂μ) ≤ ε*L+ε*L := by
  simp_rw [complex_sq,he,hi]
  rw [integral_add (H.moment _ _) (H.moment _ _)]
  exact add_le_add ((H.bound _ _).trans (mul_le_mul_of_nonneg_left hh H.nonneg))
    ((H.bound _ _).trans (mul_le_mul_of_nonneg_left hg H.nonneg))

lemma mode_est (H : ChargeData μ ε) (n : ℕ) (θ : V) (i : Channel) :
    (∫ s, ‖mode (n+1) θ i s‖^2 ∂μ) ≤ 600*ε*vol (n+1) := by
  apply le_trans (charge_complex H (window (n+1))
    (oneField θ i Complex.re) (oneField θ i Complex.im) ?_ ?_
    (crude_window n _ (oneField_le _ _ _ Complex.abs_re_le_norm))
    (crude_window n _ (oneField_le _ _ _ Complex.abs_im_le_norm)))
  · exact le_of_eq (by ring)
  · intro s; simp [oneField_sum,mode,lin,Q,Complex.re_sum]
  · intro s; simp [oneField_sum,mode,lin,Q,Complex.im_sum]

lemma raw_bound (H : ChargeData μ ε) (n : ℕ) (θ : V) (i j : Channel) :
    ‖raw μ (n+1) θ i j‖ ≤ 1200*ε := by
  have hi (i : Channel) := (memLp_two_iff_integrable_sq_norm
    (mode_mem H (n+1) θ i).aestronglyMeasurable).mp (mode_mem H (n+1) θ i)
  have hp := vol_pos (n+1)
  rw [raw_pair H,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,pair]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (((mode_mem H _ θ i).integrable_mul (mode_mem H _ θ j).star).norm)
      ((hi i).add (hi j)) ?_).trans ?_)
  · intro s
    simp only [Pi.add_apply,Pi.mul_apply,Pi.star_apply,norm_mul,norm_star]
    nlinarith [sq_nonneg (‖mode (n+1) θ i s‖ - ‖mode (n+1) θ j s‖)]
  · simp only [Pi.add_apply]
    rw [integral_add (hi i) (hi j)]
    linarith [mode_est H n θ i,mode_est H n θ j]

end Orientation.Infinite

import Orientation.Infinite.Modes

/-! Contraction at the actual face centers and the infinite-volume spectral bound. -/
noncomputable section
open MeasureTheory Filter Topology Real
namespace Orientation.Infinite

variable {μ : Measure State} {ε : ℝ}

def offset (k : V) (l : Bool) := wave k (0,l)

lemma phase_offset (k : V) (l m : Bool) :
    phase (dot k (center (0,l)-center (0,m))) = offset k l * star (offset k m) := by
  unfold offset wave
  rw [← phase_neg,← phase_add]
  congr 1
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

lemma chi_offset (k : V) (l : Bool) (x : T) :
    offset k l * chi (freq k) x = wave k (x,l) := by
  unfold offset wave chi
  rw [← phase_add]
  congr 1
  simp [freq,dot,center,a,b,lat,cart]
  ring

def netQ (n : ℕ) (k : V) (i : Axis) :=
  lin Finset.univ (offset k) (fun l => mode n (freq k) (l,i))

lemma netQ_mem (H : ChargeData μ ε) (n : ℕ) (k : V) (i : Axis) :
    MemLp (netQ n k i) 2 μ :=
  lin_mem _ _ (fun _ => mode_mem H _ _ _)

lemma net_pair (H : ChargeData μ ε) (n : ℕ) (k : V) (i j : Axis) :
    netSpectrum (raw μ n) k i j = pair μ (netQ n k i) (netQ n k j) / (vol n:ℂ) := by
  rw [netQ,netQ,lin_pair _ _ _ (fun l => mode_mem H n (freq k) (l,i))
    (fun m => mode_mem H n (freq k) (m,j))]
  simp only [netSpectrum,Matrix.of_apply,phase_offset,raw_pair H,← mul_div_assoc,← Finset.sum_div]

def polarQ (n : ℕ) (k : V) (ξ : Pol) :=
  lin Finset.univ (fun i => star (ξ i)) (netQ n k)

lemma net_form (H : ChargeData μ ε) (n : ℕ) (k : V) (ξ : Pol) :
    form (raw μ n) k ξ = ((∫ s, ‖polarQ n k ξ s‖^2 ∂μ) / vol n : ℝ) := by
  have hp : pair μ (polarQ n k ξ) (polarQ n k ξ) =
      ↑(∫ s, ‖polarQ n k ξ s‖^2 ∂μ) := by
    unfold pair
    rw [← integral_complex_ofReal]
    simp_rw [Complex.sq_norm,← Complex.mul_conj,← Complex.star_def]
  rw [Complex.ofReal_div,← hp,polarQ,lin_pair _ _ _ (netQ_mem H n k) (netQ_mem H n k)]
  unfold form
  simp only [net_pair H,star_star,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma netQ_wave (n : ℕ) (k : V) (i : Axis) (s : State) :
    netQ n k i s = ∑ f ∈ window n, wave k f * (coord (lat (q s f)) i:ℂ) := by
  simp only [netQ,lin,mode,Q,channelQ,window,Finset.sum_product,Finset.mul_sum,← mul_assoc,
    chi_offset]
  rw [Finset.sum_comm]

lemma polarQ_re (n : ℕ) (k : V) (ξ : Pol) (s : State) :
    (polarQ n k ξ s).re = faceTest (window n) (polField k ξ Complex.re) s := by
  simp only [polarQ,lin,Fin.sum_univ_two,netQ_wave,Finset.mul_sum,← Finset.sum_add_distrib,
    faceTest,Complex.re_sum,← mul_assoc]
  apply Finset.sum_congr rfl
  intro f _
  simp [polField,coord,dot]

lemma polarQ_im (n : ℕ) (k : V) (ξ : Pol) (s : State) :
    (polarQ n k ξ s).im = faceTest (window n) (polField k ξ Complex.im) s := by
  simp only [polarQ,lin,Fin.sum_univ_two,netQ_wave,Finset.mul_sum,← Finset.sum_add_distrib,
    faceTest,Complex.im_sum,← mul_assoc]
  apply Finset.sum_congr rfl
  intro f _
  simp [polField,coord,dot]

theorem net_bound (H : ChargeData μ ε) (n : ℕ) (k : V) :
    MatrixBound (netSpectrum (raw μ (n+1)) k) (symbol ε k n) := by
  intro ξ
  change (form _ _ _).im = 0 ∧ 0 ≤ (form _ _ _).re ∧ (form _ _ _).re ≤ _
  rw [net_form H,Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨rfl,div_nonneg (integral_nonneg fun s => sq_nonneg _) (vol_pos _).le,?_⟩
  apply le_trans (div_le_div_of_nonneg_right
    (charge_complex H _ _ _ (polarQ_re _ _ _ ) (polarQ_im _ _ _)
      (pol_window n k ξ Complex.re (fun x y => Complex.abs_re_le_norm (x-y)) rfl)
      (pol_window n k ξ Complex.im (fun x y => Complex.abs_im_le_norm (x-y)) rfl))
    (vol_pos _).le)
  exact le_of_eq (by unfold symbol polSq; ring)

theorem spectrum (H : ChargeData μ ε) : InfiniteSpectrum μ 6 ε :=
  spectrum_of_raw μ ⟨1200*ε,raw_bound H⟩ fun k =>
    ⟨symbol ε k,symbol_limit ε k,fun n => net_bound H n k⟩

end Orientation.Infinite

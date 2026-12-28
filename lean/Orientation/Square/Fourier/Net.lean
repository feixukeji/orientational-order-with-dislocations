import Orientation.Square.Fourier.Modes
import Orientation.Square.Fourier.Combinations

/-! Contraction at the physical centers for any selected set of slots. -/
noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
open Orientation.Infinite (chi vol vol_pos phase_neg phase_add D polSq)
namespace Orientation.Ext.Square.Fourier

variable {μ : Measure Config} {ε : ℝ}

def factor (k : V) (l : Slot) := Orientation.phase (dot k (offset .square l))

lemma phase_factor (k : V) (l m : Slot) :
    Orientation.phase (dot k (offset .square l - offset .square m)) = factor k l * star (factor k m) := by
  unfold factor
  rw [← phase_neg,← phase_add]
  congr 1
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

lemma chi_factor (k : V) (l : Slot) (x : T) :
    factor k l * chi k x = Orientation.phase (dot k (point .square x + offset .square l)) := by
  unfold factor chi
  rw [← phase_add]
  congr 1
  simp [dot,point,phys]
  ring

variable (I : Finset Slot)

def netQ (I : Finset Slot) (n : ℕ) (k : V) (i : Axis) :=
  lin I (factor k) (fun l => mode n k (l,i))

lemma netQ_mem (H : ChargeData μ ε) (n : ℕ) (k : V) (i : Axis) :
    MemLp (netQ I n k i) 2 μ :=
  lin_mem _ _ (fun _ => mode_mem H _ _ _)

lemma net_pair (H : ChargeData μ ε) (n : ℕ) (k : V) (i j : Axis) :
    net .square I (poly μ n) k i j = pair μ (netQ I n k i) (netQ I n k j) / (vol n:ℂ) := by
  rw [netQ,netQ,lin_pair _ _ _ (fun l => mode_mem H n k (l,i))
    (fun m => mode_mem H n k (m,j))]
  simp only [net,frequency_eq,Matrix.of_apply,phase_factor,poly_pair H,← mul_div_assoc,← Finset.sum_div]

def polarQ (I : Finset Slot) (n : ℕ) (k : V) (ξ : Pol) :=
  lin Finset.univ (fun i => star (ξ i)) (netQ I n k)

lemma net_form (H : ChargeData μ ε) (n : ℕ) (k : V) (ξ : Pol) :
    form I (poly μ n) k ξ = ((∫ s, ‖polarQ I n k ξ s‖^2 ∂μ) / vol n : ℝ) := by
  have hp : pair μ (polarQ I n k ξ) (polarQ I n k ξ) =
      ↑(∫ s, ‖polarQ I n k ξ s‖^2 ∂μ) := by
    unfold pair
    rw [← integral_complex_ofReal]
    simp_rw [Complex.sq_norm,← Complex.mul_conj,← Complex.star_def]
  rw [Complex.ofReal_div,← hp,polarQ,lin_pair _ _ _ (netQ_mem I H n k) (netQ_mem I H n k)]
  unfold form
  simp only [net_pair I H,star_star,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma netQ_wave (n : ℕ) (k : V) (l : Axis) (s : Config) :
    netQ I n k l s = ∑ i ∈ I, ∑ x ∈ D n,
      Orientation.phase (dot k (point .square x + offset .square i)) *
        (coord (charge .square s x i) l : ℂ) := by
  simp only [netQ,lin,mode,Q,channel,Finset.mul_sum,← mul_assoc,chi_factor]

lemma polarQ_re (n : ℕ) (k : V) (ξ : Pol) (s : Config) :
    (polarQ I (n+1) k ξ s).re = wavePart I n k ξ Complex.re s := by
  simp only [polarQ,lin,Fin.sum_univ_two,netQ_wave,Finset.mul_sum,← Finset.sum_add_distrib,
    wavePart,slotTest,Complex.re_sum,← mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  simp [slotWave,Free.polar,coord,dot]

lemma polarQ_im (n : ℕ) (k : V) (ξ : Pol) (s : Config) :
    (polarQ I (n+1) k ξ s).im = wavePart I n k ξ Complex.im s := by
  simp only [polarQ,lin,Fin.sum_univ_two,netQ_wave,Finset.mul_sum,← Finset.sum_add_distrib,
    wavePart,slotTest,Complex.im_sum,← mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  simp [slotWave,Free.polar,coord,dot]

def symbol (ε : ℝ) (k : V) (n : ℕ) :=
  432 * ε * sq k + 128 * ε * (margin n / vol (n+1))

lemma symbol_limit (ε : ℝ) (k : V) :
    Tendsto (symbol ε k) atTop (𝓝 (432 * ε * sq k)) := by
  unfold symbol
  simpa only [mul_zero,add_zero] using
    (margin_limit.const_mul (128*ε)).const_add (432*ε*sq k)

theorem net_bound (H : ChargeData μ ε) (hI : I ∈ spectra .square) (n : ℕ) (k : V) :
    MatrixBound (net .square I (poly μ (n+1)) k) (symbol ε k n) := by
  intro ξ
  change (form I _ _ _).im = 0 ∧ 0 ≤ (form I _ _ _).re ∧ (form I _ _ _).re ≤ _
  rw [net_form I H,Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨rfl,div_nonneg (integral_nonneg fun _ => sq_nonneg _) (vol_pos _).le,?_⟩
  simp_rw [complex_sq (polarQ I (n+1) k ξ _),polarQ_re,polarQ_im]
  rw [integral_add (wavePart_sq H _ _ _ _ _) (wavePart_sq H _ _ _ _ _)]
  have hr := wavePart_bound H hI n k ξ (p := Complex.re)
    (fun z w => Complex.abs_re_le_norm (z-w)) rfl
  have hi := wavePart_bound H hI n k ξ (p := Complex.im)
    (fun z w => Complex.abs_im_le_norm (z-w)) rfl
  apply (div_le_div_of_nonneg_right (add_le_add hr hi) (vol_pos _).le).trans_eq
  have hv := vol_pos (n+1)
  unfold symbol polSq
  field_simp
  ring

theorem ChargeData.spectrum (H : ChargeData μ ε) :
    Ext.InfiniteSpectrum .square μ 432 ε :=
  spectrum_of_poly μ ⟨400*ε,poly_bound H⟩ fun k I hI =>
    ⟨symbol ε k,symbol_limit ε k,fun n => net_bound I H hI n k⟩

/-- A common spectral density for the square boundary, the two complete
triangulations, and the union of all four triangles. -/
theorem spectrum (hinv : ∀ z, μ.map (Ext.shift z) = μ)
    (hm : ∀ x i, Integrable (fun s => channel .square x i s ^ 2) μ)
    (hb : Ext.ChargeBound .square (.fixed ∅) (fun f => ∫ s, f s ∂μ) ε)
    (hs : ∀ i : Slot, ∀ A : Region, ∀ h : T → V,
      (∫ s, (∑ x ∈ A, dot (h x) (charge .square s x i))^2 ∂μ) ≤
        100 * ε * ∑ x ∈ A, sq (h x)) :
    Ext.InfiniteSpectrum .square μ 432 ε :=
  ChargeData.spectrum ⟨hinv,hm,hb,hs⟩

/-- Keep the same matrix when increasing the constant to the one used
for the other estimates of the infinite-volume state. -/
theorem spectrum_mono {K C η : ℝ} (hs : Ext.InfiniteSpectrum .square μ K ε)
    (hle : K * ε ≤ C * η) : Ext.InfiniteSpectrum .square μ C η := by
  obtain ⟨A,hi,hp,hc,hm⟩ := hs
  refine ⟨A,hi,hp,hc,?_⟩
  filter_upwards [hm] with k hk
  intro J hJ ξ
  obtain ⟨h₁,h₂,h₃⟩ := hk J hJ ξ
  exact ⟨h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (sq_nonneg' k)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

end Orientation.Ext.Square.Fourier

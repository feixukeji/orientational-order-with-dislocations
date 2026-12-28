import Orientation.Infinite.Fourier
import Orientation.StatementExtensions

/-! The ten-channel box covariance and its Fourier coefficients. -/
noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
open Orientation.Infinite (D vol vol_pos meanBox chi chi_cont chi_period chi_orth overlap overlap_lim)
namespace Orientation.Ext.Square.Fourier

abbrev cov (μ : Measure Config) (x : T) (i j : Component) : ℂ :=
  ↑(∫ s, channel .square x i s * channel .square 0 j s ∂μ)

def poly (μ : Measure Config) (n : ℕ) : Spectrum :=
  fun θ => Matrix.of fun i j =>
    (∑ y ∈ D n, ∑ z ∈ D n, chi θ (z-y)*cov μ (z-y) i j) / (vol n:ℂ)

lemma poly_cont (μ : Measure Config) (n : ℕ) (i j : Component) :
    Continuous fun θ => poly μ n θ i j := by
  simp only [poly,Matrix.of_apply]
  have := chi_cont
  fun_prop

lemma poly_period (μ : Measure Config) (n : ℕ) (θ : V) (a b : ℤ) :
    poly μ n (θ+(2*π*a,2*π*b)) = poly μ n θ := by
  ext i j : 1
  simp only [poly,Matrix.of_apply,chi_period]

lemma poly_coeff (μ : Measure Config) (n : ℕ) (x : T) (i j : Component) :
    Orientation.Infinite.coeff x (fun θ => poly μ n θ i j) = (overlap x n:ℂ)*cov μ x i j := by
  let F := fun y z θ => star (chi θ x)*(chi θ (z-y)*cov μ (z-y) i j)
  have hi (y z : T) : Integrable (F y z) (volume.restrict bz) := by
    have hm : Continuous (F y z) := (chi_cont x).star.mul ((chi_cont _).mul continuous_const)
    exact .of_bound hm.measurable.aestronglyMeasurable ‖cov μ (z-y) i j‖
      (.of_forall fun θ => by simp [F])
  have he (y : T) : (∫ θ in bz, ∑ z ∈ D n, F y z θ) =
      ((if y+x ∈ D n then (1:ℝ) else 0):ℂ) * ((2*(π:ℂ))^2*cov μ x i j) := by
    rw [integral_finsetSum _ (fun z _ => hi y z)]
    simp only [F,chi_orth,sub_eq_iff_eq_add,add_comm x y]
    rw [Finset.sum_ite_eq']
    split <;> simp
  simp only [Orientation.Infinite.coeff,poly,Matrix.of_apply,← mul_div_assoc,Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ => hi y z))]
  change (∑ y ∈ D n, ∫ θ in bz, ∑ z ∈ D n, F y z θ) / (vol n:ℂ) / _ = _
  simp_rw [he]
  rw [← Finset.sum_mul,overlap,meanBox,Complex.ofReal_div,Complex.ofReal_sum]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hv : (vol n:ℂ) ≠ 0 := by exact_mod_cast (vol_pos n).ne'
  field_simp
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp

lemma poly_coeff_lim (μ : Measure Config) (x : T) (i j : Component) :
    Tendsto (fun n => Orientation.Infinite.coeff x (fun θ => poly μ n θ i j)) atTop (𝓝 (cov μ x i j)) := by
  simp_rw [poly_coeff]
  simpa using ((Complex.continuous_ofReal.tendsto _).comp (overlap_lim x)).mul_const (cov μ x i j)

end Orientation.Ext.Square.Fourier

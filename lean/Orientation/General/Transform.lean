import Orientation.General.Normalization
import Orientation.Infinite.Fourier

/-! Fourier transform on finitely supported arrays, using the lattice
coordinates of the bond tails. The support set may contain extra zeros. -/
noncomputable section
open Real MeasureTheory Finset
namespace Orientation.Ext.Range
open Orientation.Infinite

abbrev μ := (volume : Measure V).restrict bz
def area : ℝ := (2*π)^2
lemma area_pos : 0 < area := by unfold area; positivity

def Supported (A : Region) (X : Field) : Prop := ∀ x, x ∉ A → ∀ i, X (x,i) = 0
def ft (A : Region) (X : Field) (θ : V) (i : Dir) (l : Axis) : ℂ :=
  ∑ x ∈ A, star (wave θ x) * (coord (X (x,i)) l : ℂ)

lemma wave_add (θ : V) (x z : T) : wave θ (x+z) = wave θ x * wave θ z := by
  unfold wave
  rw [← phase_add]
  congr 1
  simp [dot]
  ring

lemma wave_sub (θ : V) (x z : T) : wave θ (x-z) = wave θ x * star (wave θ z) :=
  chi_sub _ _ _

lemma wave_cont (x : T) : Continuous fun θ => wave θ x := chi_cont _
lemma ft_cont (A : Region) (X : Field) (i : Dir) (l : Axis) :
    Continuous fun θ => ft A X θ i l :=
  continuous_finsetSum _ fun _ _ => (wave_cont _).star.mul continuous_const

lemma bz_int {f : V → ℂ} (hf : Continuous f) : Integrable f μ :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

variable {X : Field} {A : Region}

lemma inversion (hx : Supported A X) (x : T) (i : Dir) (l : Axis) :
    (∫ θ, wave θ x * ft A X θ i l ∂μ) = (area:ℂ) * (coord (X (x,i)) l : ℂ) := by
  have he (θ : V) : wave θ x * ft A X θ i l =
      ∑ y ∈ A, chi θ (x-y) * (coord (X (y,i)) l : ℂ) := by
    simp only [ft,mul_sum,chi_sub,mul_assoc]
    rfl
  simp_rw [he]
  rw [integral_finsetSum]
  case hf =>
    exact fun y _ => bz_int ((chi_cont (x-y)).mul continuous_const)
  simp only [integral_mul_const,μ,chi_int,sub_eq_zero,ite_mul,zero_mul,sum_ite_eq]
  by_cases h : x ∈ A
  · simp [h,area]
  · simp [h,hx _ h,coord]

lemma product_int (hx : Supported A X) (i j : Dir) (l m : Axis) (z : T) (r : ℝ) :
    (∫ θ, star (ft A X θ i l) * (r:ℂ) * wave θ z * ft A X θ j m ∂μ) =
    ↑(area * ∑ x ∈ A, coord (X (x,i)) l * r * coord (X (x+z,j)) m) := by
  have he (θ : V) : star (ft A X θ i l) * (r:ℂ) * wave θ z * ft A X θ j m =
      ∑ x ∈ A, ((coord (X (x,i)) l : ℂ) * r) * (wave θ (x+z) * ft A X θ j m) := by
    unfold ft
    rw [star_sum,sum_mul,sum_mul,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [star_mul,star_star,Complex.star_def,Complex.conj_ofReal,wave_add]
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  case hf =>
    exact fun x _ => bz_int (continuous_const.mul ((wave_cont (x+z)).mul (ft_cont A X j m)))
  simp only [integral_const_mul,inversion hx,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma transform_shift (hx : Supported A X) (θ : V) (i : Dir) (l : Axis) (z : T) :
    wave θ z * ft A X θ i l =
    ∑ᶠ x : T, star (wave θ x) * (coord (X (x+z,i)) l : ℂ) := by
  let e : T ≃ T := Equiv.addRight z
  have h (x : T) : star (wave θ x) = wave θ z * star (wave θ (x+z)) := by
    rw [add_comm x z,← wave_sub,show z-(z+x) = -x by abel]
    change star (chi θ x) = chi θ (-x)
    simpa [chi,dot] using (chi_sub θ 0 x).symm
  let f := fun y : T => wave θ z * (star (wave θ y) * (coord (X (y,i)) l : ℂ))
  calc
    _ = ∑ᶠ y, f y := by
      rw [ft,mul_sum,finsum_eq_sum_of_support_subset _ (s := A)]
      exact fun y hy => by_contra fun hn => hy (by simp [f,hx _ hn,coord])
    _ = ∑ᶠ x, f (e x) := (finsum_comp_equiv e (f := f)).symm
    _ = _ := by
      congr 1
      funext x
      change wave θ z * (star (wave θ (x+z)) * _) = _
      rw [h x,mul_assoc]
      rfl

lemma finite_shift (hx : Supported A X) (θ : V) (i : Dir) (l : Axis) (z : T) :
    Function.HasFiniteSupport (fun x : T =>
      star (wave θ x) * (coord (X (x+z,i)) l : ℂ)) := by
  refine (A.image fun y => y-z).finite_toSet.subset fun x hx' => ?_
  have hh : x+z ∈ A := by_contra fun hn => hx' (by simp [hx _ hn,coord])
  exact mem_image.mpr ⟨_,hh,add_sub_cancel_right _ _⟩

end Orientation.Ext.Range

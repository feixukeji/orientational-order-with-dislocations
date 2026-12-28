import Orientation.General.Quadratic

/-! Parseval for the extension and circulation symbols in tail coordinates. -/
noncomputable section
open Real MeasureTheory Finset
namespace Orientation.Ext.Range

def scalar (f : T → ℝ) (θ : V) := ∑ᶠ x : T, star (wave θ x) * (f x : ℂ)

lemma scalar_norm {A : Region} (f : T → ℝ) (hf : ∀ x, x ∉ A → f x = 0) :
    Integrable (fun θ => ‖scalar f θ‖^2) μ ∧
    (∫ θ, ‖scalar f θ‖^2 ∂μ) = area * ∑ x ∈ A, f x ^ 2 := by
  let X : Field := fun e => (f e.1,0)
  have hx : Supported A X := fun x h _ => Prod.ext (hf x h) rfl
  have he (θ : V) : scalar f θ = ft A X θ 0 0 := by
    rw [scalar,finsum_eq_sum_of_support_subset _ (s := A)]
    · rfl
    exact fun x h => by_contra fun hn => h (by simp [hf x hn])
  have h := product_int hx 0 0 0 0 0 1
  have hh (θ : V) : star (ft A X θ 0 0) * (1:ℂ) * wave θ 0 * ft A X θ 0 0 =
      (↑(‖scalar f θ‖ ^ 2) : ℂ) := by
    rw [he,Complex.sq_norm,← Complex.mul_conj,Complex.star_def,
      show wave θ 0 = 1 by simp [wave,phase,dot]]
    ring
  push_cast at h
  simp_rw [hh,integral_complex_ofReal] at h
  refine ⟨?_,?_⟩
  · simp_rw [he]
    exact (bz_int ((ft_cont A X 0 0).pow 2)).norm.congr (by filter_upwards; simp [norm_pow])
  · exact_mod_cast (show ((∫ θ, ‖scalar f θ‖^2 ∂μ : ℝ) : ℂ) =
      ↑(area * ∑ x ∈ A, f x^2) by simpa [X,coord,pow_two] using h)

variable {A : Region} {X : Field}

lemma scalar_dir (hx : Supported A X) (θ : V) (i : Dir) (v : V) :
    scalar (fun x => dot v (X (x,i))) θ = ∑ l, (coord v l : ℂ) * ft A X θ i l := by
  rw [scalar,finsum_eq_sum_of_support_subset _ (s := A)]
  · simp only [Fin.sum_univ_two,ft,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by norm_num [coord,dot]; ring
  exact fun x h => by_contra fun hn => h (by simp [hx x hn,dot])

lemma scalar_circuit (hx : Supported A X) (θ : V) (i : Dir) (l : Axis) :
    scalar (fun x => coord (circuit X x i) l) θ =
      circuit (fun e j => wave θ e.1 * ft A X θ e.2 j) 0 i l := by
  let F (z : T) (j : Dir) (x : T) := star (wave θ x) * (coord (X (x+z,j)) l : ℂ)
  have hf (z j) : Function.HasFiniteSupport (F z j) := finite_shift hx θ j l z
  have hplus (z j u k) : Function.HasFiniteSupport (fun x => F z j x + F u k x) :=
    (hf _ _).add (hf _ _)
  have hminus (z j u k) : Function.HasFiniteSupport (fun x => F z j x - F u k x) :=
    (hf _ _).sub (hf _ _)
  have hh (z j) : wave θ z * ft A X θ j l = ∑ᶠ x, F z j x := transform_shift hx _ _ _ _
  have hp (u v : V) : coord (u+v) l = coord u l + coord v l := by
    unfold coord; split <;> simp
  have hm (u v : V) : coord (u-v) l = coord u l - coord v l := by
    unfold coord; split <;> simp
  fin_cases i <;> norm_num [circuit,scalar,Pi.add_apply,Pi.sub_apply,hp,hm,hh] <;>
    simp only [← finsum_sub_distrib (hplus _ _ _ _) (hf _ _),
      ← finsum_sub_distrib (hminus _ _ _ _) (hf _ _),
      ← finsum_add_distrib (hf _ _) (hf _ _),← finsum_sub_distrib (hf _ _) (hf _ _)] <;>
    congr 1 <;> funext x <;> simp [F,mul_add,mul_sub]

end Orientation.Ext.Range

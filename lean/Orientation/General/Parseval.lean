import Orientation.General.Transform

/-! Equality of the finite-range form on zero-extended fields with the
integral of its symbol. -/
noncomputable section
open Real MeasureTheory Finset
namespace Orientation.Ext.Range

def energySum (g : Geometry) (K : Kernel) (A : Region) (X : Field) :=
  ∑ x ∈ A, ∑ i ∈ dirs g, dot (X (x,i)) (convolve g K X (x,i))

def term (K : Kernel) (A : Region) (X : Field) (z : T) (i j : Dir) (l m : Axis) (θ : V) :=
  star (ft A X θ i l) * K.block z i j l m * wave θ z * ft A X θ j m

lemma term_int (K : Kernel) (A : Region) (X : Field) (z : T) (i j : Dir) (l m : Axis) :
    Integrable (term K A X z i j l m) μ :=
  bz_int ((((ft_cont A X i l).star.mul continuous_const).mul (wave_cont z)).mul (ft_cont A X j m))

lemma dot_action (u v : V) (F : Strain) :
    (∑ l, ∑ m, coord u l * F l m * coord v m) = dot u (action F v) := by
  norm_num [Fin.sum_univ_two,coord,dot,action]
  ring

lemma energy_expand (g : Geometry) (K : Kernel) (A : Region) (X : Field) :
    (∑ z ∈ K.support, ∑ i ∈ dirs g, ∑ j ∈ dirs g, ∑ l, ∑ m,
      ∑ x ∈ A, coord (X (x,i)) l * K.block z i j l m * coord (X (x+z,j)) m) =
      energySum g K A X := by
  have aux {ι : Type} (S : Finset ι) (u : V) (v : ι → V) :
      dot u (∑ i ∈ S, v i) = ∑ i ∈ S, dot u (v i) := by
    simp [dot,Prod.fst_sum,Prod.snd_sum,mul_sum,sum_add_distrib]
  unfold energySum convolve
  simp only [aux]
  conv_lhs =>
    enter [2,z,2,i,2,j,2,l]
    rw [sum_comm]
  conv_lhs =>
    enter [2,z,2,i,2,j]
    rw [sum_comm]
  simp_rw [dot_action]
  conv_lhs =>
    enter [2,z,2,i]
    rw [sum_comm]
  conv_lhs =>
    enter [2,z]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {A : Region} {X : Field} {g : Geometry} {K : Kernel}

def sumTerm (g : Geometry) (K : Kernel) (A : Region) (X : Field) (θ : V) : ℂ :=
  ∑ z ∈ K.support, ∑ i ∈ dirs g, ∑ j ∈ dirs g, ∑ l, ∑ m, term K A X z i j l m θ

lemma sumTerm_int (g : Geometry) (K : Kernel) (A : Region) (X : Field) :
    Integrable (sumTerm g K A X) μ :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => term_int _ _ _ _ _ _ _ _

lemma symbol_int (g : Geometry) (K : Kernel) (A : Region) (X : Field) :
    Integrable (fun θ => symbolForm g K θ (ft A X θ)) μ :=
  (sumTerm_int g K A X).re

theorem parseval (hx : Supported A X) (g : Geometry) (K : Kernel) :
    (∫ θ, symbolForm g K θ (ft A X θ) ∂μ) = area * energySum g K A X := by
  have he : (∫ θ, sumTerm g K A X θ ∂μ) = ↑(area * energySum g K A X) := by
    rw [← energy_expand]
    unfold sumTerm
    simp only [mul_sum,Complex.ofReal_sum]
    rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ => term_int _ _ _ _ _ _ _ _)]
    refine sum_congr rfl fun z _ => ?_
    rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => term_int _ _ _ _ _ _ _ _)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => term_int _ _ _ _ _ _ _ _)]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => term_int _ _ _ _ _ _ _ _)]
    refine sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ (fun _ _ => term_int _ _ _ _ _ _ _ _)]
    refine sum_congr rfl fun m _ => ?_
    simpa only [term,mul_sum,Complex.ofReal_sum] using
      product_int hx i j l m z (K.block z i j l m)
  have hr := integral_re (sumTerm_int g K A X)
  rw [he] at hr
  exact hr

lemma energy_nonneg (hx : Supported A X) (hk : stable g K) : 0 ≤ energySum g K A X := by
  apply nonneg_of_mul_nonneg_right _ area_pos
  rw [← parseval hx]
  exact integral_nonneg fun _ => hk.2.1 _ _

lemma symbol_zero (hx : Supported A X) (hk : stable g K) (he : energySum g K A X = 0) :
    ∀ᵐ θ ∂μ, symbolForm g K θ (ft A X θ) = 0 := by
  apply (integral_eq_zero_iff_of_nonneg (fun θ => hk.2.1 θ (ft A X θ))
    (symbol_int g K A X)).mp
  rw [parseval hx,he,mul_zero]

end Orientation.Ext.Range

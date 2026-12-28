import Orientation.General.Box.Mechanical.Edges
import Orientation.General.Box.Mechanical.Position
import Orientation.Periodic.Normalization

/-! Mechanical consequences of the modular comparison in a free or
periodic box. The unweighted extension estimate lets the same constant
work in both geometries, for every choice of positive spring coefficients. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Mechanical

def constant (C : ℝ) := max (72 * (2 * edgeCost C)) (positionCost C)

variable {g : Geometry} {D : Domain} {ν : Dir → ℝ} {w : Core} {w₀ β C ε : ℝ}

lemma constant_pos (hc : 0 < C) : 0 < constant C := lt_max_of_lt_right (positionCost_pos hc)

def Bounds (g : Geometry) (D : Domain) (E : Average) (A β : ℝ) : Prop :=
  EdgeBound g D E A β ∧ OrientationBound g D E A β ∧
    ∀ v, dualVector g v → ∀ x y, sites D x → sites D y → shortest g D x y →
      1 ≤ distance g x y →
      (2 + distance g x y)^(-A * sq v / β) ≤ E (position g D v x y)

lemma Bounds.mono {A B : ℝ} {E : Average} (h : Bounds g D E A β)
    (hb : 0 < β) (hab : A ≤ B) : Bounds g D E B β := by
  have h' := div_le_div_of_nonneg_right hab hb.le
  refine ⟨?_,?_,?_⟩
  · intro I hi G
    exact (h.1 I hi G).trans (mul_le_mul_of_nonneg_right h' (sum_nonneg fun _ _ => sq_nonneg' _))
  · intro x y hx hy
    obtain ⟨h₀,h₁,h₂⟩ := h.2.1 x y hx hy
    exact ⟨h₀.trans h',(sub_le_sub_left h' 1).trans h₁,(sub_le_sub_left h' 1).trans h₂⟩
  · intro v hv x y hx hy hs hr
    apply le_trans _ (h.2.2 v hv x y hx hy hs hr)
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hab)
      (sq_nonneg' _)) hb.le

theorem bounds_of_normalized {L : Law} (hD : Box D)
    (hn : Normalized g D L w β) (hb : 0 < β) (hc : 0 < C) (hε : ε ≤ 1/β)
    (hmod : ModularBound g D (sample g D L w β 0) β C ε) :
    Bounds g D (sample g D L w β 0) (constant C) β := by
  have hor : 72 * (2 * edgeCost C) ≤ constant C := le_max_left _ _
  have hed : edgeCost C ≤ constant C := by linarith only [hor,edgeCost_pos hc]
  have hpo : positionCost C ≤ constant C := le_max_right _ _
  refine ⟨?_,?_,?_⟩
  · intro I hi G
    exact (edge_bound hD hn hb hc hε hmod I hi G).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hed hb.le)
        (sum_nonneg fun _ _ => sq_nonneg' _))
  · intro x y hx hy
    obtain ⟨h₀,h₁,h₂⟩ := orientation_bound hD hn hb hc hε hmod x y hx hy
    have hh := div_le_div_of_nonneg_right hor hb.le
    exact ⟨h₀.trans hh,(sub_le_sub_left hh 1).trans h₁,(sub_le_sub_left hh 1).trans h₂⟩
  · intro v hv x y hx hy hs hr
    apply le_trans _ (position_lower hD hb hc hε hmod hv hx hy hs)
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hpo)
      (sq_nonneg' _)) hb.le

theorem bounds (hν : springOK g ν) (hc : 0 < C) (hw : coreOK g w₀ w)
    (hb : 0 < β) (hε : ε ≤ 1/β) (hD : Box D)
    (hmod : ModularBound g D (sample g D (springs g ν) w β 0) β C ε) :
    Bounds g D (sample g D (springs g ν) w β 0) (constant C) β := by
  apply bounds_of_normalized hD _ hb hc hε hmod
  cases hD with
  | free hn => exact Free.normalized_pos hn hν hw hb
  | periodic hn => exact Periodic.normalized_pos hn hν hw hb

theorem free_bounds (hν : springOK g ν) (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ w₀ w, coreOK g w₀ w → ∀ β : ℝ, 0 < β →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/β → ∀ n : ℕ, 2 ≤ n →
      let E := sample g (.free n) (springs g ν) w β 0
      ModularBound g (.free n) E β C ε →
      EdgeBound g (.free n) E A β ∧ OrientationBound g (.free n) E A β ∧
      ∀ v, dualVector g v → ∀ x y, sites (.free n) x → sites (.free n) y →
        shortest g (.free n) x y → 1 ≤ distance g x y →
        (2+distance g x y)^(-A * sq v / β) ≤ E (position g (.free n) v x y) := by
  refine ⟨constant C,constant_pos hc,?_⟩
  intro w₀ w hw β hb ε _ hε n hn E hmod
  exact bounds hν hc hw hb hε (.free (by omega)) hmod

theorem periodic_bounds (hν : springOK g ν) (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ w₀ w, coreOK g w₀ w → ∀ β : ℝ, 0 < β →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/β → ∀ n : ℕ, 4 ≤ n →
      let E := sample g (.periodic n) (springs g ν) w β 0
      ModularBound g (.periodic n) E β C ε →
      EdgeBound g (.periodic n) E A β ∧ OrientationBound g (.periodic n) E A β ∧
      ∀ v, dualVector g v → ∀ x y, sites (.periodic n) x → sites (.periodic n) y →
        shortest g (.periodic n) x y → 1 ≤ distance g x y →
        (2+distance g x y)^(-A * sq v / β) ≤ E (position g (.periodic n) v x y) := by
  refine ⟨constant C,constant_pos hc,?_⟩
  intro w₀ w hw β hb ε _ hε n hn E hmod
  exact bounds hν hc hw hb hε (.periodic (by omega)) hmod

end Orientation.Ext.Mechanical

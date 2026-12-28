import Orientation.General.Box.Mechanical.Projection
import Orientation.General.Orientation

/-! Distortion and unit-star moments from the modular cosine comparison.
The stress estimate can be used at every real scale since the slip
functional of an edge test vanishes exactly on closed fields. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Mechanical

variable {g : Geometry} {D : Domain} {L : Law} {w : Core} {β C ε : ℝ}

def edgeCost (C : ℝ) := 2 * ((C+4)*kornCost + 2)

lemma edgeCost_pos (hC : 0 < C) : 0 < edgeCost C := by
  have := kornCost_pos
  unfold edgeCost
  positivity

def edgeValue (g : Geometry) (D : Domain) (F : Field) (u : Config) :=
  work g D F (distortion g D u)

lemma edge_measurable (g : Geometry) (D : Domain) (F : Field) :
    Measurable (fun p => edgeValue g D F (draw g D p)) := by
  apply measurable_from_prod_countable_right
  intro m
  apply Continuous.measurable
  apply continuous_finsetSum
  intro e _
  have he := distortion_cont g D 0 m e
  exact (continuous_const.mul he.fst).add (continuous_const.mul he.snd)

lemma edge_cosine (hD : Box D) (hb : 0 < β) (hc : 0 < C) (hε : ε ≤ 1/β)
    (hmod : ModularBound g D (law g D L w β) β C ε) (F : Field) (t : ℝ) :
    exp (-(edgeCost C / (2*β) * normSq g D F) * t^2) ≤
      law g D L w β (fun u => cos (t * edgeValue g D F u)) := by
  let A := t • F
  have hh : 0 ≤ kornCost * normSq g D A := mul_nonneg kornCost_pos.le (norm_nonneg _ _ _)
  have hφ (X : Field) (hx : Closed g D X) :
      (work g D (strip g D A) X + (0 : Field →ₗ[ℝ] ℝ) X)^2 ≤
        kornCost * normSq g D A * extSq g D X := by
    rw [LinearMap.zero_apply,add_zero]
    exact work_bound hD hx A
  have he (p : Draw g D) : t * edgeValue g D F (draw g D p) =
      work g D (strip g D A) (raw g (draw g D p)) + (0 : Field →ₗ[ℝ] ℝ) (inc (disp g (draw g D p))) := by
    rw [LinearMap.zero_apply,add_zero,strip_work,strip_raw hD,edgeValue]
    exact (work_scale _ _ _ _ _).symm
  refine le_trans ?_ (cosine_bound hD hb hc hε hmod _ _ (integral_zero g) hh
    (norm_strip hD g A) hφ (fun u => t * edgeValue g D F u) he)
  unfold A edgeCost
  rw [norm_scale]
  exact le_of_eq (congrArg exp (by ring))

theorem edge_moment (hD : Box D) (hn : Normalized g D L w β)
    (hb : 0 < β) (hc : 0 < C) (hε : ε ≤ 1/β)
    (hmod : ModularBound g D (law g D L w β) β C ε) (F : Field) :
    Integrable (fun p => density g D L w β 0 0 0 p * edgeValue g D F (draw g D p)^2)
      (measure g D) ∧
    law g D L w β (fun u => edgeValue g D F u ^ 2) ≤ edgeCost C / β * normSq g D F := by
  have hpos := edgeCost_pos hc
  have hnn := norm_nonneg g D F
  have h := Ext.variance_of_cosine (μ := measure g D) (ρ := density g D L w β 0 0 0)
    (u := fun p => edgeValue g D F (draw g D p)) (M := edgeCost C / (2*β) * normSq g D F)
    (density_measurable _ _ _ _ _ _ _ _) (hn.integrable 0 0)
    (density_nn _ _ _ _ _ _ _ _) (hn.mass_pos 0 0) (edge_measurable g D F)
    (by positivity) (edge_cosine hD hb hc hε hmod F)
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

lemma observes_iff (hD : Box D) (g : Geometry) (e : Bond) :
    observes g D e ↔ e ∈ bonds g D := by cases hD <;> rfl

lemma edge_cut (A : Finset Bond) (hA : A ⊆ bonds g D) (F : Field) (s : Config) :
    edgeValue g D (cut A F) s = ∑ e ∈ A, dot (F e) (distortion g D s e) := by
  rw [edgeValue,work,← sum_subset hA (f := fun e => dot (cut A F e) (distortion g D s e))
    (fun e _ he => by simp [cut,he,dot])]
  exact sum_congr rfl fun _ he => by simp [cut,he]

theorem edge_bound (hD : Box D) (hn : Normalized g D L w β)
    (hb : 0 < β) (hc : 0 < C) (hε : ε ≤ 1/β)
    (hmod : ModularBound g D (law g D L w β) β C ε) :
    EdgeBound g D (law g D L w β) (edgeCost C) β := by
  intro A hA G
  have ha : A ⊆ bonds g D := fun e he => (observes_iff hD g e).mp (hA e he)
  have h := (edge_moment hD hn hb hc hε hmod (cut A G)).2
  simp_rw [edge_cut A ha] at h
  exact h.trans (mul_le_mul_of_nonneg_left (cut_sq A _ G) (div_nonneg (edgeCost_pos hc).le hb.le))

lemma unit_sub (hD : Box D) (g : Geometry) (x : T) : unitStar g D x ⊆ bonds g D := by
  cases hD with
  | free => exact inter_subset_right
  | @periodic n hn =>
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    refine mem_product.mpr ⟨Periodic.red_mem hn _,?_⟩
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hj
    simp only [mem_insert,mem_singleton] at h
    have hi' : i ∈ dirs g := by cases g <;> simp_all [dirs]
    rcases h with rfl|rfl <;> exact hi'

def avgLoad (g : Geometry) (D : Domain) (x : T) :=
  ((unitStar g D x).card : ℝ)⁻¹ • cut (unitStar g D x) (R g)

lemma avgLoad_eq (hD : Box D) (g : Geometry) (x : T) (s : Config) :
    edgeValue g D (avgLoad g D x) s = omega g D x s := by
  rw [avgLoad,edgeValue,work_scale,← edgeValue,edge_cut _ (unit_sub hD g x)]
  exact inv_mul_eq_div _ _

lemma avgLoad_norm (hD : Box D) (g : Geometry) (x : T) :
    normSq g D (avgLoad g D x) ≤ 2 := by
  let A := unitStar g D x
  have hu : normSq g D (cut A (R g)) ≤ 2 * A.card := by
    apply (cut_sq A _ (R g)).trans
    have hh (e : Bond) (he : e ∈ A) : sq (R g e) ≤ 2 := by
      have hm := unit_sub hD g x he
      have hi : e.2 ∈ dirs g := by
        cases hD
        · exact ((Free.active_iff _).mp hm).2.1
        · exact (mem_product.mp hm).2
      apply le_trans _ (vec_sq g e.2 hi)
      exact le_of_eq (by simp [sq,R,J,dot]; ring)
    apply (sum_le_sum hh).trans_eq
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [avgLoad,norm_scale]
  apply (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans
  change ((A.card:ℝ)⁻¹)^2 * (2 * A.card) ≤ 2
  by_cases h : A.card = 0
  · simp [h]
  have h₁ : (1:ℝ) ≤ A.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem orientation_bound (hD : Box D) (hn : Normalized g D L w β)
    (hb : 0 < β) (hc : 0 < C) (hε : ε ≤ 1/β)
    (hmod : ModularBound g D (law g D L w β) β C ε) :
    OrientationBound g D (law g D L w β) (72 * (2 * edgeCost C)) β := by
  have hp := edgeCost_pos hc
  apply orientation_of_moments hn hb (by positivity)
  intro x _
  have h := edge_moment hD hn hb hc hε hmod (avgLoad g D x)
  simp_rw [avgLoad_eq hD] at h
  exact ⟨h.1,h.2.trans ((mul_le_mul_of_nonneg_left (avgLoad_norm hD g x)
    (div_nonneg hp.le hb.le)).trans_eq (by ring))⟩

end Orientation.Ext.Mechanical

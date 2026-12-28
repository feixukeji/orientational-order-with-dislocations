import Orientation.General.Box.Mechanical.Paths

/-! The path part has integral phase on every lattice slip. The only
vector load charged in addition to the stress is its rotation correction,
whose squared norm is controlled by the endpoint distance squared divided
by the rotation norm of the box. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Mechanical

variable {g : Geometry} {D : Domain} {x y : T} {v : V}
  {L : Law} {w : Core} {β C ε : ℝ}

lemma torus_rot_lower (g : Geometry) (n : ℕ) :
    (n:ℝ)^2 ≤ rotNorm g (.periodic n) := by
  have hs : box n ×ˢ ({0} : Finset Dir) ⊆ bonds g (.periodic n) :=
    product_subset_product Subset.rfl (singleton_subset_iff.mpr (Periodic.dir0 g))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun e => sq (R g e))
    hs (fun _ _ _ => sq_nonneg' _))
  have he (z : T) : sq (R g (z,0)) = 1 := by
    cases g <;> norm_num [R,J,sq,dot,vector,point,phys,cart,a]
  simp [he,Periodic.card_box]

lemma diameter_sq (hD : Box D) (hx : sites D x) (hy : sites D y) (hs : shortest g D x y) :
    sq (Periodic.turn g (x-y)) ≤ 3 * rotNorm g D := by
  cases hD with
  | @free n hn =>
    exact (Free.box_diameter g (n := n) hx hy).trans
      (mul_le_mul_of_nonneg_left (Free.rot_lower g n) (by norm_num))
  | @periodic n hn =>
    have he (v : V) : sq (J v) = sq v := by simp [sq,dot,J]; ring
    change sq (J (point g (x-y))) ≤ _
    rw [he]
    exact (Periodic.shortest_sq hn (Periodic.shortest_lift hs)).trans
      (mul_le_mul_of_nonneg_left (torus_rot_lower g n) (by norm_num))

namespace PathData

def correction (p : PathData g D x y v) : Field :=
  (-(p.test (R g) / rotNorm g D)) • R g

lemma correction_work (p : PathData g D x y v) (X : Field) :
    work g D p.correction X = -(spin g D X * p.test (R g)) := by
  rw [correction,work_scale,work_symm]
  change _ = -((work g D X (R g) / rotNorm g D) * _)
  ring

lemma correction_cost (p : PathData g D x y v) (hD : Box D)
    (hx : sites D x) (hy : sites D y) (hs : shortest g D x y) :
    normSq g D p.correction ≤ 3 * sq v := by
  have hp := rot_pos hD g
  have hh := (sq_dot_le v (Periodic.turn g (x-y))).trans
    (mul_le_mul_of_nonneg_left (diameter_sq hD hx hy hs) (sq_nonneg' _))
  rw [correction,norm_scale,p.rotation,show normSq g D (R g) = rotNorm g D by rfl,
    neg_sq,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hp.le]

lemma controlled (p : PathData g D x y v) (hD : Box D) (X : Field) (hc : Closed g D X) :
    (work g D p.correction X + p.test X)^2 ≤ loss g x y v * kornCost * extSq g D X := by
  have he : work g D p.correction X + p.test X = p.test (strip g D X) := by
    rw [correction_work,strip,map_sub,map_smul,smul_eq_mul]
    ring
  rw [he,mul_assoc]
  exact (p.green X hc).trans (mul_le_mul_of_nonneg_left (korn hD hc) (loss_nonneg _ _ _ _))

lemma phase (p : PathData g D x y v) (hD : Box D) (z : Draw g D) :
    let s := draw g D z
    dot v (disp g s x - disp g s y - angle g D s • Periodic.turn g (x-y)) =
      work g D p.correction (raw g s) + p.test (inc (disp g s)) := by
  intro s
  have h : p.test (inc (disp g s)) = dot v (disp g s x - disp g s y) := p.endpoints z
  rw [h,p.correction_work,p.rotation,angle_eq hD]
  simp [dot]
  ring

end PathData

def positionCost (C : ℝ) := 5120 * (C+4) * kornCost + 12

lemma positionCost_pos (hc : 0 < C) : 0 < positionCost C := by
  have := kornCost_pos
  unfold positionCost
  positivity

theorem position_lower (hD : Box D) (hb : 0 < β) (hc : 0 < C) (hε : ε ≤ 1/β)
    (hmod : ModularBound g D (law g D L w β) β C ε)
    (hv : dualVector g v) (hx : sites D x) (hy : sites D y) (hs : shortest g D x y) :
    (2 + distance g x y)^(-positionCost C * sq v / β) ≤
      law g D L w β (position g D v x y) := by
  obtain ⟨p⟩ := path_exists hD hx hy hs hv
  let f := fun s => dot v (disp g s x - disp g s y - angle g D s • Periodic.turn g (x-y))
  have h := cosine_bound hD hb hc hε hmod p.correction p.test p.integral
    (mul_nonneg (loss_nonneg g x y v) kornCost_pos.le) (p.correction_cost hD hx hy hs)
    (p.controlled hD) f (p.phase hD)
  have hr : 0 ≤ distance g x y := sqrt_nonneg _
  apply le_trans _ h
  rw [rpow_def_of_pos (by positivity : 0 < 2 + distance g x y),exp_le_exp,
    ← mul_div_assoc,← neg_div]
  apply div_le_div_of_nonneg_right _ hb.le
  unfold positionCost loss
  linarith only [mul_le_mul_of_nonneg_right (Periodic.log_lower hr) (sq_nonneg' v)]

end Orientation.Ext.Mechanical

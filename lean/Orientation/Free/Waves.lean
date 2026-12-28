import Orientation.Free.Boundary
import Orientation.General.Fixed
import Orientation.Waves

/-! Plane-wave tests on the complete cells of a free box, with the zero
extension on the exterior. -/
noncomputable section
open Real
namespace Orientation.Ext.Free

def polar (ξ : Pol) (p : ℂ → ℝ) (z : ℂ) : V :=
  (p (star (ξ 0) * z),p (star (ξ 1) * z))

lemma polar_le (ξ : Pol) (p : ℂ → ℝ) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) (z u : ℂ) :
    sq (polar ξ p z - polar ξ p u) ≤ ‖z-u‖^2 * ∑ i, ‖ξ i‖^2 := by
  have h (i : Axis) : (p (star (ξ i) * z) - p (star (ξ i) * u)) ^ 2 ≤
      ‖ξ i‖^2 * ‖z-u‖^2 := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) (hp (star (ξ i)*z) (star (ξ i)*u)) 2
    rw [sq_abs,← mul_sub,norm_mul,norm_star,mul_pow] at h'
    exact h'
  simp only [sq,dot,Prod.fst_sub,Prod.snd_sub,polar,Fin.sum_univ_two]
  linarith only [h 0,h 1]

lemma polar_phase (ξ : Pol) (p : ℂ → ℝ) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖)
    (k x y : V) :
    sq (polar ξ p (phase (dot k x)) - polar ξ p (phase (dot k y))) ≤
      sq k * sq (x-y) * ∑ i, ‖ξ i‖^2 := by
  apply (polar_le ξ p hp _ _).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) (phase_diff _ _) 2).trans
  rw [sq_abs]
  simp only [sq,dot,Prod.fst_sub,Prod.snd_sub]
  linarith only [sq_nonneg (k.1*(x.2-y.2) - k.2*(x.1-y.1))]

def slot (g : Geometry) (j : Bool) : Slot := if g = .tri then (if j then 0 else 1) else 4
def pos (g : Geometry) (f : Face) := point g f.1 + offset g (slot g f.2)
def test (g : Geometry) (k : V) (ξ : Pol) (p : ℂ → ℝ) (f : Face) :=
  polar ξ p (phase (dot k (pos g f)))

lemma neighbors (g : Geometry) (x : T) (z : T) (hz : z ∈ ({0,a,b} : Region)) :
    sq (pos g (x,true) - pos g (x-z,last g)) ≤ 1 := by
  have he : pos g (x,true) - pos g (x-z,last g) =
      point g z + offset g (slot g true) - offset g (slot g (last g)) := by
    simp only [pos,point_sub]
    abel
  rw [he]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> cases g <;>
    norm_num [sq,dot,slot,last,offset,point,phys,cart,a,b] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma regular_test (g : Geometry) (k : V) (ξ : Pol) (p : ℂ → ℝ)
    (h₀ : p 0 = 0) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) :
    regular g (test g k ξ p) (∑ i, ‖ξ i‖^2) (sq k * ∑ i, ‖ξ i‖^2) := by
  constructor
  · intro f
    have hz : polar ξ p 0 = 0 := by simp [polar,h₀]
    have hh := polar_le ξ p hp (phase (dot k (pos g f))) 0
    rw [hz,sub_zero,sub_zero,show ∀ x : ℝ, ‖phase x‖ = 1 from
      fun x => Complex.norm_exp_ofReal_mul_I x,one_pow,one_mul] at hh
    exact hh
  · intro x z h
    exact (polar_phase ξ p hp k _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg' _) (neighbors _ _ _ h))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem wave_cost {n : ℕ} (hn : 1 ≤ n) (g : Geometry) (k : V) (ξ : Pol) (p : ℂ → ℝ)
    (h₀ : p 0 = 0) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) :
    cost g (.free n) ∅ (test g k ξ p) ≤
      12 * (n:ℝ)^2 * (sq k + (n:ℝ)⁻¹) * ∑ i, ‖ξ i‖^2 := by
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  apply (cost_bound hn ∅ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg' k) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (regular_test g k ξ p h₀ hp)).trans_eq
  field_simp

end Orientation.Ext.Free

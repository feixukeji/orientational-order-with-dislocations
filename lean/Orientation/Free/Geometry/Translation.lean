import Orientation.Free.Geometry.Integral
import Orientation.Periodic.Position
import Orientation.Smoothing

/-! Gaussian translation in an arbitrary physical displacement direction.
The pin cancels in the difference. Rotation affects the character but
drops out of every spring projection. -/
noncomputable section
open MeasureTheory Real Finset
open Orientation.Ext.Periodic (turn)
namespace Orientation.Ext.Free

variable {g : Geometry} {n : ℕ} {x y : T} {v : V} {ν : Dir → ℝ} {w : Core} {β : ℝ}

def posAngle (v : V) (x y : T) (p : Sample g n) :=
  dot v (phys g ((fill g n p).1 x) - phys g ((fill g n p).1 y) - theta g n p • turn g (x-y))

lemma position_eq (v : V) (x y : T) (p : Sample g n) :
    position g (.free n) v x y (fill g n p) = cos (posAngle v x y p) := rfl

lemma angle_measurable (g : Geometry) (n : ℕ) (v : V) (x y : T) :
    Measurable (posAngle (g := g) (n := n) v x y) := by
  apply measurable_from_prod_countable_right
  intro m
  have hv (z : T) : Continuous fun u : Displacements n => phys g ((fill g n (m,u)).1 z) := by
    apply (phys_cont g).comp (f := fun u => (fill g n (m,u)).1 z)
    simp only [fill,install]
    split <;> fun_prop
  have ha := ((hv x).sub (hv y)).sub
    ((angle_cont g (.free n) 0 m).smul (continuous_const (y := turn g (x-y))))
  exact ((continuous_const.mul ha.fst).add (continuous_const.mul ha.snd)).measurable

lemma position_invariant (hn : 0 < n) (hx : x ∈ vertices n) (hy : y ∈ vertices n)
    (hv : dualVector g v) :
    Invariant (gauge g n) (fun p => cos (posAngle v x y p)) := by
  rintro _ ⟨m,rfl⟩ p
  obtain ⟨k,hk⟩ := Periodic.dual_integer hv (zeroExtend m.2 x - zeroExtend m.2 y)
  have he : posAngle v x y (gaugeMap g n m+p) = posAngle v x y p + k*(2*π) := by
    rw [posAngle,posAngle,gauge_vertex m p hx,gauge_vertex m p hy,gauge_angle hn,
      map_sub,← hk,point_sub]
    simp [dot]; ring
  dsimp only
  rw [he,cos_add_int_mul_two_pi]

def displacementWork (g : Geometry) (n : ℕ) (U : T → V) (v : V) (x y : T) :=
  dot v (U x - U y - spin g (.free n) (inc U) • turn g (x-y))

lemma shift_position (p : Sample g n) (U : T → V) (t : ℝ) (v : V)
    (hx : x ∈ vertices n) (hy : y ∈ vertices n) :
    posAngle v x y (shiftDraw g n U t + p) =
      displacementWork g n U v x y * t + posAngle v x y p := by
  rw [posAngle,posAngle,shift_vertex p U t hx,shift_vertex p U t hy,shift_angle]
  simp [displacementWork,dot]; ring

def weights (g : Geometry) (ν : Dir → ℝ) := if g = .tri then (fun _ : Dir => (1:ℝ)) else ν

lemma weights_pos (hν : springOK g ν) (i : Dir) : 0 < weights g ν i := by
  cases g
  · simp [weights]
  · exact hν rfl i

def stiffness (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (U : T → V) :=
  ∑ e ∈ active g n, projection g (weights g ν) e.2 (inc U e) ^ 2

def coupling (ν : Dir → ℝ) (U : T → V) (p : Sample g n) :=
  ∑ e ∈ active g n, projection g (weights g ν) e.2 (inc U e) *
    projection g (weights g ν) e.2 (field g n p e)

lemma projection_eq (ν : Dir → ℝ) (p : Sample g n) (e : Bond) :
    projection g ν e.2 (proj g n p e) = projection g ν e.2 (field g n p e) := by
  have h : dot (vector g e.2) (proj g n p e) = dot (vector g e.2) (field g n p e) := by
    simp [proj,distortion,field,R,J,dot]; ring
  rw [projection,projection,h]

lemma elastic_eq (ν : Dir → ℝ) (p : Sample g n) :
    localElastic g (.free n) (springs g ν) (proj g n p) =
      (∑ e ∈ active g n, projection g (weights g ν) e.2 (field g n p e)^2) / 2 := by
  simp only [springs,localElastic,projection_eq]; rfl

lemma shift_elastic (ν : Dir → ℝ) (p : Sample g n) (U : T → V) (t : ℝ) :
    localElastic g (.free n) (springs g ν) (proj g n (shiftDraw g n U t+p)) =
    localElastic g (.free n) (springs g ν) (proj g n p) +
      t * coupling ν U p + t^2 * stiffness g n ν U / 2 := by
  have ha (u v : V) (i : Dir) :
      projection g (weights g ν) i (t • u + v) =
        t * projection g (weights g ν) i u + projection g (weights g ν) i v := by
    simp [projection,dot]; ring
  simp only [elastic_eq,coupling,stiffness,mul_sum,sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [shift_raw p U t e he,ha]
  ring

lemma shift_density (ν : Dir → ℝ) (w : Core) (β b : ℝ) (p : Sample g n) (U : T → V) (t : ℝ) :
    exp (-b*t^2) * ρ g n ν w β (shiftDraw g n U t + p) =
      ρ g n ν w β p * exp (-(b+β*stiffness g n ν U/2)*t^2 + (-β*coupling ν U p)*t) := by
  have hc : coreCost g (.free n) w (fill g n (shiftDraw g n U t+p)) =
      coreCost g (.free n) w (fill g n p) := by simp only [coreCost,shift_slips]
  have he := shift_elastic ν p U t
  unfold proj at he
  change exp _ * boltzmann g (.free n) (springs g ν) w β 0 0 (fill g n (shiftDraw g n U t+p)) =
    boltzmann g (.free n) (springs g ν) w β 0 0 (fill g n p) * _
  simp only [boltzmann,hc,zero_mul,add_zero,show (0:ℝ)^2 = 0 by norm_num,zero_div,he]
  split
  · simp
  · rw [← exp_add,← exp_add]
    congr 1
    ring

abbrev law (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (w : Core) (β : ℝ) :=
  sample g (.free n) (springs g ν) w β 0

theorem variational_upper (hn : 0 < n) (h : Normalized g (.free n) (springs g ν) w β)
    (hb : 0 < β) (hx : x ∈ vertices n) (hy : y ∈ vertices n) (hv : dualVector g v)
    (U : T → V) (b : ℝ) (hb' : 0 < b) :
    law g n ν w β (position g (.free n) v x y) ≤
      exp (-(displacementWork g n U v x y ^ 2)/(4*(b+β*stiffness g n ν U/2))) := by
  let r := ρ g n ν w β
  let φ := posAngle (g := g) (n := n) v x y
  let F := fun p => r p * cos (φ p)
  let l := displacementWork g n U v x y
  have hF : Invariant (gauge g n) F := by
    intro a ha p
    exact congrArg₂ (· * ·) (density_invariant hn g ν w β 0 0 a ha p)
      (position_invariant hn hx hy hv a ha p)
  have ht (t : ℝ) := translation hn r (density_invariant hn g ν w β 0 0) (shiftDraw g n U t)
  have hp : 0 ≤ stiffness g n ν U := sum_nonneg fun _ _ => sq_nonneg _
  have hz : shiftDraw g n U 0 = 0 := by ext <;> simp [shiftDraw]
  refine smooth_bound (measure g (.free n)) (fun t p => r (shiftDraw g n U t + p)) φ
    (fun p => -β*coupling ν U p) l b (b+β*stiffness g n ν U/2)
    (mass g (.free n) (springs g ν) w β 0 0 0)
    (∫ p, F p ∂measure g (.free n)) hb' (by positivity) (h.mass_pos 0 0)
    ?_ (angle_measurable g n v x y) (fun _ _ => density_nn _ _ _ _ _ _ _ _ _)
    (fun t => (ht t).2 (h.integrable 0 0)) (fun t => (ht t).1) ?_
    (fun t p => by rw [hz,zero_add]; exact shift_density ν w β b p U t)
  · apply (density_measurable g (.free n) (springs g ν) w β 0 0 0).comp
      (f := fun p : ℝ × Sample g n => shiftDraw g n U p.1 + p.2)
    have hm : Measurable (fun p : ℝ × Sample g n => shiftDraw g n U p.1) := by
      apply Measurable.prodMk measurable_const
      apply Measurable.of_eval
      intro i
      exact measurable_fst.smul measurable_const
    exact hm.add measurable_snd
  · intro t
    apply Eq.trans _ (translation hn F hF (shiftDraw g n U t)).1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    exact congrArg (fun z => r (shiftDraw g n U t+p) * cos z)
      (shift_position p U t v hx hy).symm

end Orientation.Ext.Free

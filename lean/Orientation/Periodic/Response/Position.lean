import Orientation.Periodic.Response.Tilt
import Orientation.Smoothing

/-! Translations in a periodic displacement direction preserve the
projected angle, including at the seam. The reciprocal character descends
to the winding quotient by its lattice path formula. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {x y : T} {v : V} {ν : Dir → ℝ}
  {w : Core} {β : ℝ} {U : T → V}

def posAngle (v : V) (x y : T) (p : Sample g n) :=
  dot v (phys g ((fill g n p).1 x) - phys g ((fill g n p).1 y) - theta g n p • turn g (x-y))

lemma position_eq (v : V) (x y : T) (p : Sample g n) :
    position g (.periodic n) v x y (fill g n p) = cos (posAngle v x y p) := rfl

lemma posAngle_measurable (g : Geometry) (n : ℕ) (v : V) (x y : T) :
    Measurable (posAngle (g := g) (n := n) v x y) := by
  apply measurable_from_prod_countable_right
  intro m
  have hv (z : T) : Continuous fun u : Displacements n => phys g ((fill g n (m,u)).1 z) := by
    apply (phys_cont g).comp (f := fun u => (fill g n (m,u)).1 z)
    simp only [fill,install]
    split <;> fun_prop
  have ha := ((hv x).sub (hv y)).sub
    ((angle_cont g (.periodic n) 0 m).smul (continuous_const (y := turn g (x-y))))
  exact ((continuous_const.mul ha.fst).add (continuous_const.mul ha.snd)).measurable

lemma position_invariant (hn : 0 < n) (hv : dualVector g v) (x y : T) :
    Invariant (gauge g n) (fun p => cos (posAngle v x y p)) := by
  intro m hm p
  obtain ⟨q,hq,_⟩ := short_path g y (x-y)
  rw [add_sub_cancel] at hq
  have h := character_invariant hq (proj_gauge hn hm p) v
  rw [path_phase hv hq,path_phase hv hq] at h
  have he (t : ℝ) : (phase t).re = cos t := by simp [phase,Complex.exp_re]
  simpa only [he,posAngle,theta] using (congrArg Complex.re h).symm

def shiftDraw (g : Geometry) (n : ℕ) (U : T → V) (t : ℝ) : Sample g n :=
  (0,fun x => t • latticeCoordsFor g (U x - U 0))

lemma shift_vertex (hn : 0 < n) (hu : Torus n U) (p : Sample g n) (t : ℝ) (x : T) :
    phys g ((fill g n (shiftDraw g n U t + p)).1 x) =
      t • (U x - U 0) + phys g ((fill g n p).1 x) := by
  rw [← (installed g (shiftDraw g n U t+p)).1.red_eq x,← (installed g p).1.red_eq x,
    ← hu.red_eq x]
  by_cases hz : red n x = 0
  · simp [hz,pinned]
  have hm : red n x ∈ mobile (.periodic n) := mem_erase.mpr ⟨hz,red_mem hn _⟩
  rw [fill_site hm,fill_site hm]
  change physical g (t • latticeCoordsFor g (U (red n x) - U 0) + _) = _ + physical g _
  rw [map_add,map_smul,show physical g (latticeCoordsFor g (U (red n x) - U 0)) =
    U (red n x) - U 0 from phys_coords _ _]

lemma shift_slips (p : Sample g n) (U : T → V) (t : ℝ) :
    (fill g n (shiftDraw g n U t + p)).2 = (fill g n p).2 := by
  simp [fill,install,shiftDraw]

lemma shift_raw (hn : 0 < n) (hu : Torus n U) (p : Sample g n) (t : ℝ) (e : Bond) :
    field g n (shiftDraw g n U t + p) e = t • inc U e + field g n p e := by
  simp only [field,raw,inc,shift_slips,shift_vertex hn hu,smul_sub]
  abel

lemma shift_angle (hn : 0 < n) (hu : Torus n U) (p : Sample g n) (t : ℝ) :
    theta g n (shiftDraw g n U t+p) = theta g n p := by
  have he (e) : dot (field g n (shiftDraw g n U t+p) e) (R g e) =
      t * dot (inc U e) (R g e) + dot (field g n p e) (R g e) := by
    rw [shift_raw hn hu]
    simp [dot]; ring
  change spin g (.periodic n) (field g n _) = spin g (.periodic n) (field g n p)
  unfold spin
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  change t * spin g (.periodic n) (inc U) + _ = _
  rw [spin_inc g hn hu,mul_zero,zero_add]

lemma shift_position (hn : 0 < n) (hu : Torus n U) (p : Sample g n) (t : ℝ)
    (v : V) (x y : T) :
    posAngle v x y (shiftDraw g n U t + p) = dot v (U x - U y)*t + posAngle v x y p := by
  rw [posAngle,posAngle,shift_vertex hn hu,shift_vertex hn hu,shift_angle hn hu]
  simp [dot]; ring

def stiffness (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (U : T → V) :=
  ∑ e ∈ bonds g (.periodic n), projection g (weights g ν) e.2 (inc U e) ^ 2

def coupling (ν : Dir → ℝ) (U : T → V) (p : Sample g n) :=
  ∑ e ∈ bonds g (.periodic n), projection g (weights g ν) e.2 (inc U e) *
    projection g (weights g ν) e.2 (field g n p e)

lemma elastic_eq (ν : Dir → ℝ) (p : Sample g n) :
    localElastic g (.periodic n) (springs g ν) (proj g n p) =
      (∑ e ∈ bonds g (.periodic n), projection g (weights g ν) e.2 (field g n p e)^2) / 2 := by
  simp only [springs,localElastic,project_proj]; rfl

lemma shift_elastic (hn : 0 < n) (hu : Torus n U) (ν : Dir → ℝ) (p : Sample g n) (t : ℝ) :
    localElastic g (.periodic n) (springs g ν) (proj g n (shiftDraw g n U t+p)) =
    localElastic g (.periodic n) (springs g ν) (proj g n p) +
      t * coupling ν U p + t^2 * stiffness g n ν U / 2 := by
  have ha (u v : V) (i : Dir) :
      projection g (weights g ν) i (t • u + v) =
        t * projection g (weights g ν) i u + projection g (weights g ν) i v := by
    simp [projection,dot]; ring
  simp only [elastic_eq,coupling,stiffness,mul_sum,sum_div,← sum_add_distrib,
    shift_raw hn hu,ha]
  exact sum_congr rfl fun _ _ => by ring

lemma shift_density (hn : 0 < n) (hu : Torus n U) (ν : Dir → ℝ) (w : Core)
    (β b : ℝ) (p : Sample g n) (t : ℝ) :
    exp (-b*t^2) * ρ g n ν w β (shiftDraw g n U t + p) =
      ρ g n ν w β p * exp (-(b+β*stiffness g n ν U/2)*t^2 + (-β*coupling ν U p)*t) := by
  have hc : coreCost g (.periodic n) w (fill g n (shiftDraw g n U t+p)) =
      coreCost g (.periodic n) w (fill g n p) := by simp only [coreCost,shift_slips]
  have he := shift_elastic hn hu ν p t
  unfold proj at he
  change exp _ * boltzmann g (.periodic n) (springs g ν) w β 0 0 (fill g n (shiftDraw g n U t+p)) =
    boltzmann g (.periodic n) (springs g ν) w β 0 0 (fill g n p) * _
  simp only [boltzmann,hc,zero_mul,add_zero,show (0:ℝ)^2 = 0 by norm_num,zero_div,he]
  split
  · simp
  · rw [← exp_add,← exp_add]; congr 1; ring

abbrev law (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (w : Core) (β : ℝ) :=
  sample g (.periodic n) (springs g ν) w β 0

theorem variational_upper (hn : 0 < n) (h : Normalized g (.periodic n) (springs g ν) w β)
    (hb : 0 < β) (hv : dualVector g v) (x y : T) (hu : Torus n U) (b : ℝ) (hb' : 0 < b) :
    law g n ν w β (position g (.periodic n) v x y) ≤
      exp (-(dot v (U x - U y) ^ 2)/(4*(b+β*stiffness g n ν U/2))) := by
  let r := ρ g n ν w β
  let φ := posAngle (g := g) (n := n) v x y
  let F := fun p => r p * cos (φ p)
  have hF : Invariant (gauge g n) F := by
    intro a ha p
    exact congrArg₂ (· * ·) (density_invariant hn g ν w β 0 0 a ha p)
      (position_invariant hn hv x y a ha p)
  have ht (t : ℝ) := translation hn r (density_invariant hn g ν w β 0 0) (shiftDraw g n U t)
  have hp : 0 ≤ stiffness g n ν U := sum_nonneg fun _ _ => sq_nonneg _
  have hz : shiftDraw g n U 0 = 0 := by ext <;> simp [shiftDraw]
  refine smooth_bound (measure g (.periodic n)) (fun t p => r (shiftDraw g n U t + p)) φ
    (fun p => -β*coupling ν U p) (dot v (U x-U y)) b (b+β*stiffness g n ν U/2)
    (mass g (.periodic n) (springs g ν) w β 0 0 0)
    (∫ p, F p ∂measure g (.periodic n)) hb' (by positivity) (h.mass_pos 0 0)
    ?_ (posAngle_measurable g n v x y) (fun _ _ => density_nn _ _ _ _ _ _ _ _ _)
    (fun t => (ht t).2 (h.integrable 0 0)) (fun t => (ht t).1) ?_
    (fun t p => by rw [hz,zero_add]; exact shift_density hn hu ν w β b p t)
  · apply (density_measurable g (.periodic n) (springs g ν) w β 0 0 0).comp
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
      (shift_position hn hu p t v x y).symm

end Orientation.Ext.Periodic

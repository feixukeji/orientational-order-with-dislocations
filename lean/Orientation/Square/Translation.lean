import Orientation.General.SquareIntegral
import Orientation.Smoothing

/-! A one-dimensional displacement translation in the square sample space.
The slips stay fixed along the line. The cell integral is invariant because
the position character is evaluated at a dual lattice vector. -/
noncomputable section
open Real MeasureTheory Finset
namespace Orientation.Ext.Square

variable {Λ : Region} {v : V} {U : T → V} {ν : Dir → ℝ} {β : ℝ} {w : Core}

lemma dual_integer (hv : dualVector .square v) (m : T) :
    ∃ k : ℤ, dot v (point .square m) = k * (2*π) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hv
  refine ⟨m.1*i+m.2*j,?_⟩
  simp [point,phys,dot,a,b] at hi hj ⊢
  rw [hi,hj]
  ring

def posAngle (v : V) (x y : T) (p : FixedDraw Λ) :=
  dot v ((state p).1 x - (state p).1 y)

lemma position_eq (v : V) (x y : T) (p : FixedDraw Λ) :
    position .square (.fixed Λ) v x y (state p) = cos (posAngle v x y p) := by
  simp [position,angle,phys,posAngle]

lemma posAngle_measurable (Λ : Region) (v : V) (x y : T) :
    Measurable (posAngle (Λ := Λ) v x y) := by
  have h (z : T) : Measurable fun p : FixedDraw Λ => (state p).1 z := by
    simp only [state,install]
    split <;> fun_prop
  unfold posAngle dot
  exact (measurable_const.mul ((h x).sub (h y)).fst).add
    (measurable_const.mul ((h x).sub (h y)).snd)

lemma position_invariant (Λ : Region) (hv : dualVector .square v) (x y : T) :
    Invariant (gauge .square Λ).range
      (fun p : FixedDraw Λ => cos (posAngle v x y p)) := by
  rintro _ ⟨m,rfl⟩ p
  have h (z : T) : (state (gauge .square Λ m + p)).1 z =
      point .square (zeroExtend m z) + (state p).1 z := gauge_vertex m p z
  obtain ⟨k,hk⟩ := dual_integer hv (zeroExtend m x - zeroExtend m y)
  have he : posAngle v x y (gauge .square Λ m + p) = posAngle v x y p + k * (2*π) := by
    rw [posAngle,posAngle,h,h,← hk,point_sub]
    simp [dot]
    ring
  dsimp only
  rw [he,cos_add_int_mul_two_pi]

def shiftDraw (Λ : Region) (U : T → V) (t : ℝ) : FixedDraw Λ :=
  (0,fun x => t • U x.val)

def stiffness (Λ : Region) (ν : Dir → ℝ) (U : T → V) :=
  ∑ e ∈ active Λ, projection .square ν e.2 (inc U e) ^ 2

def coupling (ν : Dir → ℝ) (U : T → V) (p : FixedDraw Λ) :=
  ∑ e ∈ active Λ, projection .square ν e.2 (inc U e) *
    projection .square ν e.2 (raw .square (state p) e)

lemma shift_vertex (hu : ∀ z, z ∉ Λ → U z = 0) (p : FixedDraw Λ) (t : ℝ) (z : T) :
    (state (shiftDraw Λ U t + p)).1 z = t • U z + (state p).1 z := by
  by_cases hz : z ∈ Λ
  · simp only [state,install,reduce,mobile,hz,↓reduceDIte]
    rfl
  · simp [state,install,reduce,mobile,hz,hu z hz]

lemma shift_slips (U : T → V) (p : FixedDraw Λ) (t : ℝ) :
    (state (shiftDraw Λ U t + p)).2 = (state p).2 := by
  simp [state,install,shiftDraw]

lemma shift_raw (hu : ∀ z, z ∉ Λ → U z = 0) (p : FixedDraw Λ) (t : ℝ) (e : Bond) :
    raw .square (state (shiftDraw Λ U t + p)) e =
      t • inc U e + raw .square (state p) e := by
  simp only [raw,inc,shift_slips,shift_vertex hu,smul_sub]
  change (t • U (e.1 + step e.2) + (state p).1 (e.1 + step e.2)) -
      (t • U e.1 + (state p).1 e.1) - point .square ((state p).2 e) =
    t • U (e.1 + step e.2) - t • U e.1 +
      ((state p).1 (e.1 + step e.2) - (state p).1 e.1 - point .square ((state p).2 e))
  abel

lemma shift_elastic (hu : ∀ z, z ∉ Λ → U z = 0) (ν : Dir → ℝ) (p : FixedDraw Λ) (t : ℝ) :
    localElastic .square (.fixed Λ) (.springs ν) (raw .square (state (shiftDraw Λ U t + p))) =
    localElastic .square (.fixed Λ) (.springs ν) (raw .square (state p)) +
      t * coupling ν U p + t^2 * stiffness Λ ν U / 2 := by
  have ha (u v : V) (i : Dir) :
      projection .square ν i (t • u + v) =
        t * projection .square ν i u + projection .square ν i v := by
    simp [projection,dot]
    ring
  simp only [localElastic,coupling,stiffness,active,shift_raw hu,ha,
    mul_sum,sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  ring

lemma shift_density (hu : ∀ z, z ∉ Λ → U z = 0) (ν : Dir → ℝ) (w : Core)
    (β b : ℝ) (p : FixedDraw Λ) (t : ℝ) :
    exp (-b*t^2) * ρ Λ ν w β (shiftDraw Λ U t + p) =
      ρ Λ ν w β p * exp (-(b+β*stiffness Λ ν U/2)*t^2 + (-β*coupling ν U p)*t) := by
  have hc : coreCost .square (.fixed Λ) w (state (shiftDraw Λ U t + p)) =
      coreCost .square (.fixed Λ) w (state p) := by simp only [coreCost,shift_slips]
  change exp _ * boltzmann .square (.fixed Λ) (.springs ν) w β 0 0
    (state (shiftDraw Λ U t + p)) =
      boltzmann .square (.fixed Λ) (.springs ν) w β 0 0 (state p) * _
  simp only [boltzmann,hc,fixed_distortion,zero_mul,add_zero,
    show (0:ℝ)^2 = 0 by norm_num,zero_div,shift_elastic hu]
  split
  · simp
  · rw [← exp_add,← exp_add]
    congr 1
    ring

theorem variational_upper (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hb : 0 < β) (hu : ∀ z, z ∉ Λ → U z = 0) (x y : T)
    (hv : dualVector .square v) (b : ℝ) (hb' : 0 < b) :
    law Λ ν w β (position .square (.fixed Λ) v x y) ≤
      exp (-(dot v (U x - U y)^2)/(4*(b+β*stiffness Λ ν U/2))) := by
  let r := ρ Λ ν w β
  let φ := posAngle (Λ := Λ) v x y
  let F := fun p => r p * cos (φ p)
  let l := dot v (U x - U y)
  have hF : Invariant (gauge .square Λ).range F := by
    intro a ha p
    exact congrArg₂ (· * ·) (density_invariant Λ ν w β a ha p)
      (position_invariant Λ hv x y a ha p)
  have ht (t : ℝ) := Ext.translation r (density_invariant Λ ν w β) (shiftDraw Λ U t)
  have hp : 0 ≤ stiffness Λ ν U := sum_nonneg fun _ _ => sq_nonneg _
  have hz : shiftDraw Λ U 0 = 0 := by ext <;> simp [shiftDraw]
  change avg ν w β (fun p : FixedDraw Λ => position .square (.fixed Λ) v x y (state p)) ≤ _
  simp_rw [position_eq]
  refine smooth_bound (ref Λ) (fun t p => r (shiftDraw Λ U t + p)) φ
    (fun p => -β*coupling ν U p) l b (b+β*stiffness Λ ν U/2)
    (mass .square (.fixed Λ) (.springs ν) w β 0 0 0)
    (∫ p, F p ∂ref Λ) hb' (by positivity) (hn.mass_pos 0 0)
    ?_ (posAngle_measurable _ _ _ _) (fun _ _ => density_nn _ _ _ _ _ _ _ _ _)
    (fun t => (ht t).2 (hn.integrable 0 0)) (fun t => (ht t).1) ?_
    (fun t p => by rw [hz,zero_add]; exact shift_density hu ν w β b p t)
  · apply (density_measurable .square (.fixed Λ) (.springs ν) w β 0 0 0).comp
      (f := fun p : ℝ × FixedDraw Λ => shiftDraw Λ U p.1 + p.2)
    have hm : Measurable (fun p : ℝ × FixedDraw Λ => shiftDraw Λ U p.1) := by
      apply Measurable.prodMk measurable_const
      apply Measurable.of_eval
      intro i
      exact measurable_fst.smul measurable_const
    exact hm.add measurable_snd
  · intro t
    apply Eq.trans _ (Ext.translation F hF (shiftDraw Λ U t)).1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    have he : l*t + φ p = φ (shiftDraw Λ U t + p) := by
      simp only [l,φ,posAngle,shift_vertex hu]
      simp [dot]
      ring
    dsimp only [F]
    rw [he]

end Orientation.Ext.Square

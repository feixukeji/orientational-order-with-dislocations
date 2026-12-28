import Orientation.General.SquareCharges
import Orientation.Square.PositionUpper

/-! A one-dimensional variation of the finite-range law, using the exact
quadratic form on the array of active bonds. -/
noncomputable section
open MeasureTheory Real
namespace Orientation.Ext.Range
variable {g : Geometry} {Λ : Region} {U : T → V} {v : V} {K : Kernel} {w : Core} {β : ℝ}

def testArray (g : Geometry) (Λ : Region) (U : T → V) : ArrayAt g Λ :=
  fun e => inc U e

def translate (g : Geometry) (Λ : Region) (U : T → V) (t : ℝ) : FixedDraw g Λ :=
  (0,fun x => t • (if g = .tri then latticeCoords (U x) else U x))

lemma translate_vertex (hu : ∀ z, z ∉ Λ → U z = 0) (p : FixedDraw g Λ) (t : ℝ) (z : T) :
    phys g ((installed g Λ (translate g Λ U t+p)).1 z) =
      t • U z + phys g ((installed g Λ p).1 z) := by
  by_cases h : z ∈ Λ
  · cases g
    · change cart _ = _ + cart _
      simp [installed,install,translate,reduce,mobile,h]
      change cart (t • latticeCoords (U z) + p.2 ⟨z,h⟩) = _
      have he (u v : V) : cart (t • u + v) = t • cart u + cart v := by
        ext <;> simp [cart] <;> ring
      rw [he,cart_latticeCoords]
      rfl
    · simp [installed,install,translate,reduce,mobile,phys,h]
      rfl
  · simp [installed,install,reduce,mobile,h,hu z h]

lemma translate_slip (U : T → V) (p : FixedDraw g Λ) (t : ℝ) :
    (installed g Λ (translate g Λ U t+p)).2 = (installed g Λ p).2 := by
  simp [installed,install,translate]

lemma translate_array (hu : ∀ z, z ∉ Λ → U z = 0) (p : FixedDraw g Λ) (t : ℝ) :
    array (translate g Λ U t+p) = t • testArray g Λ U + array p := by
  funext e
  simp only [array,field,raw,inc,translate_slip,translate_vertex hu,Pi.add_apply,Pi.smul_apply,
    testArray,smul_sub]
  abel

def coupling (K : Kernel) (U : T → V) (p : FixedDraw g Λ) :=
  (elasticForm g Λ K).polarBilin (testArray g Λ U) (array p)

lemma translate_density (hu : ∀ z, z ∉ Λ → U z = 0) (K : Kernel) (w : Core)
    (β b : ℝ) (p : FixedDraw g Λ) (t : ℝ) :
    exp (-b*t^2) * density g (.fixed Λ) (.quadratic K) w β 0 0 0 (translate g Λ U t+p) =
      density g (.fixed Λ) (.quadratic K) w β 0 0 0 p *
        exp (-(b+β * elasticForm g Λ K (testArray g Λ U)/2)*t^2 +
          (-β * coupling K U p/2)*t) := by
  let Q := elasticForm g Λ K
  have hq : Q (array (translate g Λ U t+p)) =
      Q (array p) + t * coupling K U p + t^2 * Q (testArray g Λ U) := by
    rw [translate_array hu]
    have he : Q.polarBilin (t • testArray g Λ U) (array p) = t * coupling K U p := by
      rw [map_smul]; rfl
    change Q (t • testArray g Λ U + array p) - Q (t • testArray g Λ U) - Q (array p) =
      t * coupling K U p at he
    rw [Q.map_smul,smul_eq_mul] at he
    linarith
  have he (p : FixedDraw g Λ) :
      localElastic g (.fixed Λ) (.quadratic K) (raw g (install g (.fixed Λ) 0 p)) =
        Q (array p) / 2 := elastic_array K p
  have hc : coreCost g (.fixed Λ) w (install g (.fixed Λ) 0 (translate g Λ U t+p)) =
      coreCost g (.fixed Λ) w (install g (.fixed Λ) 0 p) := by
    change coreCost _ _ _ (installed g Λ _) = coreCost _ _ _ (installed g Λ _)
    simp only [coreCost,translate_slip]
  simp only [density,boltzmann,hc,fixed_distortion,he,hq,zero_mul]
  split
  · simp
  · rw [← exp_add,← exp_add]
    congr 1
    unfold Q
    ring

def phi (v : V) (x y : T) (p : FixedDraw g Λ) :=
  dot v (phys g ((installed g Λ p).1 x) - phys g ((installed g Λ p).1 y))

lemma phi_meas (g : Geometry) (Λ : Region) (v : V) (x y : T) :
    Measurable (phi (g := g) (Λ := Λ) v x y) := by
  have h (z : T) : Measurable fun p : FixedDraw g Λ => phys g ((installed g Λ p).1 z) := by
    apply (phys_cont g).measurable.comp (f := fun p => (installed g Λ p).1 z)
    simp only [installed,install]
    split <;> fun_prop
  exact (measurable_const.mul ((h x).sub (h y)).fst).add
    (measurable_const.mul ((h x).sub (h y)).snd)

lemma phi_gauge (Λ : Region) (hv : dualVector g v) (x y : T) :
    Invariant (gauge g Λ).range (fun p => cos (phi v x y p)) := by
  rintro _ ⟨m,rfl⟩ p
  have h (z : T) : ∃ k : ℤ, dot v (point g z) = k * (2*π) := by
    cases g
    · obtain ⟨n,hn⟩ := reciprocal_integer (v := v) hv
      exact ⟨n z,hn z⟩
    · exact Square.dual_integer hv z
  obtain ⟨k,hk⟩ := h (zeroExtend m x - zeroExtend m y)
  have he : phi v x y (gauge g Λ m + p) = phi v x y p + k * (2*π) := by
    rw [phi,phi,gauge_vertex,gauge_vertex,← hk,point_sub]
    simp [dot]; ring
  dsimp only
  rw [he,cos_add_int_mul_two_pi]

theorem variational (hk : stable g K) (hn : Normalized g (.fixed Λ) (.quadratic K) w β)
    (hb : 0 < β) (hu : ∀ z, z ∉ Λ → U z = 0) (x y : T)
    (hv : dualVector g v) (b : ℝ) (hb' : 0 < b) :
    law g Λ K w β (position g (.fixed Λ) v x y) ≤
      exp (-(dot v (U x - U y)^2)/(4*(b+β*elasticForm g Λ K (testArray g Λ U)/2))) := by
  let r := density g (.fixed Λ) (.quadratic K) w β 0 0 0
  let φ := phi (g := g) (Λ := Λ) v x y
  let F := fun p => r p * cos (φ p)
  let l := dot v (U x - U y)
  have hF : Invariant (gauge g Λ).range F := fun a ha p =>
    congrArg₂ (· * ·) (invariant K w β a ha p) (phi_gauge Λ hv x y a ha p)
  have ht (t : ℝ) := Ext.translation r (invariant K w β) (translate g Λ U t)
  have hp := elasticForm_nn hk (testArray g Λ U)
  have hz : translate g Λ U 0 = 0 := by ext <;> simp [translate]
  have hm : law g Λ K w β (position g (.fixed Λ) v x y) =
      mean K w β (fun p : FixedDraw g Λ => cos (φ p)) := by
    simp only [mean,law,sample,position,angle,zero_smul,sub_zero,φ,phi,installed]
  rw [hm]
  refine smooth_bound (measure g (.fixed Λ)) (fun t p => r (translate g Λ U t+p)) φ
    (fun p => -β*coupling K U p/2) l b _ (mass g (.fixed Λ) (.quadratic K) w β 0 0 0)
    (∫ p, F p ∂measure g (.fixed Λ)) hb' (by positivity) (hn.mass_pos 0 0)
    ?_ (phi_meas _ _ _ _ _) (fun _ _ => density_nn _ _ _ _ _ _ _ _ _)
    (fun t => (ht t).2 (hn.integrable 0 0)) (fun t => (ht t).1) ?_
    (fun t p => by rw [hz,zero_add]; exact translate_density hu K w β b p t)
  · apply (density_measurable g (.fixed Λ) (.quadratic K) w β 0 0 0).comp
      (f := fun p : ℝ × FixedDraw g Λ => translate g Λ U p.1 + p.2)
    have hm' : Measurable (fun p : ℝ × FixedDraw g Λ => translate g Λ U p.1) := by
      apply Measurable.prodMk measurable_const
      apply Measurable.of_eval
      intro i
      exact measurable_fst.smul measurable_const
    exact hm'.add measurable_snd
  · intro t
    apply Eq.trans _ (Ext.translation F hF (translate g Λ U t)).1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    have he : l*t + φ p = φ (translate g Λ U t + p) := by
      simp only [l,φ,phi,translate_vertex hu]
      simp [dot]; ring
    dsimp only [F]
    rw [he]

end Orientation.Ext.Range

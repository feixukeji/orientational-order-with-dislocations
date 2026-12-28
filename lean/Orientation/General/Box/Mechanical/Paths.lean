import Orientation.General.Box.Mechanical.Projection
import Orientation.Periodic.Response.Capacity

/-! Two realizations of the path functional. On a free box use the
axis primitive. On a torus, integrate the periodized field on the cover
from `y` to the specified lift `x`, retaining the winding periods. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Mechanical

variable {g : Geometry} {D : Domain} {n : ℕ} {x y : T} {v : V}

def loss (g : Geometry) (x y : T) (v : V) := 5120 * sq v * log (2 + distance g x y)

lemma loss_nonneg (g : Geometry) (x y : T) (v : V) : 0 ≤ loss g x y v :=
  Free.pathLoss_nonneg _ _ _ _

structure PathData (g : Geometry) (D : Domain) (x y : T) (v : V) where
  test : Field →ₗ[ℝ] ℝ
  integral : IntegralTest g test
  endpoints : ∀ p : Draw g D, let u := disp g (draw g D p)
    test (inc u) = dot v (u x - u y)
  rotation : test (R g) = dot v (Periodic.turn g (x-y))
  green : ∀ X, Closed g D X →
    test (strip g D X) ^ 2 ≤ loss g x y v * normSq g D (strip g D X)

section Free

lemma primitive_add (X Y : Field) (x : T) :
    Free.primitive (X+Y) x = Free.primitive X x + Free.primitive Y x := by
  simp only [Free.primitive,Pi.add_apply,sum_add_distrib]
  abel

lemma primitive_scale (r : ℝ) (X : Field) (x : T) :
    Free.primitive (r • X) x = r • Free.primitive X x := by
  simp only [Free.primitive,Pi.smul_apply,smul_add,smul_sum]

def freeTest (x y : T) (v : V) : Field →ₗ[ℝ] ℝ where
  toFun X := dot v (Free.primitive X x - Free.primitive X y)
  map_add' := by intro X Y; simp [primitive_add,dot]; ring
  map_smul' := by intro t X; simp [primitive_scale,dot]; ring

lemma freeTest_integral (hv : dualVector g v) (x y : T) : IntegralTest g (freeTest x y v) := by
  intro m
  have he (z : T) :
      Free.primitive (lattice g m) z = Periodic.lattice g (Free.primitive m z) := by
    simp only [Free.primitive,map_add,map_sum]
    rfl
  change ∃ k : ℤ, dot v (Free.primitive (lattice g m) x - Free.primitive (lattice g m) y) = _
  rw [he,he,← map_sub]
  exact Periodic.dual_integer hv _

lemma freeTest_inc (hx : x ∈ Free.vertices n) (hy : y ∈ Free.vertices n)
    (v : V) (u : T → V) : freeTest x y v (inc u) = dot v (u x - u y) := by
  let f := fun z => Free.primitive (inc u) z - u z
  have h (e : Bond) (he : e ∈ Free.active .tri n) : inc f e = 0 := by
    have hc : Free.Closed .tri n (inc u) := fun i _ j _ => circuit_inc u i j
    have hh := Free.closed_potential _ hc e he
    rw [show inc f e = inc (Free.primitive (inc u)) e - inc u e by simp only [inc,f]; abel,
      ← hh,sub_self]
  have he := (Free.constant_on_box f h x hx).trans (Free.constant_on_box f h y hy).symm
  have hh : Free.primitive (inc u) x - Free.primitive (inc u) y = u x - u y := by
    unfold f at he
    rw [sub_eq_iff_eq_add.mp he]
    abel
  exact congrArg (dot v) hh

def freePath (hn : 0 < n) (hx : x ∈ Free.vertices n) (hy : y ∈ Free.vertices n)
    (hv : dualVector g v) : PathData g (.free n) x y v where
  test := freeTest x y v
  integral := freeTest_integral hv _ _
  endpoints := fun _ => freeTest_inc hx hy v _
  rotation := by
    have he : R g = inc (Periodic.turn g) := (funext (Free.turn_inc g)).symm
    rw [he,freeTest_inc hx hy,map_sub]
  green := by
    intro X hc
    have h : Free.Closed g n X := hc
    exact Free.closed_green hn hx hy h.remove v

end Free

section Periodic

def pathSum (n : ℕ) (p : Periodic.Path) (v : V) (X : Field) :=
  Periodic.integral p (fun e => dot v (Periodic.periodize n X e))

def torusTest (n : ℕ) (p : Periodic.Path) (v : V) : Field →ₗ[ℝ] ℝ where
  toFun := pathSum n p v
  map_add' := by
    intro X Y
    induction p with
    | nil => simp [pathSum,Periodic.integral]
    | cons e p ih =>
      simp only [pathSum,Periodic.integral,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      simp [Periodic.periodize,dot]
      ring
  map_smul' := by
    intro t X
    induction p with
    | nil => simp [pathSum,Periodic.integral]
    | cons e p ih =>
      simp only [pathSum,Periodic.integral,List.map_cons,List.sum_cons,
        RingHom.id_apply,smul_eq_mul] at ih ⊢
      rw [ih]
      simp [Periodic.periodize,dot]
      ring

lemma torusTest_integral (n : ℕ) (p : Periodic.Path) (hv : dualVector g v) :
    IntegralTest g (torusTest n p v) := by
  intro m
  let f := fun e => dot v (Periodic.periodize n (lattice g m) e)
  have hh (e : Bond) : ∃ k : ℤ, (0:ℝ) = f e - k * (2*π) := by
    obtain ⟨k,hk⟩ := Periodic.dual_integer hv (m (rep (.periodic n) e))
    exact ⟨k,(sub_eq_zero.mpr hk).symm⟩
  have hz : Periodic.integral p (fun _ => 0) = 0 := by
    induction p with
    | nil => rfl
    | cons e p ih =>
      simp only [Periodic.integral,List.map_cons,List.sum_cons,mul_zero,zero_add] at ih ⊢
      exact ih
  obtain ⟨k,hk⟩ := Periodic.integral_mod p (fun _ => 0) f hh
  rw [hz] at hk
  exact ⟨k,sub_eq_zero.mp hk.symm⟩

lemma torusTest_inc {p : Periodic.Path} (hp : Periodic.Routes g x y p) (v : V) (u : T → V)
    (hu : Periodic.Repeats n (inc u)) :
    torusTest n p v (inc u) = dot v (u x - u y) := by
  have he : (fun e => dot v (Periodic.periodize n (inc u) e)) =
      inc (fun z => dot v (u z)) := by
    rw [hu.periodize_eq]
    funext e
    simp [inc,dot]
    ring
  change Periodic.integral p (fun e => dot v (Periodic.periodize n (inc u) e)) = _
  rw [he,hp.2]
  simp [dot]
  ring

def torusPath (hn : 0 < n) (hs : shortest g (.periodic n) x y) (hv : dualVector g v)
    {p : Periodic.Path} (hp : Periodic.Routes g x y p) : PathData g (.periodic n) x y v where
  test := torusTest n p v
  integral := torusTest_integral _ _ hv
  endpoints := by
    intro q u
    have ht := (Periodic.installed g q).1
    exact torusTest_inc hp v u (Periodic.torus_inc (fun x z => congrArg (phys g) (ht x z)))
  rotation := by
    have he : inc (Periodic.turn g) = R g := funext (Free.turn_inc g)
    have ht : Periodic.Repeats n (inc (Periodic.turn g)) := by
      rw [he]; exact fun _ _ _ => rfl
    rw [← he,torusTest_inc hp v _ ht,map_sub]
  green := by
    intro X hc
    have h : Periodic.ClosedBox g n X := hc
    have hr := (Periodic.periodize_repeats n X).remove g
    have hroute : Periodic.Routes g (y+(x-y)) y p := by simpa using hp
    have he := Periodic.closed_green hn (Periodic.shortest_lift hs) hroute
      ((h.closed hn).remove n) hr v
    rw [← periodic_strip,periodic_norm] at he
    apply he.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _ _ _)
    have hr' : 0 ≤ distance g x y := sqrt_nonneg _
    change 256 * sq v * log (2 + distance g x y) ≤ 5120 * sq v * log (2 + distance g x y)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg' v))
      (log_nonneg (by linarith))

end Periodic

theorem path_exists (hD : Box D) (hx : sites D x) (hy : sites D y) (hs : shortest g D x y)
    (hv : dualVector g v) : Nonempty (PathData g D x y v) := by
  cases hD with
  | free hn => exact ⟨freePath hn hx hy hv⟩
  | periodic hn =>
    obtain ⟨p,hp,_⟩ := Periodic.short_path g y (x-y)
    rw [show y+(x-y) = x by abel] at hp
    exact ⟨torusPath hn hs hv hp⟩

end Orientation.Ext.Mechanical

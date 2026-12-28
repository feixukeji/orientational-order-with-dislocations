import Orientation.Periodic.Quotient

/-! Shortest lifts and reciprocal characters of the projected bond integral. -/
noncomputable section
open Real
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {v : V} {x y z : T}

def Shortest (g : Geometry) (n : ℕ) (x y z : T) :=
  red n z = red n (x-y) ∧
  ∀ w, red n w = red n (x-y) → sq (point g z) ≤ sq (point g w)

lemma integer_sq (g : Geometry) (z : T) : ∃ k : ℕ, sq (point g z) = k := by
  let k := z.1^2 + z.2^2 + if g = .tri then z.1*z.2 else 0
  have he : sq (point g z) = (k : ℝ) := by
    cases g <;> simp [k,sq,point,phys,cart,dot]
    · linear_combination ((z.2:ℝ)^2/4) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    · ring
  have hk : 0 ≤ k := by exact_mod_cast (he ▸ sq_nonneg' (point g z) : 0 ≤ (k:ℝ))
  exact ⟨k.toNat,he.trans (by exact_mod_cast (Int.toNat_of_nonneg hk).symm)⟩

theorem shortest_exists (g : Geometry) (n : ℕ) (x y : T) : ∃ z, Shortest g n x y z := by
  classical
  let P := fun k : ℕ => ∃ w, red n w = red n (x-y) ∧ sq (point g w) = k
  obtain ⟨k,hk⟩ := integer_sq g (x-y)
  have hp : ∃ k, P k := ⟨k,x-y,rfl,hk⟩
  obtain ⟨z,hz,he⟩ := Nat.find_spec hp
  refine ⟨z,hz,fun w hw => ?_⟩
  obtain ⟨l,hl⟩ := integer_sq g w
  rw [he,hl]
  exact_mod_cast Nat.find_min' hp (show P l from ⟨w,hw,hl⟩)

abbrev Path := List (Bond × ℤ)
def integral (p : Path) (f : Bond → ℝ) := (p.map fun e => (e.2:ℝ) * f e.1).sum

def Routes (g : Geometry) (x y : T) (p : Path) :=
  (∀ e ∈ p, e.1.2 ∈ dirs g ∧ |e.2| = 1) ∧
    ∀ f : T → ℝ, integral p (inc f) = f x - f y

lemma Routes.trans {p q : Path} (hp : Routes g x y p) (hq : Routes g y z q) :
    Routes g x z (q ++ p) := by
  refine ⟨fun e he => (List.mem_append.mp he).elim (hq.1 e) (hp.1 e),fun f => ?_⟩
  rw [show integral (q++p) (inc f) = integral q (inc f) + integral p (inc f) by
    simp [integral],hp.2,hq.2]
  ring

lemma straight (y : T) (i : Dir) (hi : i ∈ dirs g) (m : ℤ) :
    ∃ p, Routes g (y + m • step i) y p ∧ p.length = m.natAbs := by
  induction m with
  | zero => exact ⟨[],by simp [Routes,integral],rfl⟩
  | succ m ih =>
    obtain ⟨p,hp,hl⟩ := ih
    let x := y + (m:ℤ) • step i
    have he : Routes g (x+step i) x [((x,i),1)] := by simp [Routes,integral,inc,hi]
    rw [add_smul,one_smul,← add_assoc]
    exact ⟨_,he.trans hp,by simp [hl]; omega⟩
  | pred m ih =>
    obtain ⟨p,hp,hl⟩ := ih
    let x := y + -(m:ℤ) • step i
    have he : Routes g (x-step i) x [((x-step i,i),-1)] := by
      simp [Routes,integral,inc,hi]
    rw [sub_smul,one_smul,← add_sub_assoc]
    exact ⟨_,he.trans hp,by simp [hl]; omega⟩

theorem short_path (g : Geometry) (y z : T) :
    ∃ p, Routes g (y+z) y p ∧ (p.length:ℝ) ≤ 2 * √(sq (point g z)) := by
  obtain ⟨p,hp,hl⟩ := straight y _ (dir0 g) z.1
  obtain ⟨q,hq,hk⟩ := straight (y + z.1 • step 0) _ (dir1 g) z.2
  have he : y + z.1 • step 0 + z.2 • step 1 = y+z := by ext <;> simp [a,b]
  rw [he] at hq
  refine ⟨_,hq.trans hp,?_⟩
  have hcast (m : ℤ) : (m.natAbs:ℝ) = |(m:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [List.length_append,hl,hk,Nat.cast_add,hcast,hcast]
  have hb : 2 * ((z.1:ℝ)^2 + (z.2:ℝ)^2) ≤ 4 * sq (point g z) := by
    cases g <;> simp [sq,dot,point,phys,cart]
    · have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
      nlinarith [sq_nonneg ((z.1:ℝ)+z.2),congrArg (fun t => t*(z.2:ℝ)^2) h3]
    · nlinarith [sq_nonneg (z.1:ℝ),sq_nonneg (z.2:ℝ)]
  nlinarith [sq_nonneg (|(z.1:ℝ)| - |(z.2:ℝ)|),sq_abs (z.1:ℝ),sq_abs (z.2:ℝ),
    Real.sq_sqrt (sq_nonneg' (point g z)),Real.sqrt_nonneg (sq (point g z))]

lemma dual_integer (hv : dualVector g v) (m : T) :
    ∃ k : ℤ, dot v (point g m) = k * (2*π) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hv
  refine ⟨m.1*i+m.2*j,?_⟩
  cases g <;> simp [point,phys,cart,dot,a,b] at hi hj ⊢ <;>
    linarith only [congrArg (fun t => (m.1:ℝ)*t) hi,congrArg (fun t => (m.2:ℝ)*t) hj]

lemma integral_mod (p : Path) (f h : Bond → ℝ)
    (he : ∀ e, ∃ k : ℤ, f e = h e - k * (2*π)) :
    ∃ k : ℤ, integral p f = integral p h - k * (2*π) := by
  induction p with
  | nil => exact ⟨0,by simp [integral]⟩
  | cons e p ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := he e.1
    refine ⟨e.2*l+k,?_⟩
    simp only [integral,List.map_cons,List.sum_cons,hl,Int.cast_add,Int.cast_mul] at hk ⊢
    rw [hk]
    ring

def character (g : Geometry) (n : ℕ) (v : V) (p : Path) (s : Config) :=
  phase (integral p (fun e => dot v (distortion g (.periodic n) s e)))

theorem path_phase (hv : dualVector g v) {p : Path} (hp : Routes g x y p)
    (n : ℕ) (s : Config) :
    character g n v p s = phase (dot v (phys g (s.1 x) - phys g (s.1 y) -
      angle g (.periodic n) s • turn g (x-y))) := by
  let r := angle g (.periodic n) s
  let f := fun x => dot v (phys g (s.1 x) - r • turn g x)
  unfold character
  obtain ⟨k,hk⟩ := integral_mod p (fun e => dot v (distortion g (.periodic n) s e))
    (inc f) (by
      intro e
      obtain ⟨k,hk⟩ := dual_integer hv (s.2 e)
      refine ⟨k,?_⟩
      rw [← hk]
      simp only [distortion,raw,inc,f,map_add,smul_add,
        show R g e = turn g (step e.2) from rfl]
      simp [dot,r]; ring)
  rw [hk,hp.2,show f x - f y = dot v (phys g (s.1 x) - phys g (s.1 y) -
      angle g (.periodic n) s • turn g (x-y)) by rw [map_sub]; simp [f,r,dot]; ring]
  unfold phase
  push_cast
  rw [sub_mul,mul_assoc (k:ℂ),Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

theorem shortest_phase (hv : dualVector g v) (hz : Shortest g n x y z)
    {p : Path} (hp : Routes g (y+z) y p) (q : Draw g (.periodic n)) :
    character g n v p (fill g n q) = phase (dot v (phys g ((fill g n q).1 x) -
      phys g ((fill g n q).1 y) - theta g n q • turn g z)) := by
  have he : red n (y+z) = red n x := by
    rw [add_comm,← red_add,hz.1,red_add,sub_add_cancel]
  have hu := (installed g q).1
  rw [path_phase hv hp,add_sub_cancel_left,← hu.red_eq (y+z),he,hu.red_eq]

theorem character_invariant {p : Path} (hp : Routes g x y p)
    {q t : Draw g (.periodic n)} (h : Equivalent q t) (v : V) :
    character g n v p (fill g n q) = character g n v p (fill g n t) := by
  unfold character integral
  congr 2
  apply List.map_congr_left
  intro e he
  dsimp only
  rw [show distortion g (.periodic n) (fill g n q) e.1 =
    distortion g (.periodic n) (fill g n t) e.1 from h _ _ (hp.1 e he).1]

end Orientation.Ext.Periodic

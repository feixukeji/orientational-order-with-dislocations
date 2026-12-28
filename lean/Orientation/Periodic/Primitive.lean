import Orientation.Periodic.Cover
import Mathlib.Tactic.LinearCombination

/-! Integral skew periods and an explicit integral complement. -/
noncomputable section
open Real
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ}

def embed : T →+ V where
  toFun x := (x.1,x.2)
  map_zero' := by simp
  map_add' x y := by simp

def physical (g : Geometry) : V →ₗ[ℝ] V where
  toFun := phys g
  map_add' x y := by cases g <;> ext <;> simp [phys,cart] <;> ring
  map_smul' r x := by cases g <;> ext <;> simp [phys,cart] <;> ring

def lattice (g : Geometry) : T →+ V := (physical g).toAddMonoidHom.comp embed

lemma phys_injective (g : Geometry) : Function.Injective (physical g) := by
  intro x y h
  change phys g x = phys g y at h
  cases g
  · simp [phys,cart] at h
    exact Prod.ext (by linarith [h.1,h.2]) h.2
  · exact h

lemma lattice_injective (g : Geometry) : Function.Injective (lattice g) := by
  intro x y h
  have he : embed x = embed y := phys_injective g h
  simpa [embed,Prod.ext_iff] using he

def turn (g : Geometry) : T →+ V where
  toFun x := J (point g x)
  map_zero' := by simp [point,phys,cart,J]
  map_add' x y := by cases g <;> ext <;> simp [J,point,phys,cart] <;> ring

def scale (g : Geometry) : ℝ := if g = .tri then √3 else 1

lemma period_pos (g : Geometry) (hn : 0 < n) : 0 < period g n := by
  cases g <;> simp [period] <;> positivity

lemma period_mul (g : Geometry) (hn : 0 < n) : period g n * n = scale g := by
  exact div_mul_cancel₀ _ (by positivity)

/-- Columns are (-1,2),(-2,1) or (0,1),(-1,0). -/
def generator (g : Geometry) : T →+ T where
  toFun x := if g = .tri then (-x.1-2*x.2,2*x.1+x.2) else (-x.2,x.1)
  map_zero' := by simp
  map_add' x y := by cases g <;> ext <;> simp <;> ring

lemma generator_eq (g : Geometry) (x : T) :
    lattice g (generator g x) = scale g • turn g x := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  cases g <;> ext <;> simp [lattice,physical,embed,generator,turn,point,phys,cart,scale,J]
  · linear_combination (x.2 / 2 : ℝ) * h
  · ring

def skewPair (g : Geometry) (k : ℤ) : T × T := (k • generator g a,k • generator g b)

def index (g : Geometry) (t : T × T) := if g = .tri then -t.1.1 else t.1.2

@[simp] lemma index_skew (g : Geometry) (k : ℤ) : index g (skewPair g k) = k := by
  cases g <;> simp [index,skewPair,generator,a]

def splitBasis (g : Geometry) : (T × T) ≃ (ℤ × ℤ × T) where
  toFun t := (index g t, (if g = .tri then t.1.2 else t.1.1) -
    (if g = .tri then 2 else 0) * index g t, t.2 - (skewPair g (index g t)).2)
  invFun p := (if g = .tri then (-p.1,p.2.1 + 2*p.1) else (p.2.1,p.1),
    p.2.2 + (skewPair g p.1).2)
  left_inv t := by cases g <;> simp [index]
  right_inv p := by cases g <;> simp [index]

@[simp] lemma basis_skew (g : Geometry) (k : ℤ) : splitBasis g (skewPair g k) = (k,0,0) := by
  simp [splitBasis]
  cases g <;> simp [skewPair,generator,a]
  ring

lemma quantize {s : ℝ} {x : T} (h : lattice g x = s • turn g a) :
    s = (index g (x,0) : ℝ) * scale g := by
  cases g <;> simp [index,scale,lattice,physical,embed,turn,point,phys,cart,J,a] at h ⊢
  · linear_combination √3 * h.1 - h.2
  · exact h.2.symm

theorem primitive_step (g : Geometry) (hn : 0 < n) (s : ℝ) :
    (∀ z, ∃ m : T, point g m = (s * n) • turn g z) ↔
      ∃ k : ℤ, s = k * period g n := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h a
    refine ⟨index g (x,0),mul_right_cancel₀ (show (n:ℝ) ≠ 0 by positivity) ?_⟩
    rw [mul_assoc,period_mul g hn]
    exact quantize hx
  · rintro ⟨k,rfl⟩ z
    refine ⟨k • generator g z,?_⟩
    change lattice g _ = _
    rw [map_zsmul,generator_eq,mul_assoc,period_mul g hn,mul_smul,Int.cast_smul_eq_zsmul]

lemma skew_lin (g : Geometry) (k : ℤ) (z : T) :
    lin (skewPair g k) z = k • generator g z := by
  cases g <;> ext <;> simp [lin,skewPair,generator,a,b] <;> ring

lemma skew_image (g : Geometry) (k : ℤ) (z : T) :
    lattice g (lin (skewPair g k) z) = ((k:ℝ)*scale g) • turn g z := by
  rw [skew_lin,map_zsmul,generator_eq,mul_smul,Int.cast_smul_eq_zsmul]

lemma skew_of_axes {r s : V}
    (ha : dot (vector g 0) r = 0) (hb : dot (vector g 1) s = 0)
    (hc : dot (vector g 2) (s-r) = 0) :
    r = r.2 • turn g a ∧ s = r.2 • turn g b := by
  cases g <;> simp [vector,point,phys,cart,dot,a,b,turn,J,Prod.ext_iff] at ha hb hc ⊢
  · refine ⟨ha,by linarith,?_⟩
    apply mul_left_cancel₀ (show (√3:ℝ) ≠ 0 by positivity)
    linarith
  · exact ⟨ha,by linarith,hb⟩

/-- Zero spring energy for the affine field F, scaled by n. -/
def Flat (g : Geometry) (t : T × T) := ∀ i ∈ dirs g,
  dot (vector g i) (lattice g (lin t (step i))) = 0

lemma orthogonal (g : Geometry) (i : Dir) (s : ℝ) :
    dot (vector g i) (s • turn g (step i)) = 0 := by
  simp [dot,vector,turn,J]; ring

theorem flat_iff (g : Geometry) (t : T × T) :
    Flat g t ↔ ∃! k : ℤ, t = skewPair g k := by
  constructor
  · intro h
    have ha := h _ (dir0 g)
    have hb := h _ (dir1 g)
    have hc := h _ (dir2 g)
    rw [step0,lin_a] at ha
    rw [step1,lin_b] at hb
    rw [step2,show lin t (b-a) = t.2-t.1 by simp [lin,a,b,sub_eq_add_neg,add_comm],
      map_sub] at hc
    obtain ⟨hr,hs⟩ := skew_of_axes ha hb hc
    have hq : (lattice g t.1).2 = (index g t : ℝ) * scale g := quantize hr
    rw [hq] at hr hs
    refine ⟨index g t,Prod.ext (lattice_injective g ?_) (lattice_injective g ?_),?_⟩
    · simpa using hr.trans (skew_image g (index g t) a).symm
    · simpa using hs.trans (skew_image g (index g t) b).symm
    · rintro k rfl; simp
  · rintro ⟨k,rfl,_⟩ i _
    rw [skew_image]
    exact orthogonal _ _ _

end Orientation.Ext.Periodic

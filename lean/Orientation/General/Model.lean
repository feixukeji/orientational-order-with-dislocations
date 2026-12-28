import Orientation.Statement

/-! The two lattices, the finite graphs, and their integration domains.
Bond indices always give the tail on the cover, including at a periodic seam. -/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Orientation.Ext

inductive Geometry where
  | tri
  | square
  deriving DecidableEq

abbrev Dir := Fin 4
abbrev Bond := T × Dir
abbrev Config := (T → V) × (Bond → T)
abbrev Field := Bond → V
abbrev Average := (Config → ℝ) → ℝ

def phys (g : Geometry) (z : V) : V := if g = .tri then cart z else z
def point (g : Geometry) (x : T) := phys g (x.1,x.2)
def step (i : Dir) : T := if i = 0 then a else if i = 1 then b else if i = 2 then b-a else a+b
def vector (g : Geometry) (i : Dir) := point g (step i)
def dirs (g : Geometry) : Finset Dir := if g = .tri then {0,1,2} else Finset.univ
def triangles (g : Geometry) : Finset Dir := if g = .tri then {0,1} else Finset.univ
def symmetry (g : Geometry) : ℝ := if g = .tri then 6 else 4
def dualVector (g : Geometry) (v : V) : Prop :=
  (∃ m : ℤ, dot v (point g a) = 2*π*m) ∧ (∃ m : ℤ, dot v (point g b) = 2*π*m)
def coreOK (g : Geometry) (w₀ : ℝ) (w : Core) : Prop :=
  0 < w₀ ∧ w 0 = 0 ∧ (∀ m, w (-m) = w m) ∧
    ∀ m, ENNReal.ofReal (w₀ * sq (point g m)) ≤ w m

def inc {M : Type} [AddCommGroup M] (u : T → M) (e : Bond) :=
  u (e.1 + step e.2) - u e.1
def raw (g : Geometry) (s : Config) (e : Bond) :=
  inc (fun x => phys g (s.1 x)) e - point g (s.2 e)

-- 0 and 1 use the descending diagonal; 2 and 3 use the ascending one.
def circuit {M : Type} [AddCommGroup M] (X : Bond → M) (x : T) (i : Dir) : M :=
  if i = 0 then X (x,0) + X (x+a,2) - X (x,1)
  else if i = 1 then X (x+a,1) - X (x+b,0) - X (x+a,2)
  else if i = 2 then X (x,0) + X (x+a,1) - X (x,3)
  else X (x,3) - X (x+b,0) - X (x,1)

def boundary {M : Type} [AddCommGroup M] (X : Bond → M) (x : T) :=
  X (x,0) + X (x+a,1) - X (x+b,0) - X (x,1)

inductive Domain where
  | fixed (Λ : Region)
  | free (n : ℕ)
  | periodic (n : ℕ)

def box (n : ℕ) : Region :=
  Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n
def reduce (D : Domain) (x : T) : T :=
  match D with
  | .periodic n => (x.1 % n,x.2 % n)
  | _ => x
def rep (D : Domain) (e : Bond) : Bond := (reduce D e.1,e.2)
def mobile : Domain → Region
  | .fixed Λ => Λ
  | .free n => (box (n+1)).erase 0
  | .periodic n => (box n).erase 0
def cells : Domain → Region
  | .fixed Λ => Λ.biUnion fun x => {x,x-a,x-b,x-a-b}
  | .free n | .periodic n => box n
def size : Domain → ℕ
  | .fixed Λ => Λ.card
  | .free n | .periodic n => n^2
def starAt (I : Finset Dir) (x : T) : Finset Bond :=
  I.biUnion fun i => {(x,i),(x-step i,i)}
def bonds (g : Geometry) : Domain → Finset Bond
  | .fixed Λ => Λ.biUnion (starAt (dirs g))
  | .free n => ((box (n+1)) ×ˢ dirs g).filter fun e => e.1 + step e.2 ∈ box (n+1)
  | .periodic n => box n ×ˢ dirs g

-- For fixed exterior all sites, including exterior sites, may be tested.
def sites (D : Domain) (x : T) : Prop :=
  match D with
  | .free n => x ∈ box (n+1)
  | _ => True
def observes (g : Geometry) (D : Domain) (e : Bond) : Prop :=
  match D with
  | .fixed _ => e.2 ∈ dirs g
  | _ => e ∈ bonds g D

abbrev Slips (g : Geometry) (D : Domain) := ↥(bonds g D) → T
abbrev Draw (g : Geometry) (D : Domain) := Slips g D × Disp (mobile D)
def install (g : Geometry) (D : Domain) (s : Config) (p : Draw g D) : Config :=
  (fun x => if h : reduce D x ∈ mobile D then p.2 ⟨_,h⟩ else s.1 (reduce D x),
   fun e => if h : rep D e ∈ bonds g D then p.1 ⟨_,h⟩ else s.2 (rep D e))

def R (g : Geometry) (e : Bond) := J (vector g e.2)
def rotNorm (g : Geometry) (D : Domain) := ∑ e ∈ bonds g D, sq (R g e)
def spin (g : Geometry) (D : Domain) (X : Field) :=
  (∑ e ∈ bonds g D, dot (X e) (R g e)) / rotNorm g D
def angle (g : Geometry) (D : Domain) (s : Config) : ℝ :=
  match D with
  | .fixed _ => 0
  | _ => spin g D (raw g s)
def distortion (g : Geometry) (D : Domain) (s : Config) (e : Bond) :=
  raw g s e - angle g D s • R g e

-- Free: integrate along a unit interval of rotations and project onto
-- the section. Periodic: a half-open interval of one primitive winding.
def period (g : Geometry) (n : ℕ) : ℝ := (if g = .tri then √3 else 1) / n
def window (g : Geometry) (D : Domain) : Set (Draw g D) :=
  {p | angle g D (install g D 0 p) ∈ Set.Ico 0
    (match D with | .periodic n => period g n | _ => (1 : ℝ))}
def measure (g : Geometry) (D : Domain) : Measure (Draw g D) :=
  (Measure.count.prod (volume.restrict (cell (mobile D)))).restrict (window g D)

-- d*R is the normal in pinned physical displacement coordinates.
def normal (g : Geometry) (D : Domain) (x : T) : V :=
  ∑ e ∈ bonds g D, ((if e.1 + step e.2 = x then R g e else 0) -
    (if e.1 = x then R g e else 0))
def jacobian (g : Geometry) (D : Domain) :=
  (if g = .tri then √3 / 2 else 1) ^ (mobile D).card *
    match D with
    | .free _ => √(∑ x ∈ mobile D, sq (normal g D x)) / rotNorm g D
    | _ => 1

def coreCost (g : Geometry) (D : Domain) (w : Core) (s : Config) : ℝ≥0∞ :=
  ∑ x ∈ cells D, ∑ i ∈ triangles g, w (circuit s.2 x i)

end Orientation.Ext

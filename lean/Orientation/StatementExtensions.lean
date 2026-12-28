import Orientation.General.Energy

/-!
# Statements of Theorems 4–7

`General.Model` gives the lattices, oriented bonds, circuits and integration
domains. `General.Energy` gives the spring and convolution laws. No proof
module is needed to read these statements.
-/
noncomputable section
open MeasureTheory Real
namespace Orientation.Ext

def EdgeBound (g : Geometry) (D : Domain) (E : Average) (C β : ℝ) : Prop :=
  ∀ A : Finset Bond, (∀ e ∈ A, observes g D e) → ∀ G : Field,
    E (fun s => (∑ e ∈ A, dot (G e) (distortion g D s e))^2) ≤
      C / β * ∑ e ∈ A, sq (G e)

def unitStar (g : Geometry) (D : Domain) (x : T) : Finset Bond :=
  let A := starAt (if g = .tri then {0,1,2} else {0,1}) x
  match D with
  | .free _ => A ∩ bonds g D
  | .periodic _ => A.image (rep D)
  | .fixed _ => A
def omega (g : Geometry) (D : Domain) (x : T) (s : Config) :=
  (∑ e ∈ unitStar g D x, dot (R g e) (distortion g D s e)) / (unitStar g D x).card
def orient (g : Geometry) (D : Domain) (x : T) (s : Config) :=
  cos (symmetry g * omega g D x s)
def OrientationBound (g : Geometry) (D : Domain) (E : Average) (C β : ℝ) : Prop :=
  ∀ x y, sites D x → sites D y →
    E (fun s => omega g D x s ^ 2) ≤ C / β ∧ 1 - C / β ≤ E (orient g D x) ∧
    1 - C / β ≤ E (fun s => cos (symmetry g * (omega g D x s - omega g D y s)))

-- Fixed exterior: tests have arbitrary finite support in the plane.
-- Free: extend the test by zero. Periodic: extend it by periodicity.
def faceSites (D : Domain) (A : Region) : Region :=
  match D with | .fixed _ => A | _ => cells D
def extend (D : Domain) (A : Region) (h : Face → V) (f : Face) : V :=
  let x := reduce D f.1
  if x ∈ faceSites D A then h (x,f.2) else 0
def dualCost (g : Geometry) (h : Face → V) (x : T) :=
  if g = .tri then ∑ i : Fin 3, sq (dual h (x,i))
  else sq (h (x,true) - h (x-a,true)) + sq (h (x,true) - h (x-b,true))
def cost (g : Geometry) (D : Domain) (A : Region) (h : Face → V) :=
  let f := dualCost g (extend D A h)
  match D with | .periodic _ => ∑ x ∈ cells D, f x | _ => ∑ᶠ x, f x
def faceWork (g : Geometry) (D : Domain) (A : Region) (h : Face → V) (s : Config) :=
  ∑ x ∈ faceSites D A, if g = .tri then
    dot (h (x,true)) (point g (circuit s.2 x 0)) +
    dot (h (x,false)) (point g (circuit s.2 x 1))
  else dot (h (x,true)) (point g (boundary s.2 x))
def ChargeBound (g : Geometry) (D : Domain) (E : Average) (ε : ℝ) : Prop :=
  ∀ A h, E (fun s => faceWork g D A h s ^ 2) ≤ ε * cost g D A h

-- Slot 4 is the square boundary. The four other slots are triangle
-- circulations, with their own barycenters in either triangulation.
abbrev Slot := Fin 5
def spectra (g : Geometry) : Finset (Finset Slot) :=
  if g = .tri then {{0,1}} else {{4},{0,1},{2,3},{0,1,2,3}}
def offset (g : Geometry) (i : Slot) : V :=
  phys g (if i = 0 then (1/3,1/3) else if i = 1 then (2/3,2/3)
          else if i = 2 then (2/3,1/3) else if i = 3 then (1/3,2/3) else (1/2,1/2))
def charge (g : Geometry) (s : Config) (x : T) (i : Slot) :=
  point g (if h : i.val < 4 then circuit s.2 x ⟨i.val,h⟩ else boundary s.2 x)
def qHat (g : Geometry) (D : Domain) (I : Finset Slot) (k : V) (s : Config) (l : Axis) :=
  ∑ x ∈ cells D, ∑ i ∈ I, phase (dot k (point g x + offset g i)) *
    (coord (charge g s x i) l : ℂ)
def meanC (E : Average) (f : Config → ℂ) : ℂ :=
  ⟨E (fun s => (f s).re), E (fun s => (f s).im)⟩
def S (g : Geometry) (D : Domain) (E : Average) (I : Finset Slot) (k : V) :
    Matrix Axis Axis ℂ :=
  Matrix.of fun l m =>
    meanC E (fun s => qHat g D I k s l * star (qHat g D I k s m)) / size D
def waveOK (g : Geometry) (D : Domain) (k : V) : Prop :=
  match D with | .periodic n => dualVector g ((n : ℝ) • k) | _ => True
def correction : Domain → ℝ
  | .free n => (n : ℝ)⁻¹
  | _ => 0
def SpectrumBound (g : Geometry) (D : Domain) (E : Average) (C ε : ℝ) : Prop :=
  ∀ I ∈ spectra g, ∀ k, waveOK g D k →
    MatrixBound (S g D E I k) (C * ε * (sq k + correction D))

def distance (g : Geometry) (x y : T) := √(sq (point g (x-y)))
def shortest (g : Geometry) (D : Domain) (x y : T) : Prop :=
  match D with
  | .periodic _ => reduce D x ≠ reduce D y ∧
      ∀ z, reduce D z = reduce D y → distance g x y ≤ distance g x z
  | _ => True
def interiorAt (g : Geometry) (D : Domain) (x : T) (r : ℝ) : Prop :=
  match D with
  | .fixed Λ => ∀ z, z ∉ Λ → r ≤ distance g x z
  | _ => True

-- x and y are lifts. The displacement difference is periodic; the
-- rotation correction uses the separation on the cover. The integral
-- slip along the path drops out of the reciprocal character.
def position (g : Geometry) (D : Domain) (v : V) (x y : T) (s : Config) :=
  cos (dot v (phys g (s.1 x) - phys g (s.1 y) - angle g D s • J (point g (x-y))))
def PositionBound (g : Geometry) (D : Domain) (E : Average) (C c β : ℝ) (K : Prefactor)
    (bulk : T → ℝ → Prop) : Prop :=
  ∀ v, dualVector g v → v ≠ 0 → ∀ x y, sites D x → sites D y → shortest g D x y →
    let r := distance g x y
    1 ≤ r → (2+r)^(-C * sq v / β) ≤ E (position g D v x y) ∧
      ∀ δ : ℝ, 0 < δ → (bulk x (δ*r) ∨ bulk y (δ*r)) →
        E (position g D v x y) ≤ K δ v * (2+r)^(-c * sq v / β)

def Finite (g : Geometry) (D : Domain) (L : Law) (w : Core) (β C c ε : ℝ)
    (K : Prefactor) : Prop :=
  let E := sample g D L w β 0
  Normalized g D L w β ∧ EdgeBound g D E C β ∧ OrientationBound g D E C β ∧
  ChargeBound g D E ε ∧ SpectrumBound g D E C ε ∧
  PositionBound g D E C c β K (interiorAt g D)

def allowed (g : Geometry) (w : Core) (s : Config) : Prop :=
  (∀ x, s.1 x ∈ unitCell) ∧ (∀ e, e.2 ∉ dirs g → s.2 e = 0) ∧
  ∀ x, ∀ i ∈ triangles g, w (circuit s.2 x i) ≠ ⊤
def DLR (g : Geometry) (L : Law) (w : Core) (β : ℝ) (μ : Measure Config) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ s ∂μ, allowed g w s) ∧
  ∀ Λ : Region, Λ.Nonempty → let D := Domain.fixed Λ
    (∀ᵐ s ∂μ, 0 < mass g D L w β 0 0 s ∧
      Integrable (density g D L w β 0 0 s) (measure g D)) ∧
    ∀ f : Config → ℝ, Measurable f → (∃ M : ℝ, ∀ s, |f s| ≤ M) →
      Integrable (fun s => sample g D L w β s f) μ ∧
      (∫ s, sample g D L w β s f ∂μ) = ∫ s, f s ∂μ

def shift (z : T) (s : Config) : Config :=
  (fun x => s.1 (x+z), fun e => s.2 (e.1+z,e.2))
def rotate (g : Geometry) (t : ℝ) (s : Config) : Config :=
  let r := fun x => t • J (point g x)
  let u := fun x => s.1 x + if g = .tri then latticeCoords (r x) else r x
  let m := fun x => (⌊(u x).1⌋,⌊(u x).2⌋)
  (fun x => u x - (((m x).1 : ℝ),((m x).2 : ℝ)),
   fun e => if e.2 ∈ dirs g then s.2 e - inc m e else 0)

abbrev Component := Slot × Axis
abbrev Spectrum := V → Matrix Component Component ℂ
def frequency (g : Geometry) (k : V) : V := (dot k (point g a), dot k (point g b))
-- Pad the two triangular channels by zero in the common matrix type.
-- There is no second diagonal or independently measured square in this case.
def channel (g : Geometry) (x : T) (i : Component) (s : Config) :=
  match g with
  | .tri => if i.1.val < 2 then coord (charge .tri s x i.1) i.2 else 0
  | .square => coord (charge .square s x i.1) i.2
def net (g : Geometry) (I : Finset Slot) (A : Spectrum) (k : V) : Matrix Axis Axis ℂ :=
  Matrix.of fun l m => ∑ i ∈ I, ∑ j ∈ I,
    phase (dot k (offset g i - offset g j)) * A (frequency g k) (i,l) (j,m)
def InfiniteSpectrum (g : Geometry) (μ : Measure Config) (C ε : ℝ) : Prop :=
  ∃ A : Spectrum,
    (∀ i j, IntegrableOn (fun θ => A θ i j) bz) ∧
    (∀ θ n m, A (θ + (2*π*(n:ℤ),2*π*(m:ℤ))) = A θ) ∧
    (∀ x : T, ∀ i j, ((∫ s, channel g x i s * channel g 0 j s ∂μ) : ℂ) =
      (∫ θ in bz, phase (-dot θ (x.1,x.2)) * A θ i j) / (2*(π:ℂ))^2) ∧
    ∀ᵐ k ∂(volume : Measure V), ∀ I ∈ spectra g, MatrixBound (net g I A k) (C * ε * sq k)

-- The empty fixed set here only indicates full-plane tests and no projection.
def InfiniteState (g : Geometry) (L : Law) (w : Core) (β C c ε : ℝ) (K : Prefactor) : Prop :=
  ∃ μ : Measure Config, DLR g L w β μ ∧ (∀ z, μ.map (shift z) = μ) ∧
    (∀ e, e.2 ∈ dirs g → Integrable (fun s => sq (raw g s e)) μ) ∧
    (let E : Average := fun f => ∫ s, f s ∂μ
     let D := Domain.fixed ∅
     EdgeBound g D E C β ∧ OrientationBound g D E C β ∧ ChargeBound g D E ε ∧
     InfiniteSpectrum g μ C ε ∧ PositionBound g D E C c β K (fun _ _ => True) ∧
     0 < E (orient g D 0)) ∧
    (∀ t, DLR g L w β (μ.map (rotate g t))) ∧ ∃ t, μ.map (rotate g t) ≠ μ

def rectangle (Λ : Region) : Prop :=
  ∃ l r u v : ℤ, Λ = Finset.Icc l r ×ˢ Finset.Icc u v
def LowTemperature (g : Geometry)
    (P : Core → ℝ → ℝ → ℝ → ℝ → Prefactor → Prop) : Prop :=
  ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
  ∃ K : Prefactor, (∀ δ v, 0 < K δ v) ∧
  ∀ w₀ w, coreOK g w₀ w → let l := min 1 w₀
  ∀ β : ℝ, C₀ * l⁻¹ * log (2/l) ≤ β → P w β C c (C * exp (-c*l*β)) K
def FixedExterior (g : Geometry) (L : Law) : Prop :=
  LowTemperature g fun w β C c ε K =>
    (∀ Λ : Region, Λ.Nonempty → (g = .square → rectangle Λ) →
      Finite g (.fixed Λ) L w β C c ε K ∧ Response g (.fixed Λ) L w β C ε) ∧
    InfiniteState g L w β C c ε K

end Orientation.Ext
namespace Orientation
open Ext

def Theorem4 : Prop :=
  ∀ ν : Dir → ℝ, (∀ i, 0 < ν i) → FixedExterior .square (.springs ν)

def Theorem5 : Prop :=
  ∀ g K, stable g K → FixedExterior g (.quadratic K)

def Theorem6 : Prop :=
  ∀ g ν, springOK g ν → LowTemperature g fun w β C c ε K =>
    ∀ n : ℕ, 2 ≤ n → Ext.Finite g (.free n) (springs g ν) w β C c ε K

def Theorem7 : Prop :=
  ∀ g ν, springOK g ν → LowTemperature g fun w β C c ε K =>
    ∀ n : ℕ, 4 ≤ n → Ext.Finite g (.periodic n) (springs g ν) w β C c ε K ∧
      Ext.Response g (.periodic n) (springs g ν) w β C ε

end Orientation

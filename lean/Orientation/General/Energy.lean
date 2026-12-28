import Orientation.General.Model

/-! Energy, local conditional weights, and affine strain. Frequencies for the
convolution operator are in lattice coordinates. Its blocks act on physical vectors. -/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Orientation.Ext

def action (F : Strain) (v : V) : V :=
  (F 0 0*v.1 + F 0 1*v.2, F 1 0*v.1 + F 1 1*v.2)
def affine (g : Geometry) (F : Strain) (i : Dir) := action F (vector g i)

structure Kernel where
  support : Finset T
  block : T → Dir → Dir → Strain

def coeff (K : Kernel) (z : T) (i j : Dir) :=
  if z ∈ K.support then K.block z i j else 0
def convolve (g : Geometry) (K : Kernel) (X : Field) (e : Bond) : V :=
  ∑ z ∈ K.support, ∑ j ∈ dirs g, action (K.block z e.2 j) (X (e.1+z,j))
def stress (g : Geometry) (K : Kernel) (F : Strain) (i : Dir) :=
  convolve g K (fun e => affine g F e.2) (0,i)
def modulus (g : Geometry) (K : Kernel) (F : Strain) :=
  ∑ i ∈ dirs g, dot (affine g F i) (stress g K F i)

def wave (θ : V) (x : T) := phase (dot θ (x.1,x.2))
def symbolForm (g : Geometry) (K : Kernel) (θ : V) (U : Dir → Pol) : ℝ :=
  (∑ z ∈ K.support, ∑ i ∈ dirs g, ∑ j ∈ dirs g, ∑ l, ∑ m,
    star (U i l) * K.block z i j l m * wave θ z * U j m).re
def stable (g : Geometry) (K : Kernel) : Prop :=
  (∀ z, ∀ i ∈ dirs g, ∀ j ∈ dirs g, ∀ l m,
    coeff K z i j l m = coeff K (-z) j i m l) ∧
  (∀ θ U, 0 ≤ symbolForm g K θ U) ∧
  (∀ F, modulus g K F = 0 ↔ ∀ l m, F l m = -F m l) ∧
  ∀ θ, wave θ a ≠ 1 ∨ wave θ b ≠ 1 → ∀ v : Pol, v ≠ 0 →
    0 < symbolForm g K θ (fun i l => (wave θ (step i)-1) * v l)

inductive Law where
  | springs (ν : Dir → ℝ)
  | quadratic (K : Kernel)

def springs (g : Geometry) (ν : Dir → ℝ) :=
  Law.springs (if g = .tri then fun _ => 1 else ν)
def springOK (g : Geometry) (ν : Dir → ℝ) : Prop :=
  g = .square → ∀ i, 0 < ν i
def projection (g : Geometry) (ν : Dir → ℝ) (i : Dir) (v : V) :=
  √(ν i) * dot (vector g i) v / √(sq (vector g i))
def work (g : Geometry) (D : Domain) (L : Law) (F : Strain) (X : Field) : ℝ :=
  match L with
  | .springs ν => ∑ e ∈ bonds g D,
      projection g ν e.2 (affine g F e.2) * projection g ν e.2 (X e)
  | .quadratic K => ∑ e ∈ bonds g D, dot (stress g K F e.2) (X e)
def bareTotal (g : Geometry) (D : Domain) (L : Law) (F : Strain) : ℝ :=
  match L with
  | .springs ν => ∑ e ∈ bonds g D, projection g ν e.2 (affine g F e.2) ^ 2
  | .quadratic K => size D * modulus g K F

-- A pair meeting the updated bonds at both ends has coefficient 1/2
-- in each order. A pair with only one updated end is included once.
def localElastic (g : Geometry) (D : Domain) (L : Law) (X : Field) : ℝ :=
  match L with
  | .springs ν => (∑ e ∈ bonds g D, projection g ν e.2 (X e)^2) / 2
  | .quadratic K =>
    let Y := fun e => if e ∈ bonds g D then (1/2 : ℝ) • X e else X e
    ∑ e ∈ bonds g D, dot (X e) (convolve g K Y e)

def boltzmann (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ)
    (F : Strain) (t : ℝ) (s : Config) :=
  let X := distortion g D s
  let H := localElastic g D L X + t * work g D L F X + t^2 * bareTotal g D L F / 2
  if coreCost g D w s = ⊤ then 0 else exp (-β * (H + (coreCost g D w s).toReal))

def density (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ)
    (F : Strain) (t : ℝ) (s : Config) (p : Draw g D) :=
  boltzmann g D L w β F t (install g D s p)
def mass (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ)
    (F : Strain) (t : ℝ) (s : Config) :=
  ∫ p, density g D L w β F t s p ∂measure g D
def Z (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ) (F : Strain) (t : ℝ) :=
  jacobian g D * mass g D L w β F t 0
def freeEnergy (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ) (F : Strain) (t : ℝ) :=
  -log (Z g D L w β F t) / (β * size D)
def sample (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ) (s : Config) : Average :=
  fun f => (∫ p, density g D L w β 0 0 s p * f (install g D s p) ∂measure g D) /
    mass g D L w β 0 0 s
def Normalized (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ) : Prop :=
  ∀ F t, 0 < Z g D L w β F t ∧ ∀ m : ℕ,
    Integrable (fun p => density g D L w β F t 0 p * (1 + ‖p.1‖)^m) (measure g D)
def Response (g : Geometry) (D : Domain) (L : Law) (w : Core) (β C ε : ℝ) : Prop :=
  ∀ F, let f := freeEnergy g D L w β F
       let gap := bareTotal g D L F / size D - deriv (deriv f) 0
       ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap ≤ C * β * ε * symSq F

end Orientation.Ext

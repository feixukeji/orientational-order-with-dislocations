import Orientation.General.Distortion.Reference
import Orientation.General.SquareLower

/-! Lower positional estimate. The original reciprocal path is retained
as the shift in the face budget. The additional circulation functional
from the elastic representation is handled by the discrete site factor. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region} {K : Kernel} {C : ℝ} {v : V} {x y : T}
  {p : Edge →₀ ℤ} {s : Edge → ℝ} {h : Face → V}

def pathCoefficient (g : Geometry) (v : V) :=
  if g = .tri then v else Square.faceMap v

abbrev pathValue (p : Edge →₀ ℤ) (v : V) (z : FixedDraw g Λ) :=
  fieldObs p.support Square.bond (pathVec p v) z

lemma path_observable (g : Geometry) (Λ : Region) (p : Edge →₀ ℤ) (v : V) :
    Observable (pathValue (g := g) (Λ := Λ) p v) :=
  observable_field _ _ _ fun e _ => bond_dir_mem g e

lemma tri_path_value (p : Edge →₀ ℤ) (v : V) (z : TriDraw Λ) :
    pathValue p v z = edgeTest p.support (pathVec p v) (fill Λ 0 (toTri z)) := by
  simp only [edgeTest,tri_B,pathValue,fieldObs]

lemma path_cos (hp : Routes x y p) (hv : dualVector g v) (z : FixedDraw g Λ) :
    position g (.fixed Λ) v x y (installed g Λ z) = cos (pathValue p v z) := by
  cases g
  · have hh : position .tri (.fixed Λ) v x y (installed .tri Λ z) =
        Orientation.position v x y (fill Λ 0 (toTri z)) := by
      simp [position,Orientation.position,angle,tri_u]
    rw [hh,position_path hp (show reciprocal v from hv),tri_path_value]
    rfl
  · exact Square.position_along hp hv z

lemma path_obs (he : ∀ e, cut p.support (pathVec p (pathCoefficient g v)) e =
    s e • dir e + dual h e) (z : FixedDraw g Λ) :
    pathValue p v z = Joint.obs s h (oldDraw g Λ z) := by
  cases g
  · rw [tri_path_value]
    exact split_observable _ _ _ _ _ he _
  · exact Square.along_split he z

lemma tri_path_budget (hv : dualVector .tri v)
    (he : ∀ e, cut p.support (pathVec p v) e = s e • dir e + dual h e)
    (hs : ∀ S : Finset Edge, ∑ e ∈ S, s e ^ 2 ≤ pathLoss x y v) :
    phaseBudget Λ h (pathLoss x y v) := by
  refine Or.inl ⟨_,reciprocal_path (show reciprocal v from hv) p,fun S => ?_⟩
  have hd (e : Edge) : sq (dual h e - cut p.support (pathVec p v) e) = s e ^ 2 := by
    rw [he]
    have h₁ := dir_sq e
    simp [sq,dot] at h₁ ⊢
    linarith only [congrArg (fun t => s e ^ 2 * t) h₁]
  simp_rw [hd]
  exact hs S

def pathPrice (g : Geometry) (x y : T) (v : V) :=
  73728 * sq v * log (2 + distance g x y)

lemma tri_price (x y : T) (v : V) : pathLoss x y v ≤ pathPrice .tri x y v := by
  have hr : distance .tri x y = radius x y := by
    rw [radius,← lat_sub]
    rfl
  have hp := pathLoss_nonneg x y v
  rw [pathPrice,hr]
  unfold pathLoss at *
  linarith only [hp]

lemma square_price (x y : T) (v : V) :
    72 * pathLoss x y (Square.faceMap v) ≤ pathPrice .square x y v := by
  unfold pathPrice
  linarith only [Square.loss_bound x y v]

lemma path_resolved {α D τ : ℝ} (hr : FaceReference g α D τ) (hd : 0 < D)
    (hp : Routes x y p) (hv : dualVector g v) :
    Resolved α D τ (pathValue (g := g) (Λ := Λ) p v) (pathPrice g x y v) := by
  obtain ⟨s,h,he,hs⟩ := path_split hp (pathCoefficient g v)
  have hu := path_obs (Λ := Λ) he
  cases g
  · refine hr.resolve hd hu (tri_path_budget hv he hs) (tri_price x y v) ?_
    rw [stretchFactor,one_pow,one_mul]
    exact (hs (edges Λ)).trans (tri_price _ _ _)
  · refine hr.resolve hd hu (Square.path_budget hv he hs) (square_price x y v) ?_
    rw [stretchFactor]
    have ha : extensionCost Λ s ≤ pathLoss x y (Square.faceMap v) := hs (edges Λ)
    apply le_trans _ (square_price _ _ _)
    linarith only [ha,pathLoss_nonneg x y (Square.faceMap v)]

theorem position_lower (hk : stable g K) (hs : SymbolBound g K C) (hc : 0 < C) :
    ∃ C₀ D : ℝ, 0 < C₀ ∧ 0 < D ∧
    ∀ w₀ w, coreOK g w₀ w → let l := min 1 w₀
    ∀ β : ℝ, C₀*l⁻¹*log (2/l) ≤ β →
    ∀ Λ : Region, ∀ v, dualVector g v → ∀ x y,
      (2+distance g x y)^(-D * sq v / β) ≤
        sample g (.fixed Λ) (.quadratic K) w β 0 (position g (.fixed Λ) v x y) := by
  obtain ⟨a,t,ha,_,href⟩ := face_reference g
  obtain ⟨C₀,h₀,ht⟩ := cold_threshold hc ha (show (0:ℝ) < 5400 by norm_num) t
  refine ⟨C₀,73728 * (1+2*C),h₀,by positivity,?_⟩
  intro w₀ w hw l β hb Λ v hv x y
  obtain ⟨p,hp⟩ := routes_exist x y
  have hres := path_resolved (Λ := Λ) href (by norm_num) hp hv
  have h := hres.cosine hk hs hc hw (ht w₀ β hw.1 hb) (path_observable g Λ p v)
  have hr : 0 ≤ distance g x y := sqrt_nonneg _
  rw [rpow_def_of_pos (by positivity : 0 < 2 + distance g x y)]
  apply le_trans _ (h.trans_eq ?_)
  · unfold pathPrice
    exact le_of_eq (congrArg exp (by ring))
  · change _ = rangeAvg K w β (fun z : FixedDraw g Λ =>
      position g (.fixed Λ) v x y (installed g Λ z))
    simp_rw [path_cos hp hv]

end Orientation.Ext.Range

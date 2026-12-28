import Orientation.General.Box.Dual.Projection
import Orientation.General.Fixed

/-! Reduction to the descending subdivision. The auxiliary test on
the rising subdivision is supported only at its first triangle. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Grid

variable (G : Grid)

def firstCharge (Y : Edge → T) (f : Face) := curl (Y ∘ G.edge) f

def firstMap : (Edge → T) →+ (↥G.F → T) where
  toFun Y f := G.firstCharge Y f
  map_zero' := by funext f; simp [firstCharge,curl]
  map_add' X Y := by
    funext f
    simp only [firstCharge,curl,Function.comp_apply,Pi.add_apply]
    split <;> abel

lemma first_read (m : Bond → T) (f : Face) :
    G.firstCharge (G.readSlip m) f =
      circuit (m ∘ rep G.dom) f.1 (if f.2 then 0 else 1) := by
  have he : G.readSlip m ∘ G.edge = (m ∘ rep G.dom) ∘ Square.bond :=
    funext (G.read_edge m)
  rw [firstCharge,he,Square.curl_bond]

lemma first_complete (Y : Edge → T) (f : Face) :
    G.firstCharge Y f =
      circuit (G.completeSlip Y ∘ rep G.dom) f.1 (if f.2 then 0 else 1) := by
  have he : Y ∘ G.edge = (G.completeSlip Y ∘ rep G.dom) ∘ Square.bond := by
    funext e
    simp only [Function.comp_apply,G.complete_rep,G.complete_bond]
  rw [firstCharge,he,Square.curl_bond]

lemma complete_closed {Y : Edge → T} (hy : G.firstMap Y = 0)
    (x : T) (hx : x ∈ cells G.dom) (i : Dir) :
    circuit (G.completeSlip Y ∘ rep G.dom) x i = 0 := by
  rw [G.cells_dom] at hx
  let m := G.completeSlip Y ∘ rep G.dom
  have h (c : Bool) : G.firstCharge Y (x,c) = 0 :=
    congrFun hy ⟨(x,c),mem_product.mpr ⟨hx,mem_univ _⟩⟩
  have h₀ : circuit m x 0 = 0 := (G.first_complete Y (x,true)).symm.trans (h true)
  have h₁ : circuit m x 1 = 0 := (G.first_complete Y (x,false)).symm.trans (h false)
  have h₂ : circuit m x 2 = 0 := by
    norm_num [m,circuit,G.complete_rep]
    norm_num [completeSlip,lowTag,firstTag,secondTag]
  have h₃ : circuit m x 3 = 0 := by
    have hh := (Square.circuit_pair m x).2.trans (Square.circuit_pair m x).1.symm
    simpa only [h₀,h₁,h₂,zero_add] using hh
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

def edgeWork (g : Geometry) (U : Field) : (Edge → T) →+ ℝ where
  toFun Y := ∑ e ∈ bonds g G.dom, dot (U e) (point g (G.completeSlip Y e))
  map_zero' := by
    have hz (e) : G.completeSlip 0 e = 0 := by simp [completeSlip]
    simp [hz,dot]
  map_add' Y Z := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [G.complete_add,point_add]; simp [dot]; ring

def onFaces (v : Face → V) (f : Face) := if G.down f ∈ G.F then v (G.down f) else 0

lemma onFaces_down (v : Face → V) (f : Face) : G.onFaces v (G.down f) = G.onFaces v f := by
  simp only [onFaces,G.down_down]

lemma onFaces_out (v : Face → V) (f : Face) (hf : G.down f ∉ G.F) :
    G.onFaces v f = 0 := by simp [onFaces,hf]

lemma onFaces_in (v : Face → V) {f : Face} (hf : f ∈ G.F) :
    G.onFaces v f = v f := by simp [onFaces,G.down_id hf,hf]

lemma probe_onFaces (v : Face → V) (q : Face → T) :
    Joint.probe G.F (G.onFaces v) q = Joint.probe G.F v q := by
  exact sum_congr rfl fun f hf => congrArg (fun w => -dot w (lat (q f))) (G.onFaces_in v hf)

def Represents (g : Geometry) (U : Field) (h : Face → V) : Prop :=
  ∀ Y : Edge → T, ∃ j : ℤ, G.edgeWork g U Y =
    Joint.probe G.F h (G.firstCharge Y) + j*(2*π)

theorem face_representation {g : Geometry} {U : Field} (hu : ClosedTest g G.dom U) :
    ∃ v : Face → V, G.Represents g U (G.onFaces v) := by
  obtain ⟨v,hv⟩ := extend_probe G.F G.firstCharge G.firstMap (fun _ _ => rfl)
    (G.edgeWork g U) (fun Y hy => hu (G.completeSlip Y) (fun x hx i _ => G.complete_closed hy x hx i))
  refine ⟨v,fun Y => ?_⟩
  rw [G.probe_onFaces]
  exact hv Y

/-- Transport the covector from the physical model to the Cartesian
coordinates in `lat`. For the square this is inverse transpose. -/
def covector (g : Geometry) (u : V) := if g = .tri then u else Square.invT u

lemma covector_dot (g : Geometry) (u : V) (m : T) :
    dot (covector g u) (lat m) = dot u (point g m) := by
  cases g
  · rfl
  · have hs (v w : V) : dot v w = dot w v := by simp [dot,mul_comm]
    rw [hs,hs u]
    exact Square.invT_dot _ _

lemma covector_bound (g : Geometry) (u : V) : sq (covector g u) ≤ 2 * sq u := by
  cases g
  · change sq u ≤ 2 * sq u
    linarith [sq_nonneg' u]
  · have h : 2 * sq u - sq (Square.invT u) = 2/3 * (u.1+u.2)^2 := by
      simp only [Square.invT,sq,dot]
      linear_combination -((2*u.2-u.1)^2/9) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    change sq (Square.invT u) ≤ 2 * sq u
    linarith [sq_nonneg (u.1+u.2)]

def auxiliary (g : Geometry) (U : Field) : Face → V :=
  if g = .tri then 0 else G.onFaces fun f => if f.2 then covector g (U (riseBond f.1)) else 0

@[simp] lemma auxiliary_tri (U : Field) : G.auxiliary .tri U = 0 := rfl

lemma auxiliary_top (U : Field) {x : T} (hx : x ∈ box G.n) :
    G.auxiliary .square U (x,true) = covector .square (U (riseBond x)) :=
  G.onFaces_in (fun f => if f.2 then covector .square (U (riseBond f.1)) else 0)
    (f := (x,true)) (mem_product.mpr ⟨hx,mem_univ _⟩)

lemma auxiliary_bottom (g : Geometry) (U : Field) (x : T) :
    G.auxiliary g U (x,false) = 0 := by
  cases g <;> simp [auxiliary,onFaces,down]

lemma auxiliary_cost (g : Geometry) (U : Field) :
    (∑ f ∈ G.F, sq (G.auxiliary g U f)) ≤ 2 * ∑ e ∈ bonds g G.dom, sq (U e) := by
  cases g
  · have hh : 0 ≤ ∑ e ∈ bonds .tri G.dom, sq (U e) := sum_nonneg fun _ _ => sq_nonneg' _
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hh
  · have hs : G.high .square ⊆ bonds .square G.dom := filter_subset _ _
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (f := fun e => sq (U e)) hs
        (fun _ _ _ => sq_nonneg' _)) (by norm_num : (0:ℝ) ≤ 2))
    rw [G.high_square,sum_image rise_inj.injOn,mul_sum,F,sum_product]
    refine sum_le_sum fun x hx => ?_
    rw [Fintype.sum_bool,G.auxiliary_top U hx,G.auxiliary_bottom,sq_zero,add_zero]
    exact covector_bound _ _

lemma restore_work (g : Geometry) (U : Field) (m : Bond → T) :
    (∑ e ∈ bonds g G.dom, dot (U e) (point g (m e))) =
      G.edgeWork g U (G.readSlip m) +
      ∑ f ∈ G.F, -dot (G.auxiliary g U f)
        (lat (circuit (m ∘ rep G.dom) f.1 (if f.2 then 2 else 3))) := by
  change _ = (∑ e ∈ bonds g G.dom, dot (U e) (point g (G.completeSlip (G.readSlip m) e))) + _
  rw [G.partition,G.partition,add_assoc]
  congr 1
  · exact sum_congr rfl fun e he => by rw [G.read_low m he]
  cases g
  · simp [G.high_tri,dot]
  · rw [G.high_square,sum_image rise_inj.injOn,sum_image rise_inj.injOn,F,sum_product,
      ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [Fintype.sum_bool,G.read_high m x hx,G.auxiliary_top U hx,G.auxiliary_bottom,
      covector_dot,point_add]
    simp [dot]; ring

theorem Represents.formula {G : Grid} {g : Geometry} {U : Field} {h : Face → V}
    (hh : G.Represents g U h) (m : Bond → T) :
    ∃ j : ℤ, (∑ e ∈ bonds g G.dom, dot (U e) (point g (m e))) =
      Joint.probe G.F h (fun f => circuit (m ∘ rep G.dom) f.1 (if f.2 then 0 else 1)) +
      (∑ f ∈ G.F, -dot (G.auxiliary g U f)
        (lat (circuit (m ∘ rep G.dom) f.1 (if f.2 then 2 else 3)))) + j*(2*π) := by
  obtain ⟨j,hj⟩ := hh (G.readSlip m)
  refine ⟨j,?_⟩
  rw [G.restore_work,hj,funext (G.first_read m)]
  ring

end Orientation.Ext.Grid

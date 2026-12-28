import Orientation.Square.Gibbs.Rotation
import Orientation.Square.Gibbs.Draw

/-! Rotating the exterior adds a fixed slip correction. A gauge translation
on the interior then returns all updated vertices to the half-open cell. -/
noncomputable section
open MeasureTheory Real Filter
namespace Orientation.Ext.Square.Gibbs

variable {Λ : Region}

def reduceShift (p : FixedDraw Λ) : Moves Λ :=
  fun i => (-⌊(p.2 i).1⌋,-⌊(p.2 i).2⌋)

def reduceCell (p : FixedDraw Λ) := gauge .square Λ (reduceShift p) + p

lemma gauge_iff (p : FixedDraw Λ) (m : Moves Λ) :
    gauge .square Λ m + p ∈ domain .square Λ ↔ m = reduceShift p := by
  change (True ∧ ∀ i, ((m i).1 + (p.2 i).1 : ℝ) ∈ Set.Ico (0:ℝ) 1 ∧
      ((m i).2 + (p.2 i).2 : ℝ) ∈ Set.Ico (0:ℝ) 1) ↔ _
  simp only [true_and,← Int.floor_eq_zero_iff,Int.floor_intCast_add,add_eq_zero_iff_eq_neg,
    funext_iff,Prod.ext_iff,reduceShift]

lemma reduce_mem (p : FixedDraw Λ) : reduceCell p ∈ domain .square Λ :=
  (gauge_iff p _).mpr rfl

lemma reduce_eq (p : FixedDraw Λ) (hp : p.2 ∈ cell Λ) : reduceCell p = p := by
  have h : 0 = reduceShift p := (gauge_iff p 0).mp (by
    rw [map_zero,zero_add]; exact ⟨Set.mem_univ _,hp⟩)
  rw [reduceCell,← h,map_zero,zero_add]

lemma reduce_gauge (p : FixedDraw Λ) (m : Moves Λ) :
    reduceCell (gauge .square Λ m + p) = reduceCell p := by
  have h := reduce_mem (gauge .square Λ m + p)
  unfold reduceCell at h ⊢
  rw [← add_assoc,← map_add] at h ⊢
  rw [show reduceShift (gauge .square Λ m+p) + m = reduceShift p from (gauge_iff p _).mp h]

def outside (Λ : Region) (t : ℝ) (s : Config) (x : T) :=
  if x ∈ Λ then (0:T) else wind t s x

def turn (Λ : Region) (t : ℝ) (s : Config) : FixedDraw Λ :=
  (fun e => -inc (outside Λ t s) e.val,fun i => rotDisp t i.val)

lemma wind_fill (t : ℝ) (s : Config) (p : FixedDraw Λ) (x : T) :
    wind t (fill Λ s p) x = outside Λ t s x -
      zeroExtend (reduceShift (turn Λ t s + p)) x := by
  by_cases h : x ∈ Λ
  · simp [outside,wind,zeroExtend,h,fill,reduceShift,turn,add_comm,mobile]
    constructor <;> rfl
  · simp [outside,wind,zeroExtend,h,fill,mobile]

lemma turn_fill (t : ℝ) (s : Config) (p : FixedDraw Λ) :
    fill Λ (Ext.rotate .square t s) (reduceCell (turn Λ t s + p)) =
      Ext.rotate .square t (fill Λ s p) := by
  apply Prod.ext
  · funext x
    rw [rotate_vertex,wind_fill]
    by_cases h : x ∈ Λ
    · let m := reduceShift (turn Λ t s + p)
      simp only [fill,h,↓reduceDIte,outside,zeroExtend,mobile]
      change point .square (m ⟨x,h⟩) + (rotDisp t x + p.2 ⟨x,h⟩) =
        p.2 ⟨x,h⟩ + rotDisp t x - point .square (0 - m ⟨x,h⟩)
      rw [point_sub,point_zero]
      abel
    · simp [fill,h,rotate_vertex,outside,zeroExtend,mobile]
  · funext e
    rw [rotate_slip,Pi.sub_apply]
    by_cases h : e ∈ active Λ
    · simp only [fill,h,↓reduceDIte,reduceCell,Prod.fst_add,Pi.add_apply]
      simp only [gauge,turn,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      change inc (zeroExtend (reduceShift (turn Λ t s + p))) e +
        (-inc (outside Λ t s) e + p.1 ⟨e,h⟩) =
        p.1 ⟨e,h⟩ - inc (wind t (fill Λ s p)) e
      rw [inc,inc,inc,wind_fill,wind_fill]
      abel
    · have hh := mt (bond_mem_iff Λ e).mpr h
      rw [not_or] at hh
      simp [fill,h,rotate_slip,inc,wind,hh]

lemma turn_integral (Λ : Region) (ν : Dir → ℝ) (w : Core) (β t : ℝ)
    (s : Config) (g : Config → ℝ) :
    (∫ p, dens Λ ν w β (Ext.rotate .square t s) p *
        g (fill Λ (Ext.rotate .square t s) p) ∂ref Λ) =
    ∫ p, dens Λ ν w β s p * g (Ext.rotate .square t (fill Λ s p)) ∂ref Λ := by
  let f := fun p : FixedDraw Λ =>
    weightAt Λ ν w β (fill Λ (Ext.rotate .square t s) (reduceCell p)) *
      g (fill Λ (Ext.rotate .square t s) (reduceCell p))
  have hi : Invariant (gauge .square Λ).range f := by
    rintro _ ⟨m,rfl⟩ p
    simp only [f,reduce_gauge]
  calc
    _ = ∫ p, f p ∂ref Λ := by
      apply integral_congr_ae
      filter_upwards [ae_cell Λ] with p hp
      unfold f
      rw [reduce_eq p hp]
      rfl
    _ = ∫ p, f (turn Λ t s + p) ∂ref Λ := (Ext.translation f hi _).1.symm
    _ = _ := by simp only [f,turn_fill,weight_rotate,dens_eq]

theorem kernel_rotate (Λ : Region) (ν : Dir → ℝ) (w : Core) (β t : ℝ)
    (s : Config) (g : Config → ℝ) :
    sample .square (.fixed Λ) (.springs ν) w β (Ext.rotate .square t s) g =
      sample .square (.fixed Λ) (.springs ν) w β s (g ∘ Ext.rotate .square t) := by
  change kernel Λ ν w β (Ext.rotate .square t s) g = kernel Λ ν w β s _
  have hm : massAt Λ ν w β (Ext.rotate .square t s) = massAt Λ ν w β s := by
    have h := turn_integral Λ ν w β t s (fun _ => 1)
    simp only [mul_one] at h
    exact h
  rw [kernel_eq,kernel_eq,turn_integral,hm]
  rfl

theorem dlr_rotate {ν : Dir → ℝ} {w₀ β : ℝ} {w : Core} {μ : Measure Config}
    (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    (H : DLR .square (.springs ν) w β μ) (t : ℝ) :
    DLR .square (.springs ν) w β (μ.map (Ext.rotate .square t)) := by
  have := H.1
  have hm := measurable_rotate t
  have : IsProbabilityMeasure (μ.map (Ext.rotate .square t)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr H.1
  apply dlr_of_weak hν hw hb
  intro Λ hΛ g hg R hR
  rw [integral_map hm.aemeasurable (meas_kernel Λ ν w β hg.measurable).aestronglyMeasurable,
    integral_map hm.aemeasurable hg.aestronglyMeasurable]
  simp only [kernel_rotate]
  exact ((H.2.2 Λ hΛ).2 _ (hg.measurable.comp hm) ⟨R,fun s => hR _⟩).2

end Orientation.Ext.Square.Gibbs

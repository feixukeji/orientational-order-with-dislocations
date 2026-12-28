import Orientation.General.Gibbs.Rotation
import Orientation.General.Gibbs.Draw

/-! Rotating the exterior adds a fixed slip correction. A gauge translation
on the interior then returns all updated vertices to the half-open cell. -/
noncomputable section
open MeasureTheory Real Filter
namespace Orientation.Ext.Range.Gibbs

variable {g : Geometry}

variable {Λ : Region}

def reduceShift (p : FixedDraw g Λ) : Moves Λ :=
  fun i => (-⌊(p.2 i).1⌋,-⌊(p.2 i).2⌋)

def reduceCell (p : FixedDraw g Λ) := gauge g Λ (reduceShift p) + p

lemma gauge_iff (p : FixedDraw g Λ) (m : Moves Λ) :
    gauge g Λ m + p ∈ domain g Λ ↔ m = reduceShift p := by
  change (True ∧ ∀ i, ((m i).1 + (p.2 i).1 : ℝ) ∈ Set.Ico (0:ℝ) 1 ∧
      ((m i).2 + (p.2 i).2 : ℝ) ∈ Set.Ico (0:ℝ) 1) ↔ _
  simp only [true_and,← Int.floor_eq_zero_iff,Int.floor_intCast_add,add_eq_zero_iff_eq_neg,
    funext_iff,Prod.ext_iff,reduceShift]

lemma reduce_mem (p : FixedDraw g Λ) : reduceCell p ∈ domain g Λ :=
  (gauge_iff p _).mpr rfl

lemma reduce_eq (p : FixedDraw g Λ) (hp : p.2 ∈ cell Λ) : reduceCell p = p := by
  have h : 0 = reduceShift p := (gauge_iff p 0).mp (by
    rw [map_zero,zero_add]; exact ⟨Set.mem_univ _,hp⟩)
  rw [reduceCell,← h,map_zero,zero_add]

lemma reduce_gauge (p : FixedDraw g Λ) (m : Moves Λ) :
    reduceCell (gauge g Λ m + p) = reduceCell p := by
  have h := reduce_mem (gauge g Λ m + p)
  unfold reduceCell at h ⊢
  rw [← add_assoc,← map_add] at h ⊢
  rw [show reduceShift (gauge g Λ m+p) + m = reduceShift p from (gauge_iff p _).mp h]

def outside (g : Geometry) (Λ : Region) (t : ℝ) (s : Config) (x : T) :=
  if x ∈ Λ then (0:T) else wind g t s x

def turn (g : Geometry) (Λ : Region) (t : ℝ) (s : Config) : FixedDraw g Λ :=
  (fun e => -inc (outside g Λ t s) e.val,fun i => rotDisp g t i.val)

lemma wind_fill (t : ℝ) (s : Config) (p : FixedDraw g Λ) (x : T) :
    wind g t (fill g Λ s p) x = outside g Λ t s x -
      zeroExtend (reduceShift (turn g Λ t s + p)) x := by
  by_cases h : x ∈ Λ
  · simp [outside,wind,zeroExtend,h,fill,reduceShift,turn,add_comm,mobile]
    constructor <;> rfl
  · simp [outside,wind,zeroExtend,h,fill,mobile]

lemma turn_fill (t : ℝ) (s : Config) (p : FixedDraw g Λ) :
    fill g Λ (Ext.rotate g t s) (reduceCell (turn g Λ t s + p)) =
      Ext.rotate g t (fill g Λ s p) := by
  apply Prod.ext
  · funext x
    rw [rotate_vertex,wind_fill]
    by_cases h : x ∈ Λ
    · let m := reduceShift (turn g Λ t s + p)
      simp only [fill,h,↓reduceDIte,outside,zeroExtend,mobile]
      change Periodic.embed (m ⟨x,h⟩) + (rotDisp g t x + p.2 ⟨x,h⟩) =
        p.2 ⟨x,h⟩ + rotDisp g t x - Periodic.embed (0 - m ⟨x,h⟩)
      rw [map_sub,map_zero]
      abel
    · simp [fill,h,rotate_vertex,outside,zeroExtend,mobile]
  · funext e
    rw [rotate_slip]
    by_cases h : e ∈ active g Λ
    · have hi : e.2 ∈ dirs g := bond_dir h
      simp only [fill,h,hi,↓reduceIte,↓reduceDIte,reduceCell,Prod.fst_add,Pi.add_apply]
      simp only [gauge,turn,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      change inc (zeroExtend (reduceShift (turn g Λ t s + p))) e +
        (-inc (outside g Λ t s) e + p.1 ⟨e,h⟩) =
        p.1 ⟨e,h⟩ - inc (wind g t (fill g Λ s p)) e
      rw [inc,inc,inc,wind_fill,wind_fill]
      abel
    · by_cases hi : e.2 ∈ dirs g
      · have hh : e.1 ∉ Λ ∧ e.1 + step e.2 ∉ Λ :=
          not_or.mp fun he => h ((bond_mem _).mpr ⟨hi,he⟩)
        simp [fill,h,rotate_slip,inc,wind,hh]
      · simp [fill,h,rotate_slip,hi]

variable {K : Kernel}

lemma turn_integral (Λ : Region) (hk : stable g K) (w : Core) (β t : ℝ)
    (s : Config) (φ : Config → ℝ) :
    (∫ p, dens g Λ K w β (Ext.rotate g t s) p *
        φ (fill g Λ (Ext.rotate g t s) p) ∂ref g Λ) =
    rotationFactor g Λ K β t s *
      ∫ p, dens g Λ K w β s p * φ (Ext.rotate g t (fill g Λ s p)) ∂ref g Λ := by
  let f := fun p : FixedDraw g Λ =>
    weightAt g Λ K w β (fill g Λ (Ext.rotate g t s) (reduceCell p)) *
      φ (fill g Λ (Ext.rotate g t s) (reduceCell p))
  have hi : Invariant (gauge g Λ).range f := by
    rintro _ ⟨m,rfl⟩ p
    simp only [f,reduce_gauge]
  calc
    _ = ∫ p, f p ∂ref g Λ := by
      apply integral_congr_ae
      filter_upwards [ae_cell g Λ] with p hp
      unfold f
      rw [reduce_eq p hp]
      rfl
    _ = ∫ p, f (turn g Λ t s + p) ∂ref g Λ := (Ext.translation f hi _).1.symm
    _ = _ := by simp only [f,turn_fill,weight_rotate hk,mul_assoc,integral_const_mul]

lemma mass_rotate (Λ : Region) (hk : stable g K) (w : Core) (β t : ℝ) (s : Config) :
    massAt g Λ K w β (Ext.rotate g t s) =
      rotationFactor g Λ K β t s * massAt g Λ K w β s := by
  have h := turn_integral Λ hk w β t s (fun _ => 1)
  simp only [mul_one] at h
  exact h

theorem kernel_rotate (Λ : Region) (hk : stable g K) (w : Core) (β t : ℝ)
    (s : Config) (φ : Config → ℝ) :
    sample g (.fixed Λ) (.quadratic K) w β (Ext.rotate g t s) φ =
      sample g (.fixed Λ) (.quadratic K) w β s (φ ∘ Ext.rotate g t) := by
  change kernel g Λ K w β (Ext.rotate g t s) φ = kernel g Λ K w β s _
  have hf : rotationFactor g Λ K β t s ≠ 0 := (exp_pos _).ne'
  rw [kernel_eq,kernel_eq,turn_integral Λ hk,mass_rotate Λ hk,mul_div_mul_left _ _ hf]
  rfl

theorem dlr_rotate {w₀ β : ℝ} {w : Core} {μ : Measure Config}
    (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (H : DLR g (.quadratic K) w β μ) (t : ℝ) :
    DLR g (.quadratic K) w β (μ.map (Ext.rotate g t)) := by
  have := H.1
  have hm := measurable_rotate g t
  have : IsProbabilityMeasure (μ.map (Ext.rotate g t)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr H.1
  apply dlr_of_weak hk hw hb
  · intro Λ hΛ φ hφ R hR
    rw [integral_map hm.aemeasurable (meas_kernel (g := g) Λ K w β hφ.measurable).aestronglyMeasurable,
      integral_map hm.aemeasurable hφ.aestronglyMeasurable]
    simp only [kernel_rotate Λ hk]
    exact ((H.2.2 Λ hΛ).2 _ (hφ.measurable.comp hm) ⟨R,fun s => hR _⟩).2
  · apply dummy_ae
    intro e he
    rw [integral_map hm.aemeasurable (dummy_cont e).measurable.aestronglyMeasurable]
    simp [dummyTest,rotate_dummy g t _ _ he]

end Orientation.Ext.Range.Gibbs

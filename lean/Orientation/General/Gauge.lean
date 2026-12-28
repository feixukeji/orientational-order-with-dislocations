import Orientation.General.Fixed
import Orientation.Gauge

/-! Vertex gauge for either fixed-exterior geometry. -/
noncomputable section
open MeasureTheory
namespace Orientation.Ext
abbrev FixedDraw (g : Geometry) (Λ : Region) := Draw g (.fixed Λ)
abbrev Moves (Λ : Region) := SiteShift (mobile (.fixed Λ))
abbrev ambient (g : Geometry) (Λ : Region) : Measure (FixedDraw g Λ) :=
  Measure.count.prod volume
def domain (g : Geometry) (Λ : Region) : Set (FixedDraw g Λ) :=
  Set.univ ×ˢ cell (mobile (.fixed Λ))

def gauge (g : Geometry) (Λ : Region) : Moves Λ →+ FixedDraw g Λ where
  toFun m := (fun e => inc (zeroExtend m) e,fun x => ((m x).1,(m x).2))
  map_zero' := by ext <;> simp [inc,zeroExtend]
  map_add' m n := by
    have h (x : T) : zeroExtend (m+n) x = zeroExtend m x + zeroExtend n x := by
      unfold zeroExtend
      split <;> simp
    apply Prod.ext
    · funext e
      simp [inc,h]
      abel
    · funext i
      simp

abbrev installed (g : Geometry) (Λ : Region) := install g (.fixed Λ) 0
abbrev field (g : Geometry) (Λ : Region) (p : FixedDraw g Λ) := raw g (installed g Λ p)
variable {g : Geometry} {Λ : Region}

lemma field_sub (p q : FixedDraw g Λ) : field g Λ (p-q) = field g Λ p - field g Λ q := by
  have hu (x : T) : phys g ((installed g Λ (p-q)).1 x) =
      phys g ((installed g Λ p).1 x) - phys g ((installed g Λ q).1 x) := by
    simp only [installed,install]
    split <;> cases g <;> ext <;> simp [phys,cart] <;> ring
  have hm (e : Bond) : (installed g Λ (p-q)).2 e =
      (installed g Λ p).2 e - (installed g Λ q).2 e := by
    simp only [installed,install]
    split <;> simp
  funext e
  simp only [field,raw,inc,hu,hm,point_sub,Pi.sub_apply]
  abel

lemma field_add (p q : FixedDraw g Λ) : field g Λ (p+q) = field g Λ p + field g Λ q := by
  have h := field_sub (p+q) q
  rw [add_sub_cancel_right] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

lemma field_neg (p : FixedDraw g Λ) : field g Λ (-p) = -field g Λ p := by
  have h := field_sub p p
  rw [sub_self,sub_self] at h
  simpa [h] using field_sub 0 p

lemma gauge_vertex (m : Moves Λ) (p : FixedDraw g Λ) (x : T) :
    phys g ((installed g Λ (gauge g Λ m + p)).1 x) =
    point g (zeroExtend m x) + phys g ((installed g Λ p).1 x) := by
  by_cases h : x ∈ mobile (.fixed Λ)
  · cases g <;> ext <;>
      simp [installed,install,gauge,zeroExtend,reduce,h,point,phys,cart] <;> ring
  · simp [installed,install,zeroExtend,reduce,h]

lemma gauge_slip (m : Moves Λ) (p : FixedDraw g Λ) (e : Bond) (he : e.2 ∈ dirs g) :
    (installed g Λ (gauge g Λ m + p)).2 e =
      inc (zeroExtend m) e + (installed g Λ p).2 e := by
  have hr : rep (.fixed Λ) e = e := rfl
  by_cases h : e ∈ bonds g (.fixed Λ)
  · simp [installed,install,hr,h,gauge]
  · have hx := h
    rw [bond_mem, and_iff_right he,not_or] at hx
    simp [installed,install,hr,h,inc,zeroExtend,mobile,hx]

lemma field_gauge (m : Moves Λ) (p : FixedDraw g Λ) (e : Bond) (he : e.2 ∈ dirs g) :
    field g Λ (gauge g Λ m + p) e = field g Λ p e := by
  simp only [field,raw,gauge_slip m p e he,inc,gauge_vertex,point_add,point_sub]
  abel

lemma fixed_restrict (g : Geometry) (Λ : Region) :
    measure g (.fixed Λ) = (ambient g Λ).restrict (domain g Λ) := by
  rw [fixed_measure,domain,ambient,← Measure.prod_restrict,Measure.restrict_univ]

theorem fundamental (g : Geometry) (Λ : Region) :
    IsAddFundamentalDomain (gauge g Λ).range (domain g Λ) (ambient g Λ) := by
  apply IsAddFundamentalDomain.mk'
    ((MeasurableSet.univ.prod (cell_measurable _)).nullMeasurableSet)
  intro p
  let k : Moves Λ := fun i => (-⌊(p.2 i).1⌋,-⌊(p.2 i).2⌋)
  have he (m : Moves Λ) : gauge g Λ m + p ∈ domain g Λ ↔ m = k := by
    change (True ∧ ∀ i, ((m i).1 + (p.2 i).1 : ℝ) ∈ Set.Ico (0:ℝ) 1 ∧
        ((m i).2 + (p.2 i).2 : ℝ) ∈ Set.Ico (0:ℝ) 1) ↔ _
    simp only [k,true_and,← Int.floor_eq_zero_iff,Int.floor_intCast_add,add_eq_zero_iff_eq_neg,
      funext_iff,Prod.ext_iff]
  refine ⟨(gauge g Λ).rangeRestrict k,(he k).mpr rfl,?_⟩
  rintro ⟨v,hv⟩ h
  obtain ⟨m,rfl⟩ := AddMonoidHom.mem_range.mp hv
  exact Subtype.ext (congrArg (gauge g Λ) ((he m).mp h))

private instance fixed_add (g : Geometry) (Λ : Region) : MeasurableAdd (FixedDraw g Λ) :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩
private instance fixed_left (g : Geometry) (Λ : Region) : (ambient g Λ).IsAddLeftInvariant := by
  unfold ambient
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  apply Measure.prod.instIsAddLeftInvariant

theorem translation (f : FixedDraw g Λ → ℝ) (hf : ∀ v ∈ (gauge g Λ).range, ∀ p, f (v+p) = f p)
    (v : FixedDraw g Λ) :
    ((∫ p, f (v+p) ∂measure g (.fixed Λ)) = ∫ p, f p ∂measure g (.fixed Λ)) ∧
    (Integrable f (measure g (.fixed Λ)) →
      Integrable (fun p => f (v+p)) (measure g (.fixed Λ))) := by
  let _ : Countable (gauge g Λ).range := Set.countable_range (gauge g Λ)
  have h := fundamental g Λ
  have h' := h.vadd_of_comm v
  have hi (m : (gauge g Λ).range) (p : FixedDraw g Λ) : f (m +ᵥ p) = f p := hf _ m.property p
  rw [fixed_restrict]
  constructor
  · rw [h.setIntegral_eq h' hi]
    exact ((measurePreserving_add_left (ambient g Λ) v).setIntegral_image_emb
      (measurableEmbedding_addLeft v) f (domain g Λ)).symm
  intro hn
  have ht := (h.integrableOn_iff h' hi).mp hn
  have hp := ((measurePreserving_add_left (ambient g Λ) v).integrableOn_comp_preimage
    (measurableEmbedding_addLeft v) (s := (fun p => v+p) '' domain g Λ) (f := f)).mpr ht
  rw [Set.preimage_image_eq _ (add_right_injective v)] at hp
  exact hp

end Orientation.Ext

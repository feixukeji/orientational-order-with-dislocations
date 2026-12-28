import Orientation.General.KernelTests
import Orientation.Square.Factor

/-! Change of tail convention for the three-direction spring reference. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Range

variable {Λ : Region} {w : Core} {w₀ β : ℝ}

abbrev TriDraw (Λ : Region) := FixedDraw .tri Λ
def toTri (p : TriDraw Λ) : Sample Λ :=
  (fun e => (installed .tri Λ p).2 (Square.bond e),p.2)

lemma tri_active (Λ : Region) (e : Edge) : Square.bond e ∈ bonds .tri (.fixed Λ) ↔ e ∈ edges Λ := by
  rw [bond_mem,Square.bond_head,edge_mem_iff]
  have hm : (Square.bond e).2 ∈ dirs .tri := by
    obtain ⟨x,i⟩ := e
    fin_cases i <;> simp [dirs]
  exact and_iff_right hm

lemma tri_image (Λ : Region) : (edges Λ).image Square.bond = bonds .tri (.fixed Λ) := by
  ext e
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (tri_active _ _).mpr he
  · rintro h
    obtain ⟨x,i⟩ := e
    have hi := (bond_mem _).mp h |>.1
    obtain ⟨e,he⟩ : ∃ e, Square.bond e = (x,i) := by
      fin_cases i
      · exact ⟨(x,0),rfl⟩
      · exact ⟨(x,1),rfl⟩
      · exact ⟨(x-a,2),by simp⟩
      · simp [dirs] at hi
    exact mem_image.mpr ⟨e,(tri_active _ _).mp (by rw [he]; exact h),he⟩

lemma tri_slip (p : TriDraw Λ) (e : Edge) :
    (fill Λ 0 (toTri p)).2 e = (installed .tri Λ p).2 (Square.bond e) := by
  by_cases he : e ∈ edges Λ
  · simp [fill,he,toTri]
  · have hh := mt (tri_active Λ e).mp he
    simp [fill,he,installed,install,show rep (.fixed Λ) (Square.bond e) = Square.bond e from rfl,hh]

lemma toTri_sub (p q : TriDraw Λ) : toTri (p-q) = toTri p - toTri q := by
  apply Prod.ext
  · funext e
    simp only [toTri,installed,install,Prod.fst_sub,Pi.sub_apply]
    split <;> simp
  · rfl

lemma tri_charge (p : TriDraw Λ) (f : Face) :
    Joint.charge (toTri p) f =
    circuit (installed .tri Λ p).2 f.1 (if f.2 then 0 else 1) := by
  rw [← Square.curl_bond]
  simp only [Joint.charge,q,curl,tri_slip,Function.comp_apply]

lemma tri_u (p : TriDraw Λ) (x : T) :
    u (fill Λ 0 (toTri p)) x = phys .tri ((installed .tri Λ p).1 x) := by
  by_cases hx : x ∈ Λ <;> simp [u,fill,toTri,installed,install,phys,mobile,reduce,hx]

lemma tri_B (p : TriDraw Λ) (e : Edge) :
    B (fill Λ 0 (toTri p)) e = field .tri Λ p (Square.bond e) := by
  rw [B,tri_slip,Orientation.d,tri_u,tri_u,field,raw,inc,Square.bond_head]
  rfl

lemma tri_core (hw : coreOK .tri w₀ w) (p : TriDraw Λ) :
    cores Λ w (fill Λ 0 (toTri p)) = coreCost .tri (.fixed Λ) w (installed .tri Λ p) := by
  have he : cores Λ w (fill Λ 0 (toTri p)) =
      ∑ f ∈ Square.panel Λ, w (Joint.charge (toTri p) f) :=
    sum_subset (Square.faces_subset_panel Λ) fun f _ hf => by
      exact (congrArg w (Joint.charge_outside (toTri p) _ hf)).trans hw.2.1
  rw [he,Square.panel,sum_product,coreCost]
  exact sum_congr rfl fun x _ => by simp [tri_charge,triangles]

lemma tri_elastic (p : TriDraw Λ) :
    elastic Λ 0 0 (fill Λ 0 (toTri p)) =
      localElastic .tri (.fixed Λ) (referenceLaw .tri) (field .tri Λ p) := by
  rw [referenceLaw,localElastic,← tri_image,sum_image Square.bond_injective.injOn]
  simp only [elastic,zero_mul,add_zero]
  congr 1
  apply sum_congr rfl
  intro e _
  have he : vector .tri (Square.bond e).2 = dir e := Square.dir_bond e
  rw [P,tri_B,projection,coefficients,he,dir_sq]
  simp

theorem tri_density (hw : coreOK .tri w₀ w) (p : TriDraw Λ) :
    density .tri (.fixed Λ) (referenceLaw .tri) w β 0 0 0 p =
    Joint.elasticFactor β (toTri p) * ∏ f ∈ faces Λ, atom w β (Joint.charge (toTri p) f) := by
  have h := weight_factor Λ w β (fill Λ 0 (toTri p))
  change _ = exp (-β * elastic Λ 0 0 (fill Λ 0 (toTri p))) *
    ∏ f ∈ faces Λ, atom w β (q (fill Λ 0 (toTri p)) f)
  rw [← h,weight,tri_core hw,tri_elastic]
  change boltzmann .tri (.fixed Λ) (referenceLaw .tri) w β 0 0 (installed .tri Λ p) = _
  simp [boltzmann,fixed_distortion,field]

end Orientation.Ext.Range

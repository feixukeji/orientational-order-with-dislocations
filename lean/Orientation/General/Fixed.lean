import Orientation.General.Weights
import Orientation.Coercivity

/-! Fixed exterior: an incident bond has both adjacent cells in the finite
cell set. This applies to regions with holes and to single vertices. -/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Orientation.Ext

variable {g : Geometry} {Λ : Region}

lemma bond_mem (e : Bond) :
    e ∈ bonds g (.fixed Λ) ↔ e.2 ∈ dirs g ∧ (e.1 ∈ Λ ∨ e.1 + step e.2 ∈ Λ) := by
  rcases e with ⟨x,i⟩
  simp only [bonds,starAt,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq,eq_sub_iff_add_eq]
  constructor
  · rintro ⟨y,hy,j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨hj,Or.inl hy⟩
    · exact ⟨hj,Or.inr hy⟩
  · rintro ⟨hi,h|h⟩
    · exact ⟨_,h,i,hi,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,h,i,hi,Or.inr ⟨rfl,rfl⟩⟩

lemma cell_mem (x : T) :
    x ∈ cells (.fixed Λ) ↔ x ∈ Λ ∨ x+a ∈ Λ ∨ x+b ∈ Λ ∨ x+b+a ∈ Λ := by
  simp [cells,eq_sub_iff_add_eq,-Prod.exists,and_or_left,exists_or]

lemma circuit_outside {M : Type} [AddCommGroup M] (X : Bond → M)
    (hx : ∀ e, e ∉ bonds g (.fixed Λ) → X e = 0)
    (x : T) (h : x ∉ cells (.fixed Λ)) (i : Dir) : circuit X x i = 0 := by
  rw [cell_mem] at h
  simp only [not_or] at h
  have h₀ : X (x,0) = 0 := hx _ (by simp [bond_mem,step,h])
  have h₁ : X (x,1) = 0 := hx _ (by simp [bond_mem,step,h])
  have h₂ : X (x+a,2) = 0 := hx _ (by
    simp [bond_mem,step,h,show x+a+(b-a) = x+b by abel])
  have h₃ : X (x,3) = 0 := hx _ (by
    simp [bond_mem,step,h,show x+(a+b) = x+b+a by abel])
  have h₄ : X (x+a,1) = 0 := hx _ (by simp [bond_mem,step,h,add_right_comm x a b])
  have h₅ : X (x+b,0) = 0 := hx _ (by simp [bond_mem,step,h])
  simp [circuit,h₀,h₁,h₂,h₃,h₄,h₅]

lemma circuit_inc {M : Type} [AddCommGroup M] (u : T → M) (x : T) (i : Dir) :
    circuit (inc u) x i = 0 := by
  simp [circuit,inc,step,show x+a+(b-a) = x+b by abel,add_right_comm x a b,← add_assoc]

lemma circuit_sub {M : Type} [AddCommGroup M] (X Y : Bond → M) (x : T) (i : Dir) :
    circuit (X-Y) x i = circuit X x i - circuit Y x i := by
  simp only [circuit,Pi.sub_apply]; split_ifs <;> abel

lemma circuit_smul (X : Field) (t : ℝ) (x : T) (i : Dir) :
    circuit (t • X) x i = t • circuit X x i := by
  simp only [circuit,Pi.smul_apply]; split_ifs <;> simp [smul_add,smul_sub]

@[simp] lemma point_zero (g : Geometry) : point g 0 = 0 := by
  cases g <;> simp [point,phys,cart]
lemma point_sub (g : Geometry) (x y : T) : point g (x-y) = point g x - point g y := by
  cases g
  · exact lat_sub x y
  · simp [point,phys]
lemma point_add (g : Geometry) (x y : T) : point g (x+y) = point g x + point g y := by
  cases g
  · exact lat_add x y
  · simp [point,phys]

lemma circuit_raw (g : Geometry) (s : Config) (x : T) (i : Dir) :
    circuit (raw g s) x i = -point g (circuit s.2 x i) := by
  change circuit (inc (fun y => phys g (s.1 y)) - fun e => point g (s.2 e)) x i = _
  rw [circuit_sub,circuit_inc,zero_sub]
  simp only [circuit]; split_ifs <;> rw [point_sub] <;> simp [point_add,point_sub]

lemma fixed_distortion (g : Geometry) (Λ : Region) (s : Config) :
    distortion g (.fixed Λ) s = raw g s := by
  funext e
  simp [distortion,angle]

lemma fixed_measure (g : Geometry) (Λ : Region) :
    measure g (.fixed Λ) = Measure.count.prod (volume.restrict (cell (mobile (.fixed Λ)))) := by
  have he : window g (.fixed Λ) = Set.univ := by ext; simp [window,angle]
  rw [measure,he,Measure.restrict_univ]

abbrev ArrayAt (g : Geometry) (Λ : Region) := ↥(bonds g (.fixed Λ)) → V
def embed {g : Geometry} {Λ : Region} (X : ArrayAt g Λ) (e : Bond) :=
  if h : e ∈ bonds g (.fixed Λ) then phys g (X ⟨e,h⟩) else 0
def liftSlip (m : Slips g (.fixed Λ)) : ArrayAt g Λ :=
  fun i => ((m i).1,(m i).2)

lemma liftSlip_norm (m : Slips g (.fixed Λ)) : ‖liftSlip m‖ = ‖m‖ := by
  have hh (i) : ‖liftSlip m i‖ = ‖m i‖ := by simp [liftSlip,Prod.norm_def,Int.norm_eq_abs]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (hh i).le.trans (norm_le_pi_norm _ i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (hh i).ge.trans (norm_le_pi_norm _ i)

lemma embed_slip (s : Config) (p : Draw g (.fixed Λ)) :
    embed (liftSlip p.1) = raw g (install g (.fixed Λ) s (0,p.2)) -
      raw g (install g (.fixed Λ) s p) := by
  funext e
  have hr : rep (.fixed Λ) e = e := rfl
  by_cases h : e ∈ bonds g (.fixed Λ)
  · simp [raw,install,hr,h,embed,liftSlip,point_zero]
    rfl
  · simp [raw,install,hr,h,embed]

lemma embed_cont (g : Geometry) (Λ : Region) (e : Bond) :
    Continuous fun X : ArrayAt g Λ => embed X e := by
  unfold embed
  split
  · exact (phys_cont g).comp (continuous_apply _)
  · exact continuous_const

lemma embed_smul (X : ArrayAt g Λ) (t : ℝ) : embed (t • X) = t • embed X := by
  funext e
  by_cases h : e ∈ bonds g (.fixed Λ)
  · cases g <;> ext <;> simp [embed,h,phys,cart] <;> ring
  · simp [embed,h]

lemma embed_eq_zero (X : ArrayAt g Λ) (h : embed X = 0) : X = 0 := by
  funext i
  have hi : phys g (X i) = 0 := by simpa [embed,i.property] using congrFun h i.val
  cases g
  · exact cart_eq_zero hi
  · exact hi

end Orientation.Ext

import Orientation.Periodic.Reflection
import Orientation.Square.Strain
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The three real winding coordinates. The deleted entry of the first
column is the unit pivot of the primitive skew winding, so the remaining
three *integer* coordinates parameterize all integral extensions. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Periodic

abbrev Modes := Fin 3 → ℝ
abbrev Indices := Fin 3 → ℤ
abbrev asReal (m : Indices) : Modes := fun i => (m i : ℝ)

def column (g : Geometry) (x : Modes) : V × V :=
  (physical g (if g = .tri then (0,x 0) else (x 0,0)),physical g (x 1,x 2))

def integerPair (g : Geometry) (m : Indices) : T × T :=
  (if g = .tri then (0,m 0) else (m 0,0),(m 1,m 2))

def cellMap (g : Geometry) (x : Modes) : T →+ V :=
  ⟨⟨lin (column g x),lin_zero _⟩,lin_add _⟩

@[simp] lemma cellMap_a (g : Geometry) (x : Modes) : cellMap g x a = (column g x).1 :=
  lin_a _
@[simp] lemma cellMap_b (g : Geometry) (x : Modes) : cellMap g x b = (column g x).2 :=
  lin_b _

lemma axes_ext {u v : T →+ V} (ha : u a = v a) (hb : u b = v b) : u = v := by
  ext z : 1
  have h := axis_constant (fun w => u w - v w)
    (by intro w; simp only [map_add,ha,add_sub_add_right_eq_sub])
    (by intro w; simp only [map_add,hb,add_sub_add_right_eq_sub]) z
  simpa only [map_zero,sub_zero,sub_eq_zero] using h

lemma cellMap_add (g : Geometry) (x y : Modes) (z : T) :
    cellMap g (x+y) z = cellMap g x z + cellMap g y z := by
  have h : cellMap g (x+y) = cellMap g x + cellMap g y := by
    apply axes_ext <;> simp only [cellMap_a,cellMap_b,AddMonoidHom.add_apply,column,
      Pi.add_apply,← map_add] <;> first | rfl | split_ifs <;> congr 1 <;> ext <;> simp
  rw [h]; rfl

lemma cellMap_smul (g : Geometry) (r : ℝ) (x : Modes) (z : T) :
    cellMap g (r • x) z = r • cellMap g x z := by
  have h : cellMap g (r • x) = r • cellMap g x := by
    apply axes_ext <;> simp only [cellMap_a,cellMap_b,AddMonoidHom.smul_apply,column,
      Pi.smul_apply,← map_smul] <;> first | rfl | split_ifs <;> congr 1 <;> ext <;> simp
  rw [h]; rfl

def integerMap (g : Geometry) (t : T × T) : T →+ V :=
  (lattice g).comp (⟨⟨lin t,lin_zero _⟩,lin_add _⟩ : T →+ T)

lemma integral_mode (g : Geometry) (m : Indices) :
    integerMap g (integerPair g m) = cellMap g (asReal m) := by
  apply axes_ext <;> cases g <;>
    simp [integerMap,integerPair,asReal,column,lattice,embed]

lemma all_integer_modes (g : Geometry) (t : T × T) :
    ∃ m : Indices, ∃ r : ℝ, ∀ z, lattice g (lin t z) = cellMap g (asReal m) z + r • turn g z := by
  let u := splitBasis g t
  let m : Indices := ![u.2.1,u.2.2.1,u.2.2.2]
  have ht : t = integerPair g m + skewPair g u.1 := by
    cases g <;> ext <;> simp [m,u,integerPair,splitBasis,index,skewPair,generator,a,b]
    ring
  refine ⟨m,(u.1:ℝ)*scale g,fun z => ?_⟩
  have he (p q : T × T) : lin (p+q) z = lin p z + lin q z := by
    simp only [lin,Prod.fst_add,Prod.snd_add,smul_add]
    abel
  conv_lhs => rw [ht,he,map_add,skew_image]
  rw [← integral_mode]
  rfl

def actionMap (g : Geometry) (F : Strain) : T →+ V where
  toFun z := action F (point g z)
  map_zero' := by simp [action]
  map_add' z w := by rw [point_add]; ext <;> simp [action] <;> ring

lemma cell_affine (g : Geometry) (x : Modes) : ∃ F : Strain, cellMap g x = actionMap g F := by
  let r := (column g x).1
  let s := (column g x).2
  let v := point g b
  have hp : point g a = (1,0) := by cases g <;> simp [point,phys,cart,a]
  have hv : v.2 ≠ 0 := by cases g <;> simp [v,point,phys,cart,b]
  let F : Strain := Matrix.of fun i j =>
    if j = 0 then coord r i else (coord s i - coord r i * v.1) / v.2
  refine ⟨F,axes_ext ?_ ?_⟩
  · rw [cellMap_a]
    change r = action F (point g a)
    rw [hp]; ext <;> simp [action,F,coord]
  · rw [cellMap_b]
    change s = action F v
    ext <;> simp [action,F,coord,div_mul_cancel₀ _ hv]

lemma all_real_modes (g : Geometry) (F : Strain) :
    ∃ x : Modes, ∃ t : ℝ, ∀ i, affine g F i = cellMap g x (step i) + t • J (vector g i) := by
  let u := actionMap g F a
  let t := if g = .tri then u.2 - √3*u.1 else u.2
  let v := actionMap g F b - t • turn g b
  let w := if g = .tri then latticeCoords v else v
  let x : Modes := ![if g = .tri then 2*u.1 else u.1,w.1,w.2]
  have hu : u = (column g x).1 + t • turn g a := by
    cases g <;> ext <;> simp [t,column,x,turn,physical,point,phys,cart,a,J]
    ring
  have hw : physical g w = v := by
    cases g
    · exact cart_latticeCoords _
    · rfl
  have he : actionMap g F = cellMap g x + t • turn g := by
    apply axes_ext
    · rw [AddMonoidHom.add_apply,cellMap_a]; exact hu
    · rw [AddMonoidHom.add_apply,cellMap_b]
      change actionMap g F b = physical g w + t • turn g b
      rw [hw]; exact (sub_add_cancel _ _).symm
  exact ⟨x,t,fun i => DFunLike.congr_fun he (step i)⟩

def weights (g : Geometry) (ν : Dir → ℝ) := if g = .tri then (fun _ : Dir => (1:ℝ)) else ν

variable {g : Geometry} {ν : Dir → ℝ}

lemma weight_pos (hν : springOK g ν) (i : Dir) : 0 < weights g ν i := by
  cases g
  · simp [weights]
  · exact hν rfl _

lemma project_turn (g : Geometry) (ν : Dir → ℝ) (i : Dir) (x : V) (t : ℝ) :
    projection g ν i (x + t • J (vector g i)) = projection g ν i x := by
  have h : dot (vector g i) (x + t • J (vector g i)) = dot (vector g i) x := by
    simp [dot,J]; ring
  rw [projection,projection,h]

lemma project_proj (ν : Dir → ℝ) {n : ℕ} (p : Sample g n) (e : Bond) :
    projection g ν e.2 (proj g n p e) = projection g ν e.2 (field g n p e) := by
  simp only [proj,distortion,field,sub_eq_add_neg,R,← neg_smul,project_turn]

def component (g : Geometry) (ν : Dir → ℝ) (i : Dir) : Modes →ₗ[ℝ] ℝ where
  toFun x := projection g (weights g ν) i (cellMap g x (step i))
  map_add' x y := by rw [cellMap_add]; simp [projection,dot]; ring
  map_smul' r x := by rw [cellMap_smul,projection_smul]; rfl

lemma components_injective (hν : springOK g ν) {x : Modes}
    (hz : ∀ i ∈ dirs g, component g ν i x = 0) : x = 0 := by
  have he (i) (hi : i ∈ dirs g) : dot (vector g i) (cellMap g x (step i)) = 0 := by
    have hh : projection g (weights g ν) i (cellMap g x (step i)) = 0 := hz i hi
    rw [projection,div_eq_zero_iff,mul_eq_zero] at hh
    exact (hh.resolve_right (sqrt_pos.mpr (vector_sq_pos g i)).ne').resolve_left
      (sqrt_pos.mpr (weight_pos hν i)).ne'
  have ha := he _ (dir0 g)
  have hb := he _ (dir1 g)
  have hc := he _ (dir2 g)
  rw [step0,cellMap_a] at ha
  rw [step1,cellMap_b] at hb
  rw [step2,map_sub,cellMap_a,cellMap_b] at hc
  have hs := (skew_of_axes ha hb hc).2
  have h0 : x 0 = 0 := by
    cases g <;> simpa [dot,column,vector,physical,point,phys,cart,a] using ha
  have hu : (column g x).1 = 0 := by cases g <;> simp [column,h0,physical,phys,cart]
  rw [hu,Prod.snd_zero,zero_smul] at hs
  have hh : (x 1,x 2) = (0:V) := phys_injective g (hs.trans (map_zero _).symm)
  funext i
  fin_cases i
  · exact h0
  · exact congrArg Prod.fst hh
  · exact congrArg Prod.snd hh

end Orientation.Ext.Periodic

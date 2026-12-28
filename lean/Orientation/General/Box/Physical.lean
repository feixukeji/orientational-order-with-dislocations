import Orientation.General.Box.Compare
import Orientation.General.Box.Joint
import Orientation.Free.Geometry.Integral
import Orientation.Periodic.Integral
import Orientation.Square.Compare

/-! The first triangulation of a box, including bonds crossing the
periodic seam. Both geometries use the same integral labels for phases. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid
open Joint
variable (G : Grid) (g : Geometry)

abbrev Sample := Draw g G.dom
abbrev fill := install g G.dom 0
def first (p : G.Sample g) (f : Face) := circuit (G.fill g p).2 f.1 (if f.2 then 0 else 1)
def second (p : G.Sample g) (f : Face) := circuit (G.fill g p).2 f.1 (if f.2 then 2 else 3)
def labelsAt (p : G.Sample g) : Charges := fun f => if f ∈ G.F then G.first g p f else 0
def extn (p : G.Sample g) (e : Bond) := dot (vector g e.2) (raw g (G.fill g p) e)
def projectedBond (e : Edge) := rep G.dom (Square.bond e)

def code : T →+ T :=
  if g = .tri then AddMonoidHom.id T else ⟨⟨Square.matrixZ,rfl⟩,Square.matrix_add⟩
def transform : V →ₗ[ℝ] V where
  toFun u := if g = .tri then u else (3:ℝ) • Square.invT u
  map_add' x y := by cases g <;> ext <;> simp [Square.invT] <;> ring
  map_smul' r x := by cases g <;> ext <;> simp [Square.invT] <;> ring
def factor : ℝ := if g = .tri then 1 else 3
def liftedX (p : G.Sample g) (e : Edge) := transform g (raw g (G.fill g p) (Square.bond e))

lemma code_inj : Function.Injective (code g) := by
  cases g
  · exact Function.injective_id
  · exact Square.matrix_inj
lemma code_eq (m : T) : lat (code g m) = transform g (point g m) := by
  cases g
  · rfl
  · exact Square.lat_matrix m

lemma cells_eq : cells G.dom = box G.n := by unfold dom; split <;> rfl
lemma rep_eq (e : Bond) (he : e ∈ bonds g G.dom) : rep G.dom e = e := by
  unfold dom at *
  split at he <;> rename_i h <;> simp only [h,↓reduceIte]
  · exact Prod.ext (Periodic.red_id (mem_product.mp he).1) rfl
  · rfl

lemma red_add (x y : T) : reduce G.dom (reduce G.dom x + y) = reduce G.dom (x+y) := by
  unfold dom
  split
  · exact Periodic.red_add _ _ _
  · rfl
lemma red_mem {x} (h : x ∈ box G.n) : reduce G.dom x = x := by
  unfold dom; split
  · exact Periodic.red_id h
  · rfl

lemma fill_sub (p q : G.Sample g) : G.fill g (p-q) = G.fill g p - G.fill g q := by
  apply Prod.ext
  · funext x
    simp only [fill,install,Prod.fst_sub,Pi.sub_apply]
    split <;> simp
  · funext e
    simp only [fill,install,Prod.snd_sub,Pi.sub_apply]
    split <;> simp

lemma fill_red (p : G.Sample g) (x z : T) (i : Dir) :
    (G.fill g p).1 (reduce G.dom x+z) = (G.fill g p).1 (x+z) ∧
    (G.fill g p).2 (reduce G.dom x+z,i) = (G.fill g p).2 (x+z,i) := by
  simp only [fill,install,rep,G.red_add,true_and]
  rfl

lemma extn_sub (p q : G.Sample g) (e : Bond) :
    G.extn g (p-q) e = G.extn g p e - G.extn g q e := by
  have he (v w : V) : phys g (v-w) = phys g v - phys g w := map_sub (Periodic.physical g) _ _
  simp only [extn,raw,inc,fill_sub,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,he,point_sub]
  simp [dot]; ring

lemma second_sub (p q : G.Sample g) (f : Face) :
    G.second g (p-q) f = G.second g p f - G.second g q f := by
  rw [second,fill_sub,Prod.snd_sub,circuit_sub]; rfl

lemma first_sub (p q : G.Sample g) (f : Face) :
    G.first g (p-q) f = G.first g p f - G.first g q f := by
  rw [first,fill_sub,Prod.snd_sub,circuit_sub]; rfl

lemma raw_red (p : G.Sample g) (x z : T) (i : Dir) :
    raw g (G.fill g p) (reduce G.dom x+z,i) = raw g (G.fill g p) (x+z,i) := by
  simp only [raw,inc,add_assoc,(G.fill_red g p x z i).1,(G.fill_red g p x z i).2,
    (G.fill_red g p x (z+step i) i).1]

lemma raw_rep (p : G.Sample g) (e : Bond) :
    raw g (G.fill g p) (rep G.dom e) = raw g (G.fill g p) e := by
  simpa [rep] using G.raw_red g p e.1 0 e.2

lemma first_red (p : G.Sample g) (f : Face) : G.first g p (G.down f) = G.first g p f := by
  have he (i : Dir) : (G.fill g p).2 (reduce G.dom f.1,i) = (G.fill g p).2 (f.1,i) := by
    simpa using (G.fill_red g p f.1 0 i).2
  simp only [first,down,circuit,he,fun z i => (G.fill_red g p f.1 z i).2]
  rfl

lemma realizes (p : G.Sample g) :
    G.Realizes (code g) (G.liftedX g p) (G.labelsAt g p) := by
  constructor
  · rintro ⟨x,i⟩
    have hh (j) : raw g (G.fill g p) (reduce G.dom x,j) = raw g (G.fill g p) (x,j) :=
      G.raw_rep g p (x,j)
    fin_cases i <;> simp [liftedX,edge,hh,G.raw_red]
  intro f hf
  rw [labelsAt,ite_eq_left hf,first_red,code_eq,first,← map_neg,← circuit_raw]
  rw [← Square.curl_bond]
  simp only [liftedX,curl,Function.comp_apply]
  split <;> simp [map_add,map_sub]

lemma labels_mem (p : G.Sample g) {f : Face} (hf : f ∈ G.F) :
    G.labelsAt g p f = G.first g p f := by simp [labelsAt,hf]
lemma labels_out (p : G.Sample g) (f : Face) (hf : f ∉ G.F) : G.labelsAt g p f = 0 := by
  simp [labelsAt,hf]

lemma total_zero (h : G.periodic) (p : G.Sample g) : ∑ f ∈ G.F, G.labelsAt g p f = 0 := by
  rw [sum_congr rfl (fun f hf => G.labels_mem g p hf),F,sum_product]
  have he (x : T) : ∑ j, G.first g p (x,j) = boundary (G.fill g p).2 x := by
    rw [Fintype.sum_bool]
    exact (Square.circuit_pair _ _).1
  simp_rw [he]
  apply Periodic.charge_zero G.pos
  intro i x z
  simp only [fill,install,rep,dom,h,↓reduceIte,show reduce (.periodic G.n) = Periodic.red G.n from rfl,
    Periodic.red_shift]

lemma projection_eq (p : G.Sample g) (e : Edge) :
    P (G.liftedX g p) e = factor g * G.extn g p (G.projectedBond e) := by
  rw [P,liftedX,extn,projectedBond,raw_rep]
  cases g
  · have hd : vector .tri (Square.bond e).2 = dir e := Square.dir_bond e
    change dot (dir e) _ = 1 * dot (vector .tri (Square.bond e).2) _
    rw [hd,one_mul]; rfl
  · change dot (dir e) ((3:ℝ) • Square.invT _) = 3 * dot (vector .square (Square.bond e).2) _
    rw [← Square.dir_bond,Ext.dot_smul,Square.invT_dot]

end Orientation.Ext.Grid

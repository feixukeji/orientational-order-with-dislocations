import Orientation.Square.Korn
import Orientation.Square.FiniteKernel
import Orientation.General.Fixed

/-! Embed the first triangulation by the integral matrix representing
`3 A⁻ᵀ` in triangular lattice coordinates. The hard constraint off its
image is imposed before applying the triangular comparison. -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Orientation.Ext.Square

def matrixZ (m : T) : T := (4*m.1-2*m.2,4*m.2-2*m.1)
def matrixR (v : V) : V := (4*v.1-2*v.2,4*v.2-2*v.1)

lemma matrix_inj : Function.Injective matrixZ := by
  intro m n h
  simp [matrixZ] at h
  ext <;> omega

lemma matrix_neg (m : T) : matrixZ (-m) = -matrixZ m := by
  ext <;> simp [matrixZ] <;> ring

lemma matrix_sub (m n : T) : matrixZ (m-n) = matrixZ m - matrixZ n := by
  ext <;> simp [matrixZ] <;> ring

lemma matrix_add (m n : T) : matrixZ (m+n) = matrixZ m + matrixZ n := by
  ext <;> simp [matrixZ] <;> ring

lemma matrixR_sub (u v : V) : matrixR (u-v) = matrixR u - matrixR v := by
  ext <;> simp [matrixR] <;> ring

lemma lat_matrix (m : T) : lat (matrixZ m) = (3:ℝ) • invT (point .square m) := by
  ext <;> simp [matrixZ,point,phys,cart,lat,invT] <;> ring

lemma matrix_sq (m : T) : sq (lat (matrixZ m)) ≤ 18 * sq (point .square m) := by
  rw [lattice_square]
  simp [matrixZ,sq,point,phys,dot]
  linarith only [sq_nonneg ((m.1:ℝ)+m.2)]

open Classical in
def pushCore (d : ℝ) (w : Core) : Core := fun n =>
  if h : n ∈ Set.range matrixZ then ENNReal.ofReal d * w (Classical.choose h) else ⊤

lemma pushCore_apply (d : ℝ) (w : Core) (m : T) :
    pushCore d w (matrixZ m) = ENNReal.ofReal d * w m := by
  have h : matrixZ m ∈ Set.range matrixZ := ⟨m,rfl⟩
  rw [pushCore,dite_eq_left h,matrix_inj (Classical.choose_spec h)]

variable {d β w₀ : ℝ} {w : Core}

lemma pushCore_ok (hd : 1 ≤ d) (hw : coreOK .square w₀ w) :
    admissibleCore (w₀/18) (pushCore d w) := by
  have h₀ := hw.1
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [← show matrixZ 0 = 0 by simp [matrixZ],pushCore_apply,hw.2.1,mul_zero]
  · intro n
    by_cases hn : n ∈ Set.range matrixZ
    · obtain ⟨m,rfl⟩ := hn
      rw [← matrix_neg,pushCore_apply,pushCore_apply,hw.2.2.1]
    · have hn' : -n ∉ Set.range matrixZ := by
        rintro ⟨m,hm⟩
        exact hn ⟨-m,by rw [matrix_neg,hm,neg_neg]⟩
      simp [pushCore,hn,hn']
  · intro n
    by_cases hn : n ∈ Set.range matrixZ
    · obtain ⟨m,rfl⟩ := hn
      rw [pushCore_apply]
      have h : (1:ℝ≥0∞) ≤ ENNReal.ofReal d := by
        simpa using ENNReal.ofReal_le_ofReal hd
      apply le_trans _ (le_mul_of_one_le_left' h)
      apply le_trans _ (hw.2.2.2 m)
      apply ENNReal.ofReal_le_ofReal
      linarith only [mul_le_mul_of_nonneg_left (matrix_sq m) h₀.le]
    · simp [pushCore,hn]

lemma pushCore_atom (hd : 0 < d) (w : Core) (β : ℝ) (m : T) :
    atom (pushCore d w) (β/d) (matrixZ m) = atom w β m := by
  unfold atom
  rw [pushCore_apply]
  by_cases hm : w m = ⊤
  · simp [hm,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne']
  · have h := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := d)) hm
    simp only [h,hm,↓reduceIte,ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.le]
    congr 1
    field_simp

lemma core_second (hw : coreOK .square w₀ w) : admissibleCore (w₀/2) w := by
  have h₀ := hw.1
  refine ⟨by positivity,hw.2.1,hw.2.2.1,fun m => ?_⟩
  apply le_trans _ (hw.2.2.2 m)
  apply ENNReal.ofReal_le_ofReal
  have hh : sq (lat m) ≤ 2 * sq (point .square m) := by
    rw [lattice_square]
    simp [sq,dot,point,phys]
    nlinarith [sq_nonneg ((m.1:ℝ)-m.2)]
  linarith only [mul_le_mul_of_nonneg_left hh h₀.le]

abbrev FixedDraw (Λ : Region) := Draw .square (.fixed Λ)
abbrev active (Λ : Region) := bonds .square (.fixed Λ)
abbrev panel (Λ : Region) := cells (.fixed Λ) ×ˢ (univ : Finset Bool)

variable {Λ : Region}

def state (p : FixedDraw Λ) := install .square (.fixed Λ) 0 p
def extn (p : FixedDraw Λ) := P (raw .square (state p))
def first (p : FixedDraw Λ) (f : Face) := circuit (state p).2 f.1 (if f.2 then 0 else 1)
def second (p : FixedDraw Λ) (f : Face) := circuit (state p).2 f.1 (if f.2 then 2 else 3)

lemma state_sub (p q : FixedDraw Λ) : state (p-q) = state p - state q := by
  apply Prod.ext
  · funext x
    by_cases h : x ∈ Λ <;> simp [state,install,reduce,mobile,h]
    rfl
  · funext e
    have hr : rep (.fixed Λ) e = e := rfl
    by_cases h : e ∈ bonds .square (.fixed Λ) <;> simp [state,install,hr,h]

lemma extn_sub (p q : FixedDraw Λ) (e : Bond) :
    extn (p-q) e = extn p e - extn q e := by
  simp [extn,state_sub,P,raw,inc,point,phys,dot]
  ring

lemma second_sub (p q : FixedDraw Λ) (f : Face) :
    second (p-q) f = second p f - second q f := by
  simp [second,state_sub,circuit_sub]

lemma bond_head (e : Edge) : (bond e).1 + step (bond e).2 = head e := by
  rcases e with ⟨x,i⟩
  fin_cases i <;> simp [step,head,show x+a+(b-a) = x+b by abel]

lemma active_iff (Λ : Region) (e : Edge) : bond e ∈ active Λ ↔ e ∈ edges Λ := by
  rw [bond_mem_iff,bond_head,edge_mem_iff]
  rfl

def triSample (p : FixedDraw Λ) : Sample Λ :=
  (fun e => matrixZ ((state p).2 (bond e.val)), fun i => matrixR (p.2 i))

lemma triSample_sub (p q : FixedDraw Λ) : triSample (p-q) = triSample p - triSample q := by
  apply Prod.ext
  · funext e
    simp [triSample,state_sub,matrix_sub]
  · funext x
    exact matrixR_sub (p.2 x) (q.2 x)

lemma slips_eq (p : FixedDraw Λ) (e : Edge) :
    (fill Λ 0 (triSample p)).2 e = matrixZ ((state p).2 (bond e)) := by
  by_cases he : e ∈ edges Λ
  · simp [fill,he,triSample]
  · have h := mt (active_iff Λ e).mp he
    have hr : rep (.fixed Λ) (bond e) = bond e := rfl
    simp only [fill,dite_eq_right he,state,install,hr,dite_eq_right h]
    rfl

lemma first_eq (p : FixedDraw Λ) (f : Face) :
    first p f = curl ((state p).2 ∘ bond) f := (curl_bond _ _).symm

lemma charge_eq (p : FixedDraw Λ) (f : Face) :
    Joint.charge (triSample p) f = matrixZ (first p f) := by
  rw [first_eq]
  simp only [Joint.charge,q,curl,slips_eq,Function.comp_apply]
  split <;> simp [matrix_sub,matrix_add]

lemma displacement_eq (p : FixedDraw Λ) (x : T) :
    u (fill Λ 0 (triSample p)) x = (3:ℝ) • invT ((state p).1 x) := by
  by_cases hx : x ∈ Λ <;> ext <;>
    simp [u,fill,hx,triSample,matrixR,state,install,reduce,mobile,cart,invT] <;> ring

lemma elong_eq (p : FixedDraw Λ) (e : Edge) :
    Joint.elong (triSample p) e = 3 * extn p (bond e) := by
  have hh : B (fill Λ 0 (triSample p)) e = (3:ℝ) • invT (raw .square (state p) (bond e)) := by
    rw [B,slips_eq,lat_matrix,Orientation.d,displacement_eq,displacement_eq,raw,inc,bond_head]
    change _ = (3:ℝ) • invT ((state p).1 (head e) - (state p).1 (tail e) -
      point .square ((state p).2 (bond e)))
    ext <;> simp [invT] <;> ring
  rw [Joint.elong,Orientation.P,hh,← dir_bond,extn,P,
    ← invT_dot (vector .square (bond e).2) (raw .square (state p) (bond e))]
  simp [dot]
  ring

def faceMap (v : V) : V := (1/3 : ℝ) • cart v

lemma faceMap_dot (v : V) (m : T) :
    dot (faceMap v) (lat (matrixZ m)) = dot v (point .square m) := by
  rw [lat_matrix,← invT_dot v (point .square m)]
  simp [faceMap,dot]
  ring

lemma second_dot (v : V) (m : T) :
    dot (invT v) (lat m) = dot v (point .square m) := by
  have h := invT_dot (point .square m) v
  change dot (invT v) (cart (point .square m)) = _
  simp only [dot] at *
  linarith

lemma invT_upper (v : V) : sq (invT v) ≤ 2 * sq v := by
  have h : 2 * sq v - sq (invT v) = 2/3 * (v.1+v.2)^2 := by
    simp only [invT,sq,dot]
    linear_combination -((2*v.2-v.1)^2/9) *
      Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linarith [sq_nonneg (v.1+v.2)]

end Orientation.Ext.Square

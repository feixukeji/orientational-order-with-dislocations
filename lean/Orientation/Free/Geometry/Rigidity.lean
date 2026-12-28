import Orientation.Periodic.Primitive
import Orientation.General.Fixed

/-! Rigidity of the complete cells of a free parallelogram. Both
triangles of the descending subdivision share one rotation. Adjacent
cells then agree on a horizontal or vertical edge. -/
noncomputable section
open Finset Real
open Orientation.Ext.Periodic (turn skew_of_axes dir0 dir1 dir2)
namespace Orientation.Ext.Free

variable {g : Geometry} {n : ℕ} {x : T} {X : Field}

abbrev active (g : Geometry) (n : ℕ) := bonds g (.free n)
abbrev vertices (n : ℕ) := box (n+1)

lemma active_iff (e : Bond) : e ∈ active g n ↔
    e.1 ∈ vertices n ∧ e.2 ∈ dirs g ∧ e.1 + step e.2 ∈ vertices n := by
  simp only [active,bonds,vertices,mem_filter,mem_product,and_assoc]

lemma origin (hn : 0 < n) : (0:T) ∈ box n := by simp [box,hn]

lemma cell_edges (g : Geometry) (hx : x ∈ box n) :
    (x,0) ∈ active g n ∧ (x,1) ∈ active g n ∧ (x+a,2) ∈ active g n ∧
    (x+b,0) ∈ active g n ∧ (x+a,1) ∈ active g n := by
  simp [box] at hx
  simp [active_iff,dir0,dir1,dir2,vertices,box,a,b]
  omega

lemma coord_rotation (g : Geometry) (i : Dir) : turn g (step i) ≠ 0 := by
  have h : step i ≠ 0 := by fin_cases i <;> norm_num [a,b,Prod.ext_iff]
  intro he
  apply h
  apply Periodic.lattice_injective g
  rw [map_zero]
  change point g (step i) = 0
  change J (point g (step i)) = 0 at he
  simp [J,Prod.ext_iff] at he ⊢
  exact ⟨he.2,he.1⟩

lemma rot_pos (g : Geometry) (hn : 0 < n) : 0 < rotNorm g (.free n) := by
  exact sum_pos' (fun _ _ => sq_nonneg' _) ⟨(0,0),(cell_edges g (origin hn)).1,
    lt_of_le_of_ne (sq_nonneg' _) (fun he => coord_rotation g 0 (sq_eq_zero.mp he.symm))⟩

def NoExtension (g : Geometry) (n : ℕ) (X : Field) :=
  ∀ e ∈ active g n, dot (vector g e.2) (X e) = 0

def Closed (g : Geometry) (n : ℕ) (X : Field) :=
  ∀ x ∈ box n, ∀ i ∈ triangles g, circuit X x i = 0

def cellAngle (X : Field) (x : T) := (X (x,0)).2

private lemma triple {r s d : V}
    (hr : dot (vector g 0) r = 0) (hs : dot (vector g 1) s = 0)
    (hd : dot (vector g 2) d = 0) (he : d = s-r) :
    r = r.2 • turn g a ∧ s = r.2 • turn g b ∧ d = r.2 • turn g (b-a) := by
  obtain ⟨ha,hb⟩ := skew_of_axes hr hs (he ▸ hd)
  refine ⟨ha,hb,?_⟩
  rw [he,map_sub,smul_sub]
  exact congrArg₂ (· - ·) hb ha

private lemma same_coeff {t u : ℝ} (he : t • turn g (b-a) = u • turn g (b-a)) : t = u := by
  have hne : turn g (b-a) ≠ 0 := by simpa using coord_rotation g 2
  exact smul_left_injective ℝ hne he

lemma rigid_cell (hp : NoExtension g n X) (hc : Closed g n X) (hx : x ∈ box n) :
    X (x,0) = cellAngle X x • turn g a ∧
    X (x,1) = cellAngle X x • turn g b ∧
    X (x+a,2) = cellAngle X x • turn g (b-a) ∧
    X (x+b,0) = cellAngle X x • turn g a ∧
    X (x+a,1) = cellAngle X x • turn g b := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := cell_edges g hx
  have eq₀ : X (x+a,2) = X (x,1) - X (x,0) := by
    have hh := hc x hx 0 (by cases g <;> simp [triangles])
    norm_num [circuit,sub_eq_zero] at hh
    rw [← hh]; abel
  have eq₁ : X (x+a,2) = X (x+a,1) - X (x+b,0) := by
    have hh := hc x hx 1 (by cases g <;> simp [triangles])
    norm_num [circuit,sub_eq_zero] at hh
    exact hh.symm
  have ht := triple (g := g) (hp (x,0) h₀) (hp (x,1) h₁) (hp (x+a,2) h₂) eq₀
  have ht' := triple (g := g) (hp (x+b,0) h₃) (hp (x+a,1) h₄) (hp (x+a,2) h₂) eq₁
  have he : cellAngle X x = cellAngle X (x+b) := same_coeff (ht.2.2.symm.trans ht'.2.2)
  refine ⟨ht.1,ht.2.1,ht.2.2,?_,?_⟩
  · rw [he]; exact ht'.1
  · rw [he]; exact ht'.2.1

lemma box_induction {P : T → Prop} (h0 : P 0)
    (ha : ∀ x ∈ box n, x+a ∈ box n → P x → P (x+a))
    (hb : ∀ x ∈ box n, x+b ∈ box n → P x → P (x+b))
    (hx : x ∈ box n) : P x := by
  classical
  by_contra hn
  let S := (box n).filter fun y => ¬P y
  obtain ⟨y,hy,hmin⟩ := exists_min_image S (fun t => t.1+t.2) ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  have hl : 0 ≤ y.1 ∧ 0 ≤ y.2 := by simp [box] at hy; exact ⟨hy.1.1,hy.2.1⟩
  by_cases h : 0 < y.1
  · have h' : y-a ∈ box n := by simp [a,box] at hy ⊢; omega
    have hbad : ¬P (y-a) := fun hp => hn (by simpa using ha _ h' (by simpa) hp)
    have := hmin _ (mem_filter.mpr ⟨h',hbad⟩)
    simp [a] at this
  by_cases h' : 0 < y.2
  · have hu : y-b ∈ box n := by simp [b,box] at hy ⊢; omega
    have hbad : ¬P (y-b) := fun hp => hn (by simpa using hb _ hu (by simpa) hp)
    have := hmin _ (mem_filter.mpr ⟨hu,hbad⟩)
    simp [b] at this
  exact hn ((show y = 0 by ext <;> simp <;> omega).symm ▸ h0)

lemma angle_constant (hp : NoExtension g n X) (hc : Closed g n X) (hx : x ∈ box n) :
    cellAngle X x = cellAngle X 0 := by
  apply box_induction (P := fun t => cellAngle X t = cellAngle X 0) rfl _ _ hx
  · intro y hy hz he
    have h := (rigid_cell hp hc hz).2.1.symm.trans (rigid_cell hp hc hy).2.2.2.2
    exact (smul_left_injective ℝ (coord_rotation g 1) h).trans he
  · intro y hy hz he
    have h := (rigid_cell hp hc hz).1.symm.trans (rigid_cell hp hc hy).2.2.2.1
    exact (smul_left_injective ℝ (coord_rotation g 0) h).trans he

theorem rigid (hn : 0 < n) (hp : NoExtension g n X) (hc : Closed g n X) :
    ∀ e ∈ active g n, X e = cellAngle X 0 • R g e := by
  have localEq (y) (hy : y ∈ box n) := rigid_cell hp hc hy
  rintro ⟨y,i⟩ hi
  rw [active_iff] at hi
  change X (y,i) = cellAngle X 0 • turn g (step i)
  fin_cases i
  · change X (y,0) = _ • turn g a
    by_cases h : y ∈ box n
    · rw [(localEq _ h).1,angle_constant hp hc h]
    have h' : y-b ∈ box n := by simp [vertices,box,a,b] at hi h ⊢; omega
    simpa only [sub_add_cancel,angle_constant hp hc h'] using (localEq _ h').2.2.2.1
  · change X (y,1) = _ • turn g b
    by_cases h : y ∈ box n
    · rw [(localEq _ h).2.1,angle_constant hp hc h]
    have h' : y-a ∈ box n := by simp [vertices,box,a,b] at hi h ⊢; omega
    simpa only [sub_add_cancel,angle_constant hp hc h'] using (localEq _ h').2.2.2.2
  · have h : y-a ∈ box n := by simp [vertices,box,a,b] at hi ⊢; omega
    change X (y,2) = _ • turn g (step 2)
    rw [Periodic.step2]
    simpa only [sub_add_cancel,angle_constant hp hc h] using (localEq _ h).2.2.1
  · have ht : 2 ∈ triangles g := by cases g <;> norm_num [dirs,triangles] at *
    have h : y ∈ box n := by simp [vertices,box,a,b] at hi ⊢; omega
    have he : X (y,0) + X (y+a,1) = X (y,3) := sub_eq_zero.mp (hc y h 2 ht)
    change X (y,3) = _ • turn g (a+b)
    rw [← he,(localEq _ h).1,(localEq _ h).2.2.2.2,angle_constant hp hc h,map_add,smul_add]

lemma spin_shift (hn : 0 < n) {Y : Field} {t : ℝ}
    (h : ∀ e ∈ active g n, Y e = X e + t • R g e) :
    spin g (.free n) Y = spin g (.free n) X + t := by
  have he (e : Bond) (he : e ∈ bonds g (.free n)) :
      dot (Y e) (R g e) = dot (X e) (R g e) + t * sq (R g e) := by
    rw [h e he]; simp [sq,dot]; ring
  rw [spin,spin,sum_congr rfl he,sum_add_distrib,← mul_sum,add_div,
    show ∑ e ∈ bonds g (.free n), sq (R g e) = rotNorm g (.free n) from rfl,
    mul_div_cancel_right₀ _ (rot_pos g hn).ne']

theorem rigid_section (hn : 0 < n) (hp : NoExtension g n X) (hc : Closed g n X)
    (hs : spin g (.free n) X = 0) : ∀ e ∈ active g n, X e = 0 := by
  have h := rigid hn hp hc
  have hh := spin_shift (g := g) hn (X := 0) (Y := X) (t := cellAngle X 0)
    (fun e he => by rw [h e he,Pi.zero_apply,zero_add])
  rw [hs,show spin g (.free n) 0 = 0 by simp [spin,dot],zero_add] at hh
  intro e he
  rw [h e he,← hh,zero_smul]

end Orientation.Ext.Free

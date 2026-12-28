import Orientation.General.Model
import Orientation.Potential

/-! Covering potentials and the two periods, with arbitrary abelian coefficients. -/
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {M : Type}

abbrev red (n : ℕ) := reduce (.periodic n)
def Torus (n : ℕ) (u : T → M) := ∀ x z : T, u (x + n • z) = u x
def Repeats (n : ℕ) (X : Bond → M) := ∀ i, Torus n fun x => X (x,i)

lemma red_shift (n : ℕ) (x z : T) : red n (x + n • z) = red n x := by
  simp [red,reduce,nsmul_eq_mul]

def block (n : ℕ) (x : T) : T := (x.1 / n, x.2 / n)

lemma red_block (n : ℕ) (x : T) : red n x + n • block n x = x := by
  ext <;> simp [red,reduce,block,Int.emod_add_mul_ediv]

lemma Torus.red_eq {u : T → M} (h : Torus n u) (x : T) : u (red n x) = u x :=
  (h _ (block n x)).symm.trans (congrArg u (red_block n x))

lemma red_mem (hn : 0 < n) (x : T) : red n x ∈ box n := by
  have hp : 0 < (n : ℤ) := by exact_mod_cast hn
  simp [red,reduce,box,Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp]

lemma red_id {x : T} (hx : x ∈ box n) : red n x = x := by
  simp [box] at hx
  exact Prod.ext (Int.emod_eq_of_lt hx.1.1 hx.1.2) (Int.emod_eq_of_lt hx.2.1 hx.2.2)

lemma red_add (n : ℕ) (x y : T) : red n (red n x + y) = red n (x + y) := by
  rw [← red_shift n _ (block n x),add_right_comm,red_block]

lemma installed (g : Geometry) (p : Draw g (.periodic n)) :
    Torus n (install g (.periodic n) 0 p).1 ∧ Repeats n (install g (.periodic n) 0 p).2 := by
  constructor
  · intro x z
    simp only [install,show reduce (.periodic n) = red n from rfl,red_shift]
  · intro i x z
    simp only [install,rep,show reduce (.periodic n) = red n from rfl,red_shift]

lemma axis_constant (f : T → M) (ha : ∀ x, f (x+a) = f x) (hb : ∀ x, f (x+b) = f x)
    (x : T) : f x = f 0 := by
  obtain ⟨i,j⟩ := x
  have h₁ (k) : f (i,k+1) = f (i,k) := by simpa [b] using hb (i,k)
  have h₂ (k) : f (k+1,0) = f (k,0) := by simpa [a] using ha (k,0)
  exact (constant_int (fun k => f (i,k)) h₁ j).trans (constant_int (fun k => f (k,0)) h₂ i)

lemma dir0 (g : Geometry) : 0 ∈ dirs g := by cases g <;> simp [dirs]
lemma dir1 (g : Geometry) : 1 ∈ dirs g := by cases g <;> simp [dirs]
lemma dir2 (g : Geometry) : 2 ∈ dirs g := by cases g <;> simp [dirs]
@[simp] lemma step0 : step 0 = a := rfl
@[simp] lemma step1 : step 1 = b := rfl
@[simp] lemma step2 : step 2 = b-a := rfl
@[simp] lemma step3 : step 3 = a+b := rfl

variable [AddCommGroup M]

lemma sum_shift (hn : 0 < n) {u : T → M} (h : Torus n u) (y : T) :
    ∑ x ∈ box n, u (x+y) = ∑ x ∈ box n, u x := by
  refine Finset.sum_bij' (fun x _ => red n (x+y)) (fun x _ => red n (x + -y))
    (fun _ _ => red_mem hn _) (fun _ _ => red_mem hn _) ?_ ?_ (fun x _ => (h.red_eq _).symm)
  · intro x hx
    rw [red_add,add_neg_cancel_right,red_id hx]
  · intro x hx
    rw [red_add,neg_add_cancel_right,red_id hx]

lemma sum_inc (hn : 0 < n) {u : T → M} (h : Torus n u) (i : Dir) :
    ∑ x ∈ box n, inc u (x,i) = 0 := by
  simp only [inc,Finset.sum_sub_distrib,sum_shift hn h,sub_self]

lemma charge_zero (hn : 0 < n) {X : Bond → M} (h : Repeats n X) :
    ∑ x ∈ box n, boundary X x = 0 := by
  unfold boundary
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    sum_shift hn (h 1) a,sum_shift hn (h 0) b]
  abel

def Closed (g : Geometry) (X : Bond → M) :=
  ∀ x, ∀ i ∈ triangles g, circuit X x i = 0

def Potential (g : Geometry) (X : Bond → M) (u : T → M) :=
  ∀ x, ∀ i ∈ dirs g, X (x,i) = inc u (x,i)

lemma circuit_inc (u : T → M) (x : T) (i : Dir) : circuit (inc u) x i = 0 := by
  have h : x+a+(b-a) = x+b := by abel
  fin_cases i <;> norm_num [circuit,inc,h,← add_assoc,add_right_comm x b a]

lemma Potential.closed {X : Bond → M} {u : T → M} (h : Potential g X u) : Closed g X := by
  intro x i hi
  rw [← circuit_inc u x i]
  cases g
  · fin_cases i <;> norm_num [triangles] at hi <;>
      norm_num [circuit,h _ _ (dir0 _),h _ _ (dir1 _),h _ _ (dir2 _)]
  · fin_cases i <;> norm_num [circuit,h _ _ (dir0 _),h _ _ (dir1 _),h _ _ (dir2 _),
      h _ 3 (by simp [dirs])]

lemma potential {X : Bond → M} (hc : Closed g X) :
    ∃ u : T → M, u 0 = 0 ∧ Potential g X u := by
  let Y : Edge → M := fun e =>
    if e.2 = 0 then X (e.1,0) else if e.2 = 1 then X (e.1,1) else X (e.1+a,2)
  have hY : ∀ f, curl Y f = 0 := by
    rintro ⟨x,c⟩
    cases c
    · simpa [curl,Y,circuit] using hc x 1 (by cases g <;> simp [triangles])
    · simpa [curl,Y,circuit] using hc x 0 (by cases g <;> simp [triangles])
  obtain ⟨u,h0,hu⟩ := closed_potential Y hY
  have h₀ (x) : X (x,0) = u (x+a) - u x := by simpa [Y,head,tail] using hu (x,0)
  have h₁ (x) : X (x,1) = u (x+b) - u x := by simpa [Y,head,tail] using hu (x,1)
  refine ⟨u,h0,fun x i hi => ?_⟩
  fin_cases i
  · exact h₀ x
  · exact h₁ x
  · have he : x-a+b = x+(b-a) := by abel
    simpa [Y,head,tail,inc,he] using hu (x-a,2)
  · have ht : 2 ∈ triangles g := by cases g <;> norm_num [dirs,triangles] at *
    have hx := hc x 2 ht
    norm_num [circuit,h₀,h₁,sub_eq_zero] at hx
    rw [add_assoc] at hx
    exact hx.symm

lemma Potential.unique {X : Bond → M} {u v : T → M} (hu : Potential g X u)
    (hv : Potential g X v) (h0 : u 0 = v 0) : u = v := by
  have h (i) (hi : i ∈ dirs g) (x) : u (x+step i) - v (x+step i) = u x - v x := by
    have he : u (x+step i) - u x = v (x+step i) - v x := (hu x i hi).symm.trans (hv x i hi)
    rw [sub_eq_iff_eq_add.mp he]
    abel
  funext x
  exact sub_eq_zero.mp ((axis_constant (fun x => u x - v x) (h _ (dir0 g))
    (h _ (dir1 g)) x).trans (sub_eq_zero.mpr h0))

def lin (t : M × M) (x : T) := x.1 • t.1 + x.2 • t.2

lemma lin_add (t : M × M) (x y : T) : lin t (x+y) = lin t x + lin t y := by
  simp only [lin,Prod.fst_add,Prod.snd_add,add_smul]
  abel

@[simp] lemma lin_a (t : M × M) : lin t a = t.1 := by simp [lin,a]
@[simp] lemma lin_b (t : M × M) : lin t b = t.2 := by simp [lin,b]
@[simp] lemma lin_zero (t : M × M) : lin t 0 = 0 := by simp [lin]

def HasPeriods (n : ℕ) (u : T → M) (t : M × M) :=
  ∀ x z, u (x+n • z) = u x + lin t z

def Winding (g : Geometry) (n : ℕ) (X : Bond → M) (t : M × M) :=
  ∃ u, u 0 = 0 ∧ Potential g X u ∧ HasPeriods n u t

lemma winding_exists {X : Bond → M} (hc : Closed g X) (hr : Repeats n X) :
    ∃ t, Winding g n X t := by
  obtain ⟨u,h0,hu⟩ := potential hc
  have shift (x z : T) : u (x+n • z) = u x + u (n • z) := by
    have hv : Potential g X (fun y => u (y+n • z) - u (n • z)) := by
      intro y i hi
      rw [← show X (y+n • z,i) = X (y,i) from hr i y z,hu _ i hi]
      simp only [inc,add_right_comm y (n • z)]
      abel
    exact sub_eq_iff_eq_add.mp (congrFun (hv.unique hu (by simp [h0])) x)
  let t := (u (n • a), u (n • b))
  refine ⟨t,u,h0,hu,fun x z => ?_⟩
  have h := axis_constant (fun y => u (n • y) - lin t y)
    (by intro y; rw [smul_add,shift,lin_add,lin_a]; simp [t])
    (by intro y; rw [smul_add,shift,lin_add,lin_b]; simp [t]) z
  simp only [smul_zero,h0,lin_zero,sub_zero,sub_eq_zero] at h
  rw [shift,h]

lemma winding_unique {X : Bond → M} {t s : M × M} (ht : Winding g n X t)
    (hs : Winding g n X s) : t = s := by
  obtain ⟨u,h0,hu,h⟩ := ht
  obtain ⟨v,k0,hv,k⟩ := hs
  obtain rfl := hu.unique hv (h0.trans k0.symm)
  exact Prod.ext (by simpa using (h 0 a).symm.trans (k 0 a))
    (by simpa using (h 0 b).symm.trans (k 0 b))

theorem same_winding {X Y : Bond → M} {t s : M × M} (ht : Winding g n X t)
    (hs : Winding g n Y s) :
    t = s ↔ ∃ v : T → M, Torus n v ∧ Potential g (X-Y) v := by
  obtain ⟨u,h0,hu,h⟩ := ht
  constructor
  · rintro rfl
    obtain ⟨w,_,hw,k⟩ := hs
    refine ⟨fun x => u x - w x,fun x z => by simp only [h x z,k x z,add_sub_add_right_eq_sub],
      fun x i hi => ?_⟩
    simp only [Pi.sub_apply,hu _ _ hi,hw _ _ hi,inc]
    abel
  · rintro ⟨v,hv,he⟩
    apply winding_unique _ hs
    refine ⟨fun x => u x - v x + v 0,by simp [h0],fun x i hi => ?_,fun x z => ?_⟩
    · have hx := he x i hi
      simp only [Pi.sub_apply,hu _ _ hi,inc] at hx
      have he' := sub_eq_iff_eq_add.mp hx
      rw [add_comm _ (Y (x,i))] at he'
      rw [eq_sub_iff_add_eq.mpr he'.symm]
      simp only [inc]
      abel
    · simp only [h x z,hv x z]; abel

lemma HasPeriods.repeats {u : T → M} {t : M × M} (h : HasPeriods n u t) :
    Repeats n (inc u) := by
  intro i x z
  simp only [inc,add_right_comm x (n • z),h _ z,add_sub_add_right_eq_sub]

theorem realize (g : Geometry) (hn : 0 < n) (t : M × M) :
    ∃ X, Repeats n X ∧ Closed g X ∧ Winding g n X t := by
  let u := fun x => lin t (block n x)
  have h : HasPeriods n u t := by
    intro x z
    have hh : block n (x+n • z) = block n x + z := by
      have hn' : (n : ℤ) ≠ 0 := by positivity
      ext <;> simp [block,nsmul_eq_mul,Int.add_mul_ediv_left _ _ hn']
    simp only [u,hh,lin_add]
  exact ⟨inc u,h.repeats,fun x i _ => circuit_inc _ _ _,u,by simp [u,block,lin],
    fun _ _ _ => rfl,h⟩

end Orientation.Ext.Periodic

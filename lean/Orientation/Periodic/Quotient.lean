import Orientation.Periodic.Primitive

/-! Rotation orbits of pinned configurations, including the seams and vertex gauge. -/
noncomputable section
open Real
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ}
abbrev fill (g : Geometry) (n : ℕ) := install g (.periodic n) 0
abbrev theta (g : Geometry) (n : ℕ) (p : Draw g (.periodic n)) :=
  angle g (.periodic n) (fill g n p)
abbrev proj (g : Geometry) (n : ℕ) (p : Draw g (.periodic n)) :=
  distortion g (.periodic n) (fill g n p)
variable {p q : Draw g (.periodic n)}

lemma pinned (p : Draw g (.periodic n)) : (fill g n p).1 0 = 0 := by
  simp [fill,install,reduce,mobile]

lemma fill_site {x : T} (hx : x ∈ mobile (.periodic n)) :
    (fill g n p).1 x = p.2 ⟨x,hx⟩ := by
  have hh : reduce (.periodic n) x = x := red_id (Finset.mem_erase.mp hx).2
  simp [fill,install,hh,hx]

lemma fill_edge {e : Bond} (he : e ∈ bonds g (.periodic n)) :
    (fill g n p).2 e = p.1 ⟨e,he⟩ := by
  have hh : rep (.periodic n) e = e := Prod.ext (red_id (Finset.mem_product.mp he).1) rfl
  simp [fill,install,hh,he]

lemma pack (g : Geometry) (hn : 0 < n) (u : T → V) (m : Bond → T)
    (h0 : u 0 = 0) (hu : Torus n u) (hm : Repeats n m) :
    ∃ p : Draw g (.periodic n), (fill g n p).1 = u ∧
      ∀ x, ∀ i ∈ dirs g, (fill g n p).2 (x,i) = m (x,i) := by
  let p : Draw g (.periodic n) := (fun e => m e,fun x => u x)
  refine ⟨p,?_,?_⟩
  · funext x
    rw [← (installed g p).1.red_eq x,← hu.red_eq x]
    by_cases hx : red n x = 0
    · rw [hx,pinned,h0]
    · exact fill_site (Finset.mem_erase.mpr ⟨hx,red_mem hn x⟩)
  · intro x i hi
    exact (((installed g p).2 i).red_eq x).symm.trans
      ((fill_edge (p := p) (e := (red n x,i)) (Finset.mem_product.mpr ⟨red_mem hn _,hi⟩)).trans
        ((hm i).red_eq x))

lemma rot_pos (g : Geometry) (hn : 0 < n) : 0 < rotNorm g (.periodic n) := by
  refine Finset.sum_pos' (fun e _ => sq_nonneg' _) ⟨(red n 0,0),
    Finset.mem_product.mpr ⟨red_mem hn _,dir0 g⟩,?_⟩
  cases g <;> norm_num [sq,dot,R,vector,J,point,phys,cart,a]

def Shift (g : Geometry) (s t : Config) (r : ℝ) := ∀ x, ∀ i ∈ dirs g,
  raw g t (x,i) = raw g s (x,i) + r • R g (x,i)

lemma spin_shift (hn : 0 < n) {s t : Config} {r : ℝ} (h : Shift g s t r) :
    angle g (.periodic n) t = angle g (.periodic n) s + r := by
  have he (e : Bond) (he : e ∈ bonds g (.periodic n)) :
      dot (raw g t e) (R g e) = dot (raw g s e) (R g e) + r * sq (R g e) := by
    rw [h e.1 e.2 (Finset.mem_product.mp he).2]
    simp [sq,dot]; ring
  simp only [angle,spin]
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,← Finset.mul_sum,add_div,
    show ∑ e ∈ bonds g (.periodic n), sq (R g e) = rotNorm g (.periodic n) from rfl,
    mul_div_cancel_right₀ _ (rot_pos g hn).ne']

lemma spin_proj (g : Geometry) (n : ℕ) (s : Config) :
    spin g (.periodic n) (distortion g (.periodic n) s) = 0 := by
  have he (e) : dot (distortion g (.periodic n) s e) (R g e) =
      dot (raw g s e) (R g e) - angle g (.periodic n) s * sq (R g e) := by
    simp [distortion,sq,dot]; ring
  unfold spin
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [angle,spin,rotNorm]
  generalize ∑ e ∈ bonds g (.periodic n), sq (R g e) = d
  by_cases hd : d = 0
  · simp [hd]
  · rw [div_mul_cancel₀ _ hd,sub_self,zero_div]

def Equivalent (p q : Draw g (.periodic n)) :=
  ∀ x, ∀ i ∈ dirs g, proj g n p (x,i) = proj g n q (x,i)

lemma shift_iff (hn : 0 < n) (r : ℝ) :
    Shift g (fill g n p) (fill g n q) r ↔
      Equivalent p q ∧ theta g n q = theta g n p + r := by
  constructor
  · intro h
    refine ⟨fun x i hi => ?_,spin_shift hn h⟩
    simp only [proj,distortion,spin_shift hn h,h x i hi,add_smul]
    abel
  · rintro ⟨h,ht⟩ x i hi
    have he := h x i hi
    unfold theta at ht
    simp only [proj,distortion,ht,add_smul] at he
    rw [← sub_add_cancel (raw g (fill g n q) _) (_ + r • R g (x,i)),← he]
    abel

lemma shift_lift {r : ℝ} (h : Shift g (fill g n p) (fill g n q) r) :
    ∃ m : T → T, Potential g ((fill g n p).2 - (fill g n q).2) m ∧
      ∀ x, lattice g (m x) = (physical g ((fill g n p).1 x) + r • turn g x) -
        physical g ((fill g n q).1 x) := by
  let X := (fill g n p).2 - (fill g n q).2
  let u := fun x => physical g ((fill g n p).1 x) + r • turn g x -
    physical g ((fill g n q).1 x)
  have hu : Potential g (fun e => lattice g (X e)) u := by
    intro x i hi
    have he := h x i hi
    let U := fun y => physical g ((fill g n p).1 y)
    let W := fun y => physical g ((fill g n q).1 y)
    change inc W (x,i) - lattice g ((fill g n q).2 (x,i)) =
      inc U (x,i) - lattice g ((fill g n p).2 (x,i)) + r • turn g (step i) at he
    simp only [X,Pi.sub_apply,map_sub,u,inc,map_add,smul_add]
    rw [show lattice g ((fill g n p).2 (x,i)) =
        inc U (x,i) + r • turn g (step i) - (inc W (x,i) - lattice g ((fill g n q).2 (x,i))) by
          rw [he]; abel]
    simp only [U,W,inc]; abel
  have hc : Closed g X := by
    intro x i hi
    apply lattice_injective g
    simpa [circuit,apply_ite (lattice g)] using hu.closed x i hi
  obtain ⟨m,h0,hm⟩ := potential hc
  have hv : Potential g (fun e => lattice g (X e)) (fun x => lattice g (m x)) := by
    intro x i hi
    simp only [hm x i hi,inc,map_sub]
  exact ⟨m,hm,congrFun (hv.unique hu (by simp [h0,pinned]))⟩

lemma shift_integer (hn : 0 < n) {r : ℝ} (h : Shift g (fill g n p) (fill g n q) r) :
    ∃ k : ℤ, r = k * period g n := by
  obtain ⟨m,_,hm⟩ := shift_lift h
  apply (primitive_step g hn r).mp
  intro z
  refine ⟨m (0+n • z),?_⟩
  change lattice g _ = _
  have hp : (fill g n p).1 (0+n • z) = 0 := ((installed g p).1 0 z).trans (pinned _)
  have hq : (fill g n q).1 (0+n • z) = 0 := ((installed g q).1 0 z).trans (pinned _)
  rw [hm,hp,hq,map_zero,zero_add,sub_zero,zero_add,map_nsmul,mul_smul,Nat.cast_smul_eq_nsmul]

def floors (v : V) : T := (⌊v.1⌋,⌊v.2⌋)
lemma floors_add (v : V) (m : T) : floors (v + embed m) = floors v + m := by
  ext <;> simp [floors,embed,Int.floor_add_intCast]
lemma floors_zero {v : V} (h : v ∈ unitCell) : floors v = 0 :=
  Prod.ext (Int.floor_eq_zero_iff.mpr h.1) (Int.floor_eq_zero_iff.mpr h.2)

theorem shift_unique (hp : p.2 ∈ cell _) (hq : q.2 ∈ cell _)
    (h : Shift g (fill g n p) (fill g n q) 0) : p = q := by
  obtain ⟨m,hm,he⟩ := shift_lift h
  have hx (x) : (fill g n p).1 x = (fill g n q).1 x + embed (m x) := by
    apply phys_injective g
    rw [map_add,show physical g (embed (m x)) = lattice g (m x) from rfl,he,zero_smul]
    abel
  have hf (s : Draw g (.periodic n)) (hs : s.2 ∈ cell _) (x) :
      floors ((fill g n s).1 x) = 0 := by
    simp only [fill,install]
    split
    · exact floors_zero (hs _)
    · simp [floors]
  have hz (x) : m x = 0 := by
    simpa only [hx x,floors_add,hf q hq,zero_add] using hf p hp x
  apply Prod.ext
  · funext e
    rw [← fill_edge e.property,← fill_edge e.property]
    have h' := hm e.val.1 e.val.2 (Finset.mem_product.mp e.property).2
    simpa [inc,hz,sub_eq_zero] using h'
  · funext x
    rw [← fill_site x.property,← fill_site x.property,hx,hz,map_zero,add_zero]

theorem shift_exists (hn : 0 < n) (p : Draw g (.periodic n)) (k : ℤ) :
    ∃ q : Draw g (.periodic n), q.2 ∈ cell _ ∧
      Shift g (fill g n p) (fill g n q) (k * period g n) := by
  let s := fill g n p
  let d := fun x => ((k:ℝ)/n) • embed (generator g x)
  let v := fun x => s.1 x + d x
  let m := fun x => floors (v x)
  let u := fun x => v x - embed (m x)
  have hshift (x z) : v (x+n • z) = v x + embed (lin (skewPair g k) z) := by
    have hs : s.1 (x+n • z) = s.1 x := (installed g p).1 x z
    simp only [v,d,hs,map_add,map_nsmul,smul_add,skew_lin,map_zsmul,add_assoc]
    rw [← Nat.cast_smul_eq_nsmul ℝ,← mul_smul,div_mul_cancel₀ _ (by positivity),
      Int.cast_smul_eq_zsmul]
  have hm : HasPeriods n m (skewPair g k) := by
    intro x z
    simp only [m,hshift,floors_add]
  have hu : Torus n u := by
    intro x z
    simp only [u,hshift,hm x z,map_add,add_sub_add_right_eq_sub]
  have h0 : u 0 = 0 := by simp [u,m,v,s,pinned,d,floors,embed]
  have ht : Repeats n (s.2 - inc m) := by
    intro i x z
    exact congrArg₂ (· - ·) ((installed g p).2 i x z) (hm.repeats i x z)
  obtain ⟨q,hq,he⟩ := pack g hn _ _ h0 hu ht
  refine ⟨q,fun x => ?_,fun x i hi => ?_⟩
  · rw [← fill_site x.property,hq]
    exact ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩
  · have hd (x) : physical g (d x) = (k * period g n) • turn g x := by
      change physical g (((k:ℝ)/n) • embed (generator g x)) = _
      rw [map_smul,show physical g (embed (generator g x)) = lattice g (generator g x) from rfl,
        generator_eq,← mul_smul,show (k:ℝ)/n * scale g = k * period g n by
          unfold scale period; ring]
    change inc (fun x => physical g ((fill g n q).1 x)) (x,i) -
      lattice g ((fill g n q).2 (x,i)) = inc (fun x => physical g (s.1 x)) (x,i) -
      lattice g (s.2 (x,i)) + _ • turn g (step i)
    rw [hq,he x i hi]
    simp only [inc,u,v,map_add,map_sub,hd,smul_add,Pi.sub_apply,
      show ∀ z, physical g (embed z) = lattice g z from fun _ => rfl]
    abel

theorem window_unique (hn : 0 < n) (p : Draw g (.periodic n)) :
    ∃! q : Draw g (.periodic n), q.2 ∈ cell _ ∧ q ∈ window g (.periodic n) ∧ Equivalent p q := by
  let d := period g n
  have hd : 0 < d := period_pos g hn
  let k := -⌊theta g n p / d⌋
  obtain ⟨q,hq,h⟩ := shift_exists hn p k
  obtain ⟨he,ht⟩ := (shift_iff hn _).mp h
  have win : theta g n q ∈ Set.Ico 0 d := by
    have hh : theta g n q = Int.fract (theta g n p / d) * d := by
      rw [ht,Int.fract,sub_mul,div_mul_cancel₀ _ hd.ne']
      simp [k,d,sub_eq_add_neg]
    rw [hh]
    exact ⟨mul_nonneg (Int.fract_nonneg _) hd.le,mul_lt_of_lt_one_left hd (Int.fract_lt_one _)⟩
  refine ⟨q,⟨hq,win,he⟩,?_⟩
  rintro t ⟨hc,hw,het⟩
  change theta g n t ∈ Set.Ico 0 d at hw
  have eqv : Equivalent t q := fun x i hi => (het x i hi).symm.trans (he x i hi)
  have hs := (shift_iff (p := t) (q := q) hn (theta g n q - theta g n t)).mpr
    ⟨eqv,by abel⟩
  obtain ⟨j,hj⟩ := shift_integer hn hs
  change _ = (j:ℝ) * d at hj
  have h1 : (-1:ℝ) < j := lt_of_mul_lt_mul_right (by linarith [win.1,hw.2]) hd.le
  have h2 : (j:ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [win.2,hw.1]) hd.le
  norm_cast at h1 h2
  apply shift_unique hc hq
  simpa [hj,show j = 0 by omega] using hs

end Orientation.Ext.Periodic

import Orientation.General.Box.Physical

/-! The embedded triangular springs use a subset of the physical bonds.
On the other bonds the full elastic energy remains available. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid
variable (G : Grid) (g : Geometry)

lemma projected_mem (e : Edge) (he : e ∈ G.E) : G.projectedBond e ∈ bonds g G.dom := by
  obtain ⟨x,i⟩ := e
  have hx : x ∈ box G.n := (mem_product.mp he).1
  unfold projectedBond dom
  split
  · refine mem_product.mpr ⟨Periodic.red_mem G.pos _,?_⟩
    fin_cases i <;> simp [rep,Periodic.dir0,Periodic.dir1,Periodic.dir2]
  · simp only [box,mem_product,mem_Ico] at hx
    fin_cases i <;> simp [rep,reduce,bonds,Periodic.dir0,Periodic.dir1,Periodic.dir2,box,a,b,step] <;>
      omega

lemma projected_inj : Set.InjOn G.projectedBond G.E := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy hh
  have hi : i = j := Fin.ext (congrArg (fun e : Bond => e.2.val) hh)
  subst j
  have hx' := G.red_mem (x := x) (mem_product.mp hx).1
  have hy' := G.red_mem (x := y) (mem_product.mp hy).1
  fin_cases i
  · simpa [projectedBond,rep,hx',hy'] using hh
  · simpa [projectedBond,rep,hx',hy'] using hh
  · have ht : reduce G.dom (x+a) = reduce G.dom (y+a) := congrArg Prod.fst hh
    have h' := congrArg (fun z => reduce G.dom (z + -a)) ht
    simp only [red_add,add_neg_cancel_right,hx',hy'] at h'
    rw [h']

def stiffness (ν : Dir → ℝ) (i : Dir) :=
  (if g = .tri then (1:ℝ) else ν i) / sq (vector g i)
def Buffers (ν : Dir → ℝ) (d : ℝ) := 1 ≤ d ∧ ∀ i, 10/d ≤ stiffness g ν i

variable {g} {ν : Dir → ℝ} {d β : ℝ}
lemma buffers (hν : springOK g ν) : ∃ d, Buffers g ν d := by
  have hp (i : Dir) : 0 < stiffness g ν i := by
    refine div_pos ?_ (Periodic.vector_sq_pos g i)
    cases g
    · simp
    · exact hν rfl i
  obtain ⟨i,_,hi⟩ := exists_min_image univ (stiffness g ν) univ_nonempty
  let d := max 1 (10 / stiffness g ν i)
  have hd : 1 ≤ d := le_max_left _ _
  refine ⟨d,hd,fun j => le_trans ?_ (hi j (mem_univ _))⟩
  rw [div_le_iff₀ (by linarith : 0 < d),mul_comm]
  exact (div_le_iff₀ (hp i)).mp (le_max_right _ _)

def reserveAt (g : Geometry) (ν : Dir → ℝ) (d : ℝ) (e : Bond) :=
  √(stiffness g ν e.2 - if e ∈ G.E.image G.projectedBond then (factor g)^2/d else 0)

lemma reserve_sq (hd : Buffers g ν d) (e : Bond) :
    G.reserveAt g ν d e ^ 2 = stiffness g ν e.2 -
      (if e ∈ G.E.image G.projectedBond then (factor g)^2/d else 0) ∧
    1/d ≤ G.reserveAt g ν d e ^ 2 := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hh : 1/d ≤ stiffness g ν e.2 -
      (if e ∈ G.E.image G.projectedBond then (factor g)^2/d else 0) := by
    split
    · have h : (factor g)^2 ≤ 9 := by cases g <;> norm_num [factor]
      linarith only [hd.2 e.2,div_le_div_of_nonneg_right h hp.le,
        show 10/d = 9/d + 1/d by ring]
    · rw [sub_zero]
      exact (div_le_div_of_nonneg_right (by norm_num) hp.le).trans (hd.2 _)
  unfold reserveAt
  rw [Real.sq_sqrt (le_trans (by positivity) hh)]
  exact ⟨rfl,hh⟩

def rest (ν : Dir → ℝ) (d : ℝ) (p : G.Sample g) (e : Bond) :=
  G.reserveAt g ν d e * G.extn g p e

lemma rest_sub (p q : G.Sample g) (e : Bond) :
    G.rest ν d (p-q) e = G.rest ν d p e - G.rest ν d q e := by
  rw [rest,extn_sub,mul_sub]; rfl

lemma extn_proj (p : G.Sample g) (e : Bond) :
    dot (vector g e.2) (distortion g G.dom (G.fill g p) e) = G.extn g p e := by
  simp [extn,distortion,R,dot,J]; ring

lemma spring_sq (hν : springOK g ν) (p : G.Sample g) (e : Bond) :
    projection g (if g = .tri then fun _ => 1 else ν) e.2
      (distortion g G.dom (G.fill g p) e) ^ 2 = stiffness g ν e.2 * G.extn g p e ^ 2 := by
  have hh : 0 < (if g = .tri then (1:ℝ) else ν e.2) := by
    cases g
    · simp
    · exact hν rfl _
  rw [projection,extn_proj,ite_apply,div_pow,mul_pow,Real.sq_sqrt hh.le,
    Real.sq_sqrt (sq_nonneg' _),stiffness]
  ring

lemma split_elastic (hν : springOK g ν) (hd : Buffers g ν d) (p q : G.Sample g) :
    localElastic g G.dom (springs g ν) (distortion g G.dom (G.fill g (p-q))) =
      (1/d) * G.normForm (G.values (G.liftedX g p)-G.values (G.liftedX g q)) / 2 +
      (∑ e ∈ bonds g G.dom, G.rest ν d (p-q) e ^ 2) / 2 := by
  let U := G.E.image G.projectedBond
  have hs : U ⊆ bonds g G.dom := image_subset_iff.mpr (G.projected_mem g)
  have he : (1/d) * G.normForm (G.values (G.liftedX g p)-G.values (G.liftedX g q)) =
      ∑ e ∈ bonds g G.dom, (if e ∈ U then (factor g)^2/d else 0) * G.extn g (p-q) e ^ 2 := by
    simp_rw [ite_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,normForm_eq]
    unfold U
    rw [sum_image G.projected_inj,← sum_attach G.E (fun e =>
      (factor g)^2/d * G.extn g (p-q) (G.projectedBond e)^2),mul_sum]
    apply sum_congr rfl
    intro e _
    simp only [Pi.sub_apply,values,projection_eq,extn_sub]
    ring
  rw [he,← add_div,← sum_add_distrib,springs,localElastic]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [spring_sq G hν,rest,mul_pow,(G.reserve_sq hd e).1]
  unfold U
  ring

lemma stress_bound (hd : Buffers g ν d) (hb : 0 < β) (s : Bond → ℝ) :
    (∑ e ∈ bonds g G.dom, (s e / G.reserveAt g ν d e)^2)/(2*β) ≤
      d/β * ∑ e ∈ bonds g G.dom, s e ^ 2 := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hs : (∑ e ∈ bonds g G.dom, (s e / G.reserveAt g ν d e)^2) ≤
      d * ∑ e ∈ bonds g G.dom, s e ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    have hh := (G.reserve_sq hd e).2
    rw [div_pow,div_le_iff₀ (lt_of_lt_of_le (by positivity) hh)]
    have hu := (div_le_iff₀ hp).mp hh
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (s e))]
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
    show d * _ * (2*β) / β = 2 * (d * ∑ e ∈ bonds g G.dom, s e ^ 2) by field_simp]
  linarith only [hs,show 0 ≤ ∑ e ∈ bonds g G.dom, (s e / G.reserveAt g ν d e)^2 from
    sum_nonneg fun _ _ => sq_nonneg _]

end Orientation.Ext.Grid

import Orientation.Periodic.Gradient
import Orientation.General.Energy

/-! Periodic Korn on the orthogonal complement of the rotation. We keep
the squared norms of the constant and gradient parts separate. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {u : T → V} {X : Field} {F : T →+ V}

def Split (g : Geometry) (X : Field) (u : T → V) (F : T →+ V) :=
  ∀ x, ∀ i ∈ dirs g, X (x,i) = inc u (x,i) + F (step i)

theorem split_closed (hn : 0 < n) (hc : Closed g X) (hr : Repeats n X) :
    ∃ u F, Torus n u ∧ u 0 = 0 ∧ Split g X u F := by
  obtain ⟨t,ht⟩ := winding_exists hc hr
  obtain ⟨u,hu,h0,he⟩ := real_split hn ht
  let f : T →+ V := ⟨⟨lin t,lin_zero t⟩,lin_add t⟩
  exact ⟨u,(n:ℝ)⁻¹ • f,hu,h0,he⟩

lemma card_box (n : ℕ) : (box n).card = n^2 := by
  simp [box,Int.card_Ico,pow_two]

lemma Split.norm (h : Split g X u F) (hn : 0 < n) (hu : Torus n u) :
    normSq g n X = normSq g n (inc u) + (n:ℝ)^2 * ∑ i ∈ dirs g, sq (F (step i)) := by
  rw [normSq_dirs,normSq_dirs,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he (x) : sq (X (x,i)) = sq (inc u (x,i)) +
      2 * dot (F (step i)) (inc u (x,i)) + sq (F (step i)) := by
    rw [h x i hi]; simp [sq,dot]; ring
  simp only [he,sum_add_distrib,← mul_sum,sum_dot_inc hn hu,sum_const,card_box,
    nsmul_eq_mul,Nat.cast_pow,mul_zero,add_zero]

lemma Split.extension (h : Split g X u F) (hn : 0 < n) (hu : Torus n u) :
    extSq g n X = extSq g n (inc u) +
      (n:ℝ)^2 * ∑ i ∈ dirs g, dot (vector g i) (F (step i)) ^ 2 := by
  rw [extSq_dirs,extSq_dirs,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he (x) : dot (vector g i) (X (x,i)) ^ 2 =
      dot (vector g i) (inc u (x,i)) ^ 2 +
      (2 * dot (vector g i) (F (step i))) * dot (vector g i) (inc u (x,i)) +
      dot (vector g i) (F (step i)) ^ 2 := by
    rw [h x i hi]; simp [dot]; ring
  simp only [he,sum_add_distrib,← mul_sum,sum_dot_inc hn hu,sum_const,card_box,
    nsmul_eq_mul,Nat.cast_pow,mul_zero,add_zero]

lemma Split.rotation (h : Split g X u F) (hn : 0 < n) (hu : Torus n u)
    (hs : spin g (.periodic n) X = 0) :
    ∑ i ∈ dirs g, dot (F (step i)) (J (vector g i)) = 0 := by
  have he (i) (hi : i ∈ dirs g) :
      ∑ x ∈ box n, dot (X (x,i)) (R g (x,i)) =
        (n:ℝ)^2 * dot (F (step i)) (J (vector g i)) := by
    have hh (x) : dot (X (x,i)) (R g (x,i)) =
        dot (J (vector g i)) (inc u (x,i)) + dot (F (step i)) (J (vector g i)) := by
      rw [h x i hi]; simp [R,dot]; ring
    simp only [hh,sum_add_distrib,sum_dot_inc hn hu,sum_const,card_box,
      nsmul_eq_mul,Nat.cast_pow,zero_add]
  rw [spin,div_eq_zero_iff] at hs
  have hs' := hs.resolve_right (rot_pos g hn).ne'
  rw [bonds,sum_product,sum_comm,sum_congr rfl he,← mul_sum] at hs'
  exact (mul_eq_zero.mp hs').resolve_left (by positivity)

/- The triangular identity is the symmetric/skew decomposition in the
physical basis. The three squared projections include the trace term. -/
private lemma tri_identity (r s : V) :
    3 * (sq r + sq s + sq (s-r)) =
    6 * (dot (1,0) r ^ 2 + dot (1/2,√3/2) s ^ 2 + dot (-1/2,√3/2) (s-r) ^ 2) -
      3/4 * (√3 * r.1 + 2*s.2 - r.2)^2 +
      (dot r (J (1,0)) + dot s (J (1/2,√3/2)) + dot (s-r) (J (-1/2,√3/2)))^2 := by
  simp only [sq,dot,J,Prod.fst_sub,Prod.snd_sub]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private lemma square_identity (r s : V) :
    6 * (sq r + sq s + sq (s-r) + sq (r+s)) =
    18 * (dot (1,0) r ^ 2 + dot (0,1) s ^ 2 + dot (-1,1) (s-r) ^ 2 + dot (1,1) (r+s) ^ 2) -
      36 * (r.1+s.2)^2 - 27 * (s.1+r.2)^2 +
      (dot r (J (1,0)) + dot s (J (0,1)) + dot (s-r) (J (-1,1)) + dot (r+s) (J (1,1)))^2 := by
  simp [sq,dot,J]; ring

lemma constant_korn (g : Geometry) (F : T →+ V)
    (hs : ∑ i ∈ dirs g, dot (F (step i)) (J (vector g i)) = 0) :
    ∑ i ∈ dirs g, sq (F (step i)) ≤
      3 * ∑ i ∈ dirs g, dot (vector g i) (F (step i)) ^ 2 := by
  cases g
  · have h0 : vector .tri 0 = (1,0) := (tri_dir (0,0)).trans (dir₀ _)
    have h1 : vector .tri 1 = (1/2,√3/2) := (tri_dir (0,1)).trans (dir₁ _)
    have h2 : vector .tri 2 = (-1/2,√3/2) := (tri_dir (0,2)).trans (dir₂ _)
    simp only [sum_three,step0,step1,step2,map_sub,h0,h1,h2] at hs ⊢
    have h := tri_identity (F a) (F b)
    rw [hs] at h
    linarith only [h,sq_nonneg (√3 * (F a).1 + 2*(F b).2 - (F a).2),
      sq_nonneg (dot (1,0) (F a)),sq_nonneg (dot (1/2,√3/2) (F b)),
      sq_nonneg (dot (-1/2,√3/2) (F b-F a))]
  · simp only [sum_four,step0,step1,step2,step3,map_sub,map_add,Square.vector₀,Square.vector₁,
      Square.vector₂,Square.vector₃] at hs ⊢
    have h := square_identity (F a) (F b)
    rw [hs] at h
    linarith only [h,sq_nonneg ((F a).1+(F b).2),sq_nonneg ((F b).1+(F a).2)]

theorem korn (hn : 0 < n) (hc : Closed g X) (hr : Repeats n X)
    (hs : spin g (.periodic n) X = 0) :
    normSq g n X ≤ 18 * extSq g n X := by
  obtain ⟨u,F,hu,_,h⟩ := split_closed hn hc hr
  have hk := constant_korn g F (h.rotation hn hu hs)
  rw [h.norm hn hu,h.extension hn hu,mul_add (18:ℝ)]
  refine add_le_add (gradient_korn g hn hu) ?_
  rw [mul_left_comm (18:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact hk.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (sum_nonneg fun _ _ => sq_nonneg _))

lemma vector_sq_pos (g : Geometry) (i : Dir) : 0 < sq (vector g i) := by
  refine lt_of_le_of_ne (sq_nonneg' _) (fun h => ?_)
  have he : lattice g (step i) = lattice g 0 := (sq_eq_zero.mp h.symm).trans (map_zero _).symm
  have := lattice_injective g he
  fin_cases i <;> norm_num [a,b,Prod.ext_iff] at this

def stiffnessCost (g : Geometry) (ν : Dir → ℝ) :=
  1 + ∑ i ∈ dirs g, sq (vector g i) / (if g = .tri then 1 else ν i)

lemma stiffnessCost_pos {ν : Dir → ℝ} (hν : springOK g ν) : 0 < stiffnessCost g ν := by
  refine add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg' _) ?_)
  cases g
  · simp
  · exact (hν rfl i).le

lemma spring_bound {ν : Dir → ℝ} (hν : springOK g ν) (n : ℕ) (X : Field) :
    extSq g n X ≤ (2 * stiffnessCost g ν) * localElastic g (.periodic n) (springs g ν) X := by
  let w := if g = .tri then (fun _ : Dir => (1:ℝ)) else ν
  have hw (i) : 0 < w i := by
    cases g
    · simp [w]
    · exact hν rfl i
  change _ ≤ 2 * stiffnessCost g ν * ((∑ e ∈ bonds g (.periodic n),
    projection g w e.2 (X e) ^ 2) / 2)
  rw [show ∀ t : ℝ, 2 * stiffnessCost g ν * (t / 2) = stiffnessCost g ν * t by
    intro t; ring,mul_sum]
  apply sum_le_sum
  intro e he
  have hi : e.2 ∈ dirs g := (mem_product.mp he).2
  have hb : sq (vector g e.2) / w e.2 ≤ stiffnessCost g ν := by
    have hh := single_le_sum (s := dirs g) (f := fun i => sq (vector g i) / w i)
      (fun i _ => div_nonneg (sq_nonneg' _) (hw i).le) hi
    unfold stiffnessCost
    simp only [w,ite_apply] at hh ⊢
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  rw [projection,div_pow,mul_pow,Real.sq_sqrt (hw _).le,Real.sq_sqrt (sq_nonneg' _)]
  have hp := vector_sq_pos g e.2
  have hq := hw e.2
  exact le_of_eq (by field_simp)

theorem spring_korn {ν : Dir → ℝ} (hν : springOK g ν) (hn : 0 < n)
    (hc : Closed g X) (hr : Repeats n X) (hs : spin g (.periodic n) X = 0) :
    normSq g n X ≤ 36 * stiffnessCost g ν * localElastic g (.periodic n) (springs g ν) X := by
  linarith only [korn hn hc hr hs,spring_bound hν n X]

end Orientation.Ext.Periodic

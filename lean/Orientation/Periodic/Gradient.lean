import Orientation.Periodic.Relaxation
import Orientation.Square.Korn

/-! The periodic gradient Korn inequality. The area term cancels across
the seams, so no boundary correction or frequency cutoff is needed. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Periodic

variable {n : ℕ} {u : T → V}

def normSq (g : Geometry) (n : ℕ) (X : Field) :=
  ∑ e ∈ bonds g (.periodic n), sq (X e)

def extSq (g : Geometry) (n : ℕ) (X : Field) :=
  ∑ e ∈ bonds g (.periodic n), dot (vector g e.2) (X e) ^ 2

lemma normSq_nonneg (g : Geometry) (n : ℕ) (X : Field) : 0 ≤ normSq g n X :=
  sum_nonneg fun _ _ => sq_nonneg' _

lemma extSq_nonneg (g : Geometry) (n : ℕ) (X : Field) : 0 ≤ extSq g n X :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma torus_inc {M : Type} [AddCommGroup M] {f : T → M} (h : Torus n f) :
    Repeats n (inc f) := by
  intro i x z
  simp only [inc,add_right_comm x (n • z),h _ z]

lemma inc_bond (u : T → V) (e : Edge) : inc u (Square.bond e) = d u e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> norm_num [d,inc,tail,head,show x+a+(b-a) = x+b by abel]

lemma tri_dir (e : Edge) : vector .tri (Square.bond e).2 = dir e :=
  Square.dir_bond e

private def rows (n : ℕ) (f : Edge → ℝ) :=
  ∑ x ∈ box n, ∑ i : Fin 3, f (x,i)

private lemma periodic_incidence (hn : 0 < n) (L M : Edge → ℝ)
    (hl : Torus n fun x => L (x,1)) (hm : Torus n fun x => M (x,0)) :
    (∑ x ∈ box n, (incidence L M (x,true) + incidence L M (x,false))) =
      rows n L - rows n M := by
  simp only [incidence,rows,Bool.false_eq_true,↓reduceIte,Fin.sum_univ_three,
    sum_sub_distrib,sum_add_distrib]
  rw [sum_shift hn hl a,sum_shift hn hm b]
  abel

private lemma excess_periodic (hu : Torus n u) (i : Fin 3) :
    Torus n fun x => excess (d u) (x,i) := by
  intro x z
  fin_cases i <;> norm_num [excess,P,d,tail,head,-nsmul_eq_mul,add_right_comm x (n • z),hu _ z]

private lemma area_periodic (hu : Torus n u) (i : Fin 3) :
    Torus n fun x => area u (x,i) := by
  intro x z
  fin_cases i <;> norm_num [area,d,tail,head,-nsmul_eq_mul,add_right_comm x (n • z),hu _ z]

private lemma rows_excess (hn : 0 < n) (hu : Torus n u) : rows n (excess (d u)) ≤ 0 := by
  let E := excess (d u)
  have h := sum_le_sum (s := box n) (fun x _ =>
    add_le_add (local_korn u (x,true)) (local_korn u (x,false)))
  have hm : Torus n fun x => (-E) (x,0) := fun x z =>
    congrArg Neg.neg (excess_periodic hu 0 x z)
  change (∑ x ∈ box n, (incidence E (-E) (x,true) + incidence E (-E) (x,false))) ≤
    ∑ x ∈ box n, (incidence (area u) (area u) (x,true) + incidence (area u) (area u) (x,false)) at h
  rw [periodic_incidence hn _ _ (excess_periodic hu _) hm,
    periodic_incidence hn _ _ (area_periodic hu _) (area_periodic hu _),sub_self,
    show rows n (-E) = -rows n E by simp [rows]] at h
  change rows n E ≤ 0
  linarith

lemma sum_three (f : Dir → ℝ) :
    ∑ i ∈ dirs .tri, f i = f 0 + f 1 + f 2 := by
  norm_num [dirs]
  ring

private lemma rows_tri (hn : 0 < n) {f : Bond → ℝ} (hf : Torus n fun x => f (x,2)) :
    rows n (fun e => f (Square.bond e)) = ∑ e ∈ bonds .tri (.periodic n), f e := by
  rw [bonds,sum_product]
  simp only [rows,Fin.sum_univ_three,Square.bond₀,Square.bond₁,Square.bond₂,sum_three,
    sum_add_distrib]
  rw [sum_shift hn hf a]

lemma tri_gradient (hn : 0 < n) (hu : Torus n u) :
    normSq .tri n (inc u) ≤ 4 * extSq .tri n (inc u) := by
  let f := fun e : Bond => sq (inc u e) - 4 * dot (vector .tri e.2) (inc u e) ^ 2
  have hf : Torus n fun x => f (x,2) := by
    intro x z
    simp only [f,show inc u (x+n • z,2) = inc u (x,2) from torus_inc hu 2 x z]
  have he : excess (d u) = fun e => f (Square.bond e) := by
    funext e
    simp only [excess,P,f,inc_bond,tri_dir]
  have h := rows_excess hn hu
  rw [he,rows_tri hn hf] at h
  unfold f at h
  rw [sum_sub_distrib,← mul_sum] at h
  exact sub_nonpos.mp h

lemma normSq_dirs (g : Geometry) (n : ℕ) (X : Field) :
    normSq g n X = ∑ i ∈ dirs g, ∑ x ∈ box n, sq (X (x,i)) := by
  rw [normSq,bonds,sum_product,sum_comm]

lemma extSq_dirs (g : Geometry) (n : ℕ) (X : Field) :
    extSq g n X = ∑ i ∈ dirs g, ∑ x ∈ box n, dot (vector g i) (X (x,i)) ^ 2 := by
  rw [extSq,bonds,sum_product,sum_comm]

lemma sum_four (f : Dir → ℝ) :
    ∑ i ∈ dirs .square, f i = f 0 + f 1 + f 2 + f 3 := by
  simp only [dirs,reduceCtorEq,↓reduceIte,Fin.sum_univ_four]

lemma diagonal_bound (hn : 0 < n) (hu : Torus n u) :
    normSq .square n (inc u) ≤ 3 * normSq .tri n (inc u) := by
  have h := sum_le_sum (s := box n) (fun x _ =>
    show sq (inc u (x,3)) ≤ 2 * sq (inc u (x,0)) + 2 * sq (inc u (x+a,1)) by
      rw [Square.path_diag (circuit_inc u)]
      exact Square.sq_add_le _ _)
  have h₁ : Torus n fun x => sq (inc u (x,1)) := fun x z => congrArg sq (torus_inc hu 1 x z)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_shift hn h₁ a] at h
  rw [normSq_dirs,normSq_dirs,sum_four,sum_three]
  linarith [show 0 ≤ ∑ x ∈ box n, sq (inc u (x,2)) from sum_nonneg fun _ _ => sq_nonneg' _]

lemma square_gradient (hn : 0 < n) (hu : Torus n u) :
    normSq .square n (inc u) ≤ 18 * extSq .square n (inc u) := by
  let v := fun x => Square.invT (u x)
  have hv : Torus n v := fun x z => congrArg Square.invT (hu x z)
  have he (e : Bond) : inc v e = Square.invT (inc u e) := by
    ext <;> simp [v,inc,Square.invT]
    ring
  have h₁ : 2 * normSq .tri n (inc u) ≤ 3 * normSq .tri n (inc v) := by
    rw [normSq,normSq,mul_sum,mul_sum]
    apply sum_le_sum
    intro e _
    rw [he]
    exact Square.invT_sq _
  have h₂ : extSq .tri n (inc v) ≤ extSq .square n (inc u) := by
    have he' (i : Dir) (x : T) :
        dot (vector .tri i) (inc v (x,i)) = dot (vector .square i) (inc u (x,i)) := by
      rw [he]
      exact Square.invT_dot _ _
    rw [extSq_dirs,extSq_dirs]
    simp_rw [he']
    apply sum_le_sum_of_subset_of_nonneg (by simp [dirs])
    exact fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h₁,h₂,diagonal_bound hn hu,tri_gradient hn hv]

theorem gradient_korn (g : Geometry) (hn : 0 < n) (hu : Torus n u) :
    normSq g n (inc u) ≤ 18 * extSq g n (inc u) := by
  cases g
  · linarith [tri_gradient hn hu,extSq_nonneg .tri n (inc u)]
  · exact square_gradient hn hu

end Orientation.Ext.Periodic

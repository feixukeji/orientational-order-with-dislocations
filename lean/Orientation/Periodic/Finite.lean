import Orientation.Periodic.Green

/-! Finite-cell versions of periodic Korn and Green. A field given on the
fundamental box is read through `rep`; the right hand side uses its original
spring energy. Closedness only has to be checked on the n² cells. -/
noncomputable section
open Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {X : Field} {ν : Dir → ℝ}
  {x y z : T} {p : Path}

def periodize (n : ℕ) (X : Field) : Field := X ∘ rep (.periodic n)

def removeSpin (g : Geometry) (n : ℕ) (X : Field) : Field :=
  fun e => X e - spin g (.periodic n) X • R g e

def ClosedBox (g : Geometry) (n : ℕ) (X : Field) :=
  ∀ x ∈ box n, ∀ i ∈ triangles g, circuit (periodize n X) x i = 0

lemma periodize_repeats (n : ℕ) (X : Field) : Repeats n (periodize n X) := by
  intro i x z
  change X (red n (x+n • z),i) = X (red n x,i)
  rw [red_shift]

lemma Repeats.periodize_eq (h : Repeats n X) : periodize n X = X := by
  funext e
  exact (h e.2).red_eq e.1

lemma periodize_on {e : Bond} (he : e ∈ bonds g (.periodic n)) :
    periodize n X e = X e := by
  change X (red n e.1,e.2) = _
  rw [red_id (mem_product.mp he).1]

lemma ClosedBox.closed (h : ClosedBox g n X) (hn : 0 < n) : Closed g (periodize n X) := by
  intro x i hi
  have hh : Torus n (fun y => circuit (periodize n X) y i) := by
    intro y t
    have he (w : T) (j : Dir) : periodize n X (w+n • t,j) = periodize n X (w,j) :=
      periodize_repeats n X j w t
    simp only [circuit,add_right_comm y (n • t),he]
  exact (hh.red_eq x).symm.trans (h _ (red_mem hn _) i hi)

lemma Repeats.remove (h : Repeats n X) (g : Geometry) : Repeats n (removeSpin g n X) := by
  intro i x z
  exact congrArg (fun w => w - spin g (.periodic n) X • R g (x,i)) (h i x z)

lemma remove_circuit (g : Geometry) (n : ℕ) (X : Field) (x : T) (i : Dir) :
    circuit (removeSpin g n X) x i = circuit X x i := by
  let f := fun x => spin g (.periodic n) X • turn g x
  have he (e) : removeSpin g n X e = X e - inc f e := by
    change X e - spin g (.periodic n) X • turn g (step e.2) = _
    simp only [inc,f,map_add,smul_add,add_sub_cancel_left]
  have h0 := circuit_inc f x i
  calc
    _ = circuit X x i - circuit (inc f) x i := by
      fin_cases i <;> norm_num [circuit,he] <;> abel
    _ = _ := by rw [h0,sub_zero]

lemma Closed.remove (h : Closed g X) (n : ℕ) : Closed g (removeSpin g n X) := by
  intro x i hi
  rw [remove_circuit,h x i hi]

lemma remove_spin (g : Geometry) (hn : 0 < n) (X : Field) :
    spin g (.periodic n) (removeSpin g n X) = 0 := by
  have he (e) : dot (removeSpin g n X e) (R g e) =
      dot (X e) (R g e) - spin g (.periodic n) X * sq (R g e) := by
    simp [removeSpin,sq,dot]; ring
  unfold spin
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,show ∑ e ∈ bonds g (.periodic n), sq (R g e) =
    rotNorm g (.periodic n) from rfl,spin,div_mul_cancel₀ _ (rot_pos g hn).ne',sub_self,zero_div]

lemma remove_elastic (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (X : Field) :
    localElastic g (.periodic n) (springs g ν) (removeSpin g n (periodize n X)) =
      localElastic g (.periodic n) (springs g ν) X := by
  simp only [springs,localElastic]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have hp : dot (vector g e.2) (removeSpin g n (periodize n X) e) =
      dot (vector g e.2) (X e) := by
    rw [removeSpin,periodize_on he]
    simp [R,dot,J]; ring
  rw [projection,projection,hp]

theorem finite_korn (hν : springOK g ν) (hn : 0 < n) (hc : ClosedBox g n X) :
    normSq g n (removeSpin g n (periodize n X)) ≤
      36 * stiffnessCost g ν * localElastic g (.periodic n) (springs g ν) X := by
  have h := spring_korn hν hn ((hc.closed hn).remove n) ((periodize_repeats n X).remove g)
    (remove_spin _ hn _)
  rwa [remove_elastic] at h

theorem finite_green (hν : springOK g ν) (hn : 0 < n) (hc : ClosedBox g n X)
    (hz : Shortest g n x y z) (hp : Routes g (y+z) y p) (v : V) :
    integral p (fun e => dot v (removeSpin g n (periodize n X) e)) ^ 2 ≤ pathLoss g z v *
      (36 * stiffnessCost g ν * localElastic g (.periodic n) (springs g ν) X) := by
  have h := spring_green hν hn hz hp ((hc.closed hn).remove n)
    ((periodize_repeats n X).remove g) (remove_spin _ hn _) v
  rwa [remove_elastic] at h

lemma edge_estimate (g : Geometry) (n : ℕ) (D : Finset Bond)
    (hD : D ⊆ bonds g (.periodic n)) (G X : Field) :
    (∑ e ∈ D, dot (G e) (X e)) ^ 2 ≤ (∑ e ∈ D, sq (G e)) * normSq g n X := by
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul D
    (f := fun e => sq (G e)) (g := fun e => sq (X e))
    (fun _ _ => sq_nonneg' _) (fun _ _ => sq_nonneg' _)
    (fun _ _ => Orientation.sq_dot_le _ _)).trans
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => sq_nonneg' _))
    (sum_nonneg fun _ _ => sq_nonneg' _)

theorem finite_edge (hν : springOK g ν) (hn : 0 < n) (hc : ClosedBox g n X)
    (D : Finset Bond) (hD : D ⊆ bonds g (.periodic n)) (G : Field) :
    (∑ e ∈ D, dot (G e) (removeSpin g n (periodize n X) e)) ^ 2 ≤
      (∑ e ∈ D, sq (G e)) *
        (36 * stiffnessCost g ν * localElastic g (.periodic n) (springs g ν) X) :=
  (edge_estimate g n D hD G _).trans (mul_le_mul_of_nonneg_left
    (finite_korn hν hn hc) (sum_nonneg fun _ _ => sq_nonneg' _))

lemma repeats_raw (q : Draw g (.periodic n)) : Repeats n (raw g (fill g n q)) := by
  obtain ⟨hu,hm⟩ := installed g q
  have hp : Torus n (fun x => phys g ((fill g n q).1 x)) := fun x t =>
    congrArg (phys g) (hu x t)
  intro i x t
  exact congrArg₂ (· - ·) (torus_inc hp i x t) (congrArg (point g) (hm i x t))

lemma repeats_proj (q : Draw g (.periodic n)) : Repeats n (proj g n q) :=
  (repeats_raw q).remove g

/-- At fixed charges the difference of two projected draws is a closed
field with zero spin. No equality of winding representatives is required. -/
theorem same_charge {q t : Draw g (.periodic n)} (hn : 0 < n)
    (he : ∀ x ∈ box n, ∀ i ∈ triangles g,
      circuit (fill g n q).2 x i = circuit (fill g n t).2 x i) :
    Closed g (proj g n q - proj g n t) ∧ Repeats n (proj g n q - proj g n t) ∧
      spin g (.periodic n) (proj g n q - proj g n t) = 0 := by
  let Y := proj g n q - proj g n t
  have hr : Repeats n Y := fun i x z =>
    congrArg₂ (· - ·) (repeats_proj q i x z) (repeats_proj t i x z)
  have hc : ClosedBox g n Y := by
    intro x hx i hi
    rw [hr.periodize_eq]
    have hd : circuit Y x i = circuit (proj g n q) x i - circuit (proj g n t) x i := by
      fin_cases i <;> norm_num [circuit,Y] <;> abel
    rw [hd,proj,proj,projected_circuit,projected_circuit,he x hx i hi,sub_self]
  have hc' := hc.closed hn
  rw [hr.periodize_eq] at hc'
  refine ⟨hc',hr,?_⟩
  have hs : spin g (.periodic n) Y =
      spin g (.periodic n) (proj g n q) - spin g (.periodic n) (proj g n t) := by
    unfold spin
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun e _ => by simp [dot,Y]; ring
  exact hs.trans (by rw [proj,proj,spin_proj,spin_proj,sub_self])

/- Riesz bounds in the two metrics used for the path test. These statements
take only the defining pairing property of the representative, so they also
apply when the projection is constructed in finite bond coordinates. -/
private lemma norm_from_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 ≤ b*a) : a ≤ b := by
  rcases ha.eq_or_lt with h0 | hp
  · exact h0 ▸ hb
  · rw [pow_two] at h
    exact le_of_mul_le_mul_right h hp

theorem path_projection_bound (hn : 0 < n) (hz : Shortest g n x y z)
    (hp : Routes g (y+z) y p) (v : V) (hc : Closed g X) (hr : Repeats n X)
    (h : ∀ Y : Field, Closed g Y → Repeats n Y →
      ∑ e ∈ bonds g (.periodic n), dot (X e) (Y e) =
        integral p (fun e => dot v (Y e))) :
    normSq g n X ≤ pathLoss g z v := by
  apply norm_from_square (normSq_nonneg _ _ _) (pathLoss_nonneg _ _ _)
  have he : normSq g n X = integral p (fun e => dot v (X e)) := h X hc hr
  exact (congrArg (fun t : ℝ => t^2) he).le.trans (closed_green hn hz hp hc hr v)

theorem path_stress_bound (hn : 0 < n) (hz : Shortest g n x y z)
    (hp : Routes g (y+z) y p) (v : V) (hc : Closed g X) (hr : Repeats n X)
    (hs : spin g (.periodic n) X = 0)
    (h : ∀ Y : Field, Closed g Y → Repeats n Y → spin g (.periodic n) Y = 0 →
      ∑ e ∈ bonds g (.periodic n),
        dot (vector g e.2) (X e) * dot (vector g e.2) (Y e) =
          integral p (fun e => dot v (Y e))) :
    extSq g n X ≤ 18 * pathLoss g z v := by
  have hb := pathLoss_nonneg g z v
  apply norm_from_square (extSq_nonneg _ _ _) (mul_nonneg (by norm_num) hb)
  have he : extSq g n X = integral p (fun e => dot v (X e)) := by
    simpa only [extSq,pow_two] using h X hc hr hs
  apply (congrArg (fun t : ℝ => t^2) he).le.trans
  exact (closed_green hn hz hp hc hr v).trans
    ((mul_le_mul_of_nonneg_left (korn hn hc hr hs) hb).trans_eq (by ring))

end Orientation.Ext.Periodic

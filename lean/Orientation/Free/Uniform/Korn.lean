import Orientation.Free.Uniform.Coordinates
import Orientation.Free.Geometry.Translation

/-! Uniform free-box Korn on the zero-spin section for either geometry.
The squared-norm constant does not depend on the number of cells. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Free

abbrev ClosedBox := Closed

def kornConstant := 200 * Grid.gridConstant
lemma kornConstant_pos : 0 < kornConstant := mul_pos (by norm_num) Grid.gridConstant_pos

variable {g : Geometry} {n : ℕ} {X : Field} {ν : Dir → ℝ} {x y : T}

lemma norm_shift (hn : 0 < n) (hs : spin g (.free n) X = 0) (t : ℝ) :
    normSq g n X ≤ normSq g n (X - t • R g) := by
  have hh : ∑ e ∈ active g n, dot (X e) (R g e) = 0 :=
    (div_eq_zero_iff.mp hs).resolve_right (rot_pos g hn).ne'
  have he (e : Bond) : sq ((X - t • R g) e) =
      sq (X e) - (2*t) * dot (X e) (R g e) + t^2 * sq (R g e) := by
    simp [sq,dot]
    ring
  simp only [normSq,he,sum_add_distrib,sum_sub_distrib,← mul_sum,hh,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg' _))

theorem korn_mod_rotation (g : Geometry) (hn : 0 < n) (u : T → V) :
    ∃ t : ℝ, normSq g n (inc u - t • R g) ≤ kornConstant * extSq g n (inc u) := by
  obtain ⟨c,t,ht⟩ := Grid.cartesian_korn hn (Grid.grid g u)
  have h := ht.trans (mul_le_mul_of_nonneg_left (Grid.energy_bound g n u)
    Grid.gridConstant_pos.le)
  have he : inc (Grid.shifted g u t) = inc u - (t / Grid.detA g) • R g :=
    funext (Grid.inc_shift g u t)
  refine ⟨t / Grid.detA g,?_⟩
  rw [← he]
  apply (Grid.norm_bound g n u c t).trans
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10)).trans_eq
    (by unfold kornConstant; ring)

lemma norm_primitive (hc : Closed g n X) :
    normSq g n (inc (primitive X)) = normSq g n X :=
  sum_congr rfl fun e he => congrArg sq (closed_potential X hc e he).symm

theorem korn (hn : 0 < n) (hc : ClosedBox g n X) (hs : spin g (.free n) X = 0) :
    normSq g n X ≤ kornConstant * extSq g n X := by
  obtain ⟨t,ht⟩ := korn_mod_rotation g hn (primitive X)
  have he := closed_potential X hc
  have h₁ : normSq g n (X - t • R g) = normSq g n (inc (primitive X) - t • R g) :=
    sum_congr rfl fun e h => by simp only [Pi.sub_apply,he e h]
  have h₂ : extSq g n X = extSq g n (inc (primitive X)) :=
    sum_congr rfl fun e h => by rw [he e h]
  exact (norm_shift hn hs t).trans (h₁.le.trans (ht.trans_eq (congrArg _ h₂.symm)))

theorem gradient_korn (g : Geometry) (hn : 0 < n) (u : T → V)
    (hs : spin g (.free n) (inc u) = 0) :
    normSq g n (inc u) ≤ kornConstant * extSq g n (inc u) :=
  korn hn (fun x _ i _ => Ext.circuit_inc u x i) hs

lemma spring_bound (hν : springOK g ν) (n : ℕ) (X : Field) :
    extSq g n X ≤ (2 * Periodic.stiffnessCost g ν) * localElastic g (.free n) (springs g ν) X := by
  let w := weights g ν
  change _ ≤ 2 * Periodic.stiffnessCost g ν *
    ((∑ e ∈ active g n, projection g w e.2 (X e)^2)/2)
  rw [show ∀ t : ℝ, 2 * Periodic.stiffnessCost g ν * (t/2) =
    Periodic.stiffnessCost g ν * t by intro t; ring,mul_sum]
  refine sum_le_sum fun e he => ?_
  have hb : sq (vector g e.2) / w e.2 ≤ Periodic.stiffnessCost g ν := by
    have hh := single_le_sum (s := dirs g) (f := fun i => sq (vector g i) / w i)
      (fun i _ => div_nonneg (sq_nonneg' _) (weights_pos hν _).le) ((active_iff e).mp he).2.1
    unfold Periodic.stiffnessCost
    simp only [w,weights,ite_apply] at hh ⊢
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hp : 0 < w e.2 := weights_pos hν _
  have hq := Periodic.vector_sq_pos g e.2
  rw [projection,div_pow,mul_pow,sq_sqrt hp.le,sq_sqrt hq.le]
  exact le_of_eq (by field_simp)

def springK (g : Geometry) (ν : Dir → ℝ) :=
  kornConstant * (2 * Periodic.stiffnessCost g ν)

lemma springK_pos (hν : springOK g ν) : 0 < springK g ν :=
  mul_pos kornConstant_pos (mul_pos (by norm_num) (Periodic.stiffnessCost_pos hν))

theorem spring_korn (hν : springOK g ν) (hn : 0 < n) (hc : ClosedBox g n X)
    (hs : spin g (.free n) X = 0) :
    normSq g n X ≤ springK g ν * localElastic g (.free n) (springs g ν) X := by
  rw [springK,mul_assoc]
  exact (korn hn hc hs).trans (mul_le_mul_of_nonneg_left (spring_bound hν n X) kornConstant_pos.le)

lemma remove_elastic (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (X : Field) :
    localElastic g (.free n) (springs g ν) (removeSpin g n X) =
      localElastic g (.free n) (springs g ν) X := by
  simp only [springs,localElastic]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  have he : dot (vector g e.2) (removeSpin g n X e) = dot (vector g e.2) (X e) := by
    simp [removeSpin,dot,R,J]
    ring
  rw [projection,projection,he]

lemma Closed.remove (hc : Closed g n X) : Closed g n (removeSpin g n X) := by
  intro x hx i hi
  rw [remove_circuit,hc x hx i hi]

theorem finite_korn (hν : springOK g ν) (hn : 0 < n) (hc : ClosedBox g n X) :
    normSq g n (removeSpin g n X) ≤ springK g ν * localElastic g (.free n) (springs g ν) X := by
  have h := spring_korn hν hn hc.remove (remove_spin _ hn _)
  rwa [remove_elastic] at h

def pathLoss (g : Geometry) (x y : T) (v : V) :=
  5120 * sq v * log (2 + distance g x y)

lemma pathLoss_nonneg (g : Geometry) (x y : T) (v : V) : 0 ≤ pathLoss g x y v :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg' _))
    (log_nonneg (by unfold distance; linarith [sqrt_nonneg (sq (point g (x-y)))]))

theorem closed_green (hn : 0 < n) (hx : x ∈ vertices n) (hy : y ∈ vertices n)
    (hc : ClosedBox g n X) (v : V) :
    dot v (primitive X x - primitive X y)^2 ≤ pathLoss g x y v * normSq g n X := by
  have h := gradient_green g hn hx hy (primitive X) v
  rw [norm_primitive hc] at h
  rw [show dot v (primitive X x - primitive X y) =
    dot v (primitive X x) - dot v (primitive X y) by simp [dot]; ring]
  exact h

theorem finite_green (hν : springOK g ν) (hn : 0 < n) (hc : ClosedBox g n X)
    (hx : x ∈ vertices n) (hy : y ∈ vertices n) (v : V) :
    dot v (primitive (removeSpin g n X) x - primitive (removeSpin g n X) y)^2 ≤
      pathLoss g x y v * (springK g ν * localElastic g (.free n) (springs g ν) X) :=
  (closed_green hn hx hy hc.remove v).trans
    (mul_le_mul_of_nonneg_left (finite_korn hν hn hc) (pathLoss_nonneg _ _ _ _))

theorem displacement_green (hν : springOK g ν) (hn : 0 < n)
    (hx : x ∈ vertices n) (hy : y ∈ vertices n) (u : T → V) (v : V) :
    displacementWork g n u v x y ^ 2 ≤
      pathLoss g x y v * (springK g ν * (stiffness g n ν u / 2)) := by
  let t := spin g (.free n) (inc u)
  let w := fun z => u z - t • Periodic.turn g z
  have he : inc w = removeSpin g n (inc u) := by
    funext e
    rw [removeSpin,← turn_inc]
    simp only [inc,w,t,smul_sub]
    abel
  have hd : displacementWork g n u v x y = dot v (w x) - dot v (w y) := by
    simp [displacementWork,w,t,map_sub,dot]
    ring
  have hc : ClosedBox g n (inc u) := fun i _ j _ => Ext.circuit_inc u i j
  have h := gradient_green g hn hx hy w v
  rw [he] at h
  rw [hd]
  exact h.trans (mul_le_mul_of_nonneg_left (finite_korn hν hn hc) (pathLoss_nonneg _ _ _ _))

theorem finite_edge (hν : springOK g ν) (hn : 0 < n) (hc : ClosedBox g n X)
    (D : Finset Bond) (hD : D ⊆ active g n) (G : Field) :
    (∑ e ∈ D, dot (G e) (removeSpin g n X e)) ^ 2 ≤
      (∑ e ∈ D, sq (G e)) * (springK g ν * localElastic g (.free n) (springs g ν) X) := by
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul D
    (f := fun e => sq (G e)) (g := fun e => sq (removeSpin g n X e))
    (fun _ _ => sq_nonneg' _) (fun _ _ => sq_nonneg' _) (fun _ _ => sq_dot_le _ _)).trans
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => sq_nonneg' _)).trans (finite_korn hν hn hc))
    (sum_nonneg fun _ _ => sq_nonneg' _)

end Orientation.Ext.Free

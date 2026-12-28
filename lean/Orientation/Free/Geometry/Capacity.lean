import Orientation.Free.Geometry.Translation
import Orientation.Square.Capacity

/-! Restricting the dyadic profile to the free box. Cauchy-Schwarz
against the rotation field costs the square root of the number of
scales in the endpoint pairing, uniformly up to the corners. -/
noncomputable section
open Real Finset
open Orientation.Ext.Periodic (turn)
namespace Orientation.Ext.Free

variable {g : Geometry} {n : ℕ} {x y : T} {ν : Dir → ℝ}

lemma rot_lower (g : Geometry) (n : ℕ) : (n:ℝ)^2 ≤ rotNorm g (.free n) := by
  let f := fun x : T => (x,(0:Dir))
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hi : (box n).image f ⊆ active g n := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact (cell_edges g hz).1
  have he (z : T) : sq (R g (f z)) = 1 := by
    cases g <;> norm_num [f,R,J,sq,dot,vector,point,phys,cart,a]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun e => sq (R g e))
    hi (fun _ _ _ => sq_nonneg' _))
  rw [sum_image hf.injOn]
  simp only [he,sum_const,nsmul_eq_mul,mul_one]
  simp [box,pow_two]

lemma box_diameter (g : Geometry) (hx : x ∈ vertices n) (hy : y ∈ vertices n) :
    sq (turn g (x-y)) ≤ 3 * (n:ℝ)^2 := by
  simp [vertices,box] at hx hy
  let z := x-y
  have h₁ : |(z.1:ℝ)| ≤ n := by
    exact_mod_cast (show |z.1| ≤ (n:ℤ) by simp [z,abs_le]; omega)
  have h₂ : |(z.2:ℝ)| ≤ n := by
    exact_mod_cast (show |z.2| ≤ (n:ℤ) by simp [z,abs_le]; omega)
  have ha := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at ha hb
  have he (v : V) : sq (J v) = sq v := by simp [J,sq,dot]; ring
  change sq (J (point g z)) ≤ _
  rw [he]
  cases g
  · change sq (lat z) ≤ _
    rw [lattice_square]
    linarith only [ha,hb,sq_nonneg ((z.1:ℝ)-z.2)]
  · simp [point,phys,sq,dot]
    linarith only [ha,hb,sq_nonneg (n:ℝ)]

theorem spin_bound (g : Geometry) (hn : 0 < n) (X : Field) :
    spin g (.free n) X ^ 2 * rotNorm g (.free n) ≤ normSq g n X := by
  have hp := rot_pos g hn
  rw [spin,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),pow_two (rotNorm _ _),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := fun e => sq (X e))
    (g := fun e => sq (R g e)) (fun _ _ => sq_nonneg' _) (fun _ _ => sq_nonneg' _)
    (fun _ _ => sq_dot_le _ _)

lemma rotation_error (g : Geometry) (hn : 0 < n) (hx : x ∈ vertices n) (hy : y ∈ vertices n)
    (v : V) (X : Field) :
    (spin g (.free n) X * dot v (turn g (x-y)))^2 ≤ 3 * sq v * normSq g n X := by
  rw [mul_pow]
  have hb := (box_diameter g hx hy).trans
    (mul_le_mul_of_nonneg_left (rot_lower g n) (by norm_num : (0:ℝ) ≤ 3))
  have hd := (sq_dot_le v (turn g (x-y))).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg' _))
  apply (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left (spin_bound g hn X) (sq_nonneg' v)]

lemma test_norm (g : Geometry) (n : ℕ) (x : T) (m : ℕ) (v : V) :
    normSq g n (inc (testDisp x m v)) ≤ 2400 * m * sq v := by
  let L := vertices n
  have hs : active g n ⊆ L ×ˢ (univ : Finset Dir) := fun e he =>
    mem_product.mpr ⟨((active_iff e).mp he).1,mem_univ _⟩
  apply (sum_le_sum_of_subset_of_nonneg (f := fun e => sq (inc (testDisp x m v) e))
    hs (fun _ _ _ => sq_nonneg' _)).trans
  rw [sum_product,sum_comm]
  have he (e : Bond) : sq (inc (testDisp x m v) e) = inc (profile x m) e ^ 2 * sq v := by
    simp [inc,testDisp,sq,dot]; ring
  simp_rw [he,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg' _)
  apply (sum_le_sum (s := (univ : Finset Dir)) fun i _ => Square.profile_direction x m L i).trans
  norm_num [Dir]
  ring_nf
  exact le_rfl

def springSum (g : Geometry) (ν : Dir → ℝ) := ∑ i, weights g ν i

lemma springSum_pos (hν : springOK g ν) : 0 < springSum g ν :=
  sum_pos (fun i _ => weights_pos hν i) univ_nonempty

lemma projection_bound (hν : springOK g ν) (i : Dir) (u : V) :
    projection g (weights g ν) i u ^ 2 ≤ springSum g ν * sq u := by
  have hh := weights_pos hν i
  have hl : 0 < sq (vector g i) := by
    refine lt_of_le_of_ne (sq_nonneg' _) fun hz => ?_
    apply coord_rotation g i
    change J (vector g i) = 0
    rw [sq_eq_zero.mp hz.symm]; simp [J]
  have hw : weights g ν i ≤ springSum g ν :=
    single_le_sum (f := weights g ν) (fun j _ => (weights_pos hν j).le) (mem_univ i)
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (sq_nonneg' u))
  rw [projection,div_pow,mul_pow,sq_sqrt hh.le,sq_sqrt hl.le,div_le_iff₀ hl]
  exact (mul_le_mul_of_nonneg_left (sq_dot_le _ _) hh.le).trans_eq (by ring)

lemma test_stiffness (hν : springOK g ν) (n : ℕ) (x : T) (m : ℕ) (v : V) :
    stiffness g n ν (testDisp x m v) ≤ 2400 * springSum g ν * m * sq v := by
  have h : stiffness g n ν (testDisp x m v) ≤
      springSum g ν * normSq g n (inc (testDisp x m v)) := by
    rw [normSq,mul_sum]
    exact sum_le_sum fun _ _ => projection_bound hν _ _
  apply h.trans
  exact (mul_le_mul_of_nonneg_left (test_norm g n x m v)
    (springSum_pos hν).le).trans_eq (by ring)

lemma test_work (g : Geometry) (hn : 0 < n) (hx : x ∈ vertices n) (hy : y ∈ vertices n)
    (m : ℕ) (v : V) (hr : 2 * (2:ℝ)^m ≤ radius x y) :
    ((m:ℝ)-14400) * m * sq v ^ 2 / 2 ≤ displacementWork g n (testDisp x m v) v x y ^ 2 := by
  let X := inc (testDisp x m v)
  let E := spin g (.free n) X * dot v (turn g (x-y))
  have he : E ^ 2 ≤ 7200 * m * sq v ^ 2 := by
    apply (rotation_error g hn hx hy v X).trans
    exact (mul_le_mul_of_nonneg_left (test_norm g n x m v)
      (mul_nonneg (by norm_num) (sq_nonneg' v))).trans_eq (by ring)
  have hd : displacementWork g n (testDisp x m v) v x y = (m:ℝ) * sq v - E := by
    unfold displacementWork E X
    simp only [testDisp,profile_center,profile_outside hr]
    simp [dot,sq]; ring
  rw [hd]
  linarith only [he,sq_nonneg ((m:ℝ)*sq v - 2*E)]

end Orientation.Ext.Free

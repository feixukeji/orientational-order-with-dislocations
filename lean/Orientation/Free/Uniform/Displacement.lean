import Orientation.Free.Uniform.Means

/-! Displacement estimate modulo translations and a single rotation.
The two weighted slopes have opposite signs up to the mean shear. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Free.Grid

def tilt (n : ℕ) (u : Map) := avg n (slope n u)
def row (n : ℕ) (u : Map) (j : ℤ) := avg n fun i => (u i j).1
def mixRow (n : ℕ) (u : Map) (j : ℤ) := avg n fun i => mixed u i j
def error (n : ℕ) (u : Map) (i j : ℤ) := (u i j).1 - row n u 0 + (j:ℝ) * tilt n u

variable {n : ℕ}

lemma mixRow_sum (hn : 0 < n) (u : Map) :
    (n:ℝ) * ∑ j ∈ I n, mixRow n u j ^ 2 ≤ 6 * energy n u := by
  have hh := mixed_bound n u
  rw [sum_comm] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 6))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun j _ => avg_l2 hn (fun i => mixed u i j)

lemma tilt_sum (hn : 0 < n) (u : Map) :
    (n:ℝ)^2 * (tilt n u + tilt n (flip u))^2 ≤ 36 * energy n u := by
  have he : avg n (mixRow n u) = tilt n u + tilt n (flip u) := by
    unfold tilt mixRow slope mixed flip
    simp only [Prod.snd_swap,avg_add]
    rw [add_comm]
    exact congrArg (_ + ·) (avg_comm n (fun i j => (u i (j+1)).1 - (u i j).1))
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left (avg_l2 hn (mixRow n u))
    (Nat.cast_nonneg n),mixRow_sum hn u]

lemma slope_sum (hn : 0 < n) (u : Map) :
    (n:ℝ) * ∑ j ∈ I n, (tilt n u - slope n u j)^2 ≤ 288 * energy n u := by
  have hp : 0 < (n:ℝ) := by positivity
  have hh (j : ℤ) (hj : j ∈ I n) : (tilt n u - slope n u j)^2 ≤
      288 * energy n u / (n:ℝ)^2 := by
    have h := avg_bound hn (fun k => slope n u k - slope n u j)
      (B := 288 * energy n u / (n:ℝ)^2) fun k hk =>
        (le_div_iff₀ (by positivity)).mpr (by
          rw [mul_comm]; exact slope_pair hn u (in_L hk) (in_L hj))
    rw [avg_sub,avg_const hn] at h
    exact h
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hh) hp.le).trans_eq
  rw [sum_const,nsmul_eq_mul,cardI]
  field_simp

lemma row_line (hn : 0 < n) (u : Map) {j : ℤ} (hj : j ∈ L n) :
    (row n u j - row n u 0 + (j:ℝ)*tilt n u)^2 ≤ 588 * energy n u := by
  let G := fun j : ℤ => row n u j + (j:ℝ)*tilt n u
  have hg (k : ℤ) : G (k+1) - G k = mixRow n u k + (tilt n u - slope n u k) := by
    simp only [G,mixRow,mixed,row,slope,avg_add,avg_sub]
    push_cast
    ring
  have ht := segment G hj
  simp only [hg] at ht
  have he : G j - G 0 = row n u j - row n u 0 + (j:ℝ)*tilt n u := by simp [G]; ring
  rw [he] at ht
  apply ht.trans
  have h := sum_le_sum (s := I n) fun k _ => two_sq (mixRow n u k) (tilt n u - slope n u k)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n),slope_sum hn u,mixRow_sum hn u]

lemma error_point (hn : 0 < n) (u : Map) {i j : ℤ} (hi : i ∈ L n) (hj : j ∈ L n) :
    error n u i j ^ 2 ≤ 8*n*(∑ k ∈ I n, dx u k j ^ 2) + 1176 * energy n u := by
  have hh := avg_bound hn (fun k => (u i j).1 - (u k j).1)
    (B := 4*n*∑ k ∈ I n, dx u k j ^ 2)
    (fun k hk => segment_pair (fun k => (u k j).1) hi (in_L hk))
  rw [avg_sub,avg_const hn] at hh
  change ((u i j).1 - row n u j)^2 ≤ _ at hh
  unfold error
  linarith only [hh,row_line hn u hj,two_sq ((u i j).1 - row n u j)
    (row n u j - row n u 0 + (j:ℝ)*tilt n u)]

lemma card_L (hn : 0 < n) : ((L n).card:ℝ) ≤ 2*n := by
  rw [L,cardI]
  exact_mod_cast (show n+1 ≤ 2*n by omega)

lemma error_sum (hn : 0 < n) (u : Map) :
    ∑ i ∈ L n, ∑ j ∈ L n, error n u i j ^ 2 ≤ 4720 * (n:ℝ)^2 * energy n u := by
  have hp := energy_nn n u
  apply (sum_le_sum (s := L n) fun i hi => sum_le_sum (s := L n) fun j hj =>
    error_point hn u hi hj).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have h : 0 ≤ ∑ j ∈ L n, ∑ k ∈ I n, dx u k j ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := mul_le_mul (card_L hn) (dx_bound hn u) h (by positivity)
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_L hn) 2
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h₂ hp]

def adjust (u : Map) (c : V) (t : ℝ) : Map := fun i j =>
  ((u i j).1 - c.1 + j*t,(u i j).2 - c.2 - i*t)

lemma adjust_energy (n : ℕ) (u : Map) (c : V) (t : ℝ) :
    energy n (adjust u c t) = energy n u := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [tile_eq,dx,mixed,flip,adjust]
  ring

theorem displacement (hn : 0 < n) (u : Map) :
    ∃ (c : V) (t : ℝ), mass n (adjust u c t) ≤ 14448 * (n:ℝ)^2 * energy n u := by
  let c : V := (row n u 0,row n (flip u) 0)
  refine ⟨c,tilt n u,?_⟩
  have hh (i j : ℤ) (hi : i ∈ L n) :
      sq (adjust u c (tilt n u) i j) ≤ error n u i j ^ 2 +
      2 * error n (flip u) j i ^ 2 + 72 * energy n u := by
    have ht : (i:ℝ)^2 ≤ (n:ℝ)^2 := by
      simp [I,L] at hi
      exact pow_le_pow_left₀ (by exact_mod_cast hi.1) (by exact_mod_cast hi.2) _
    have hm := (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (tilt_sum hn u)
    have he : (adjust u c (tilt n u) i j).2 =
        error n (flip u) j i - (i:ℝ)*(tilt n u + tilt n (flip u)) := by
      simp [adjust,c,error,flip]; ring
    rw [show sq (adjust u c (tilt n u) i j) = error n u i j ^ 2 +
      (adjust u c (tilt n u) i j).2 ^ 2 by simp only [sq,dot,pow_two]; rfl,he]
    linarith only [hm,two_sub (error n (flip u) j i) ((i:ℝ)*(tilt n u + tilt n (flip u)))]
  apply (sum_le_sum (s := L n) fun i hi => sum_le_sum (s := L n) fun j _ => hh i j hi).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have h₂ := error_sum hn (flip u)
  rw [energy_flip,sum_comm] at h₂
  linarith only [error_sum hn u,h₂,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_L hn) 2) (energy_nn n u)]

end Orientation.Ext.Free.Grid

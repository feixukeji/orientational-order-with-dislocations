import Orientation.Free.Uniform.Grid

/-! A weighted line average with endpoint weights zero just outside the
interval. Its discrete derivative costs one inverse power of the side. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Free.Grid

variable {n : ℕ}

def wt (n : ℕ) (i : ℤ) : ℝ := ((i:ℝ)+1)*(n-i)
def total (n : ℕ) := ∑ i ∈ I n, wt n i
def avg (n : ℕ) (f : ℤ → ℝ) := (∑ i ∈ I n, wt n i * f i) / total n

lemma total_eq (n : ℕ) : total n = (n:ℝ)*(n+1)*(n+2)/6 := by
  let f (i : ℤ) : ℝ := (i:ℝ)*(i+1)*(3*(n:ℝ)+2-2*i)/6
  have he (i : ℤ) : wt n i = f (i+1) - f i := by simp [wt,f]; ring
  unfold total I
  simp_rw [he]
  rw [telescope _ (by omega : (0:ℤ) ≤ n)]
  unfold f
  push_cast
  ring

lemma total_lower (n : ℕ) : (n:ℝ)^3 ≤ 6 * total n := by
  rw [total_eq]
  have h : (0:ℝ) ≤ n := by positivity
  linarith [sq_nonneg (n:ℝ)]

lemma total_pos (hn : 0 < n) : 0 < total n := by rw [total_eq]; positivity

lemma wt_range {i : ℤ} (hi : i ∈ I n) : 0 ≤ wt n i ∧ wt n i ≤ (n:ℝ)^2 := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  have h₀ : (0:ℝ) ≤ i := by exact_mod_cast ha
  have h₁ : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i+1 ≤ (n:ℤ) by omega)
  rw [wt,pow_two]
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_le_mul h₁ (by linarith) (by linarith) (by positivity)

lemma avg_add (n : ℕ) (f g : ℤ → ℝ) :
    avg n (fun i => f i + g i) = avg n f + avg n g := by
  simp [avg,mul_add,sum_add_distrib,add_div]

lemma avg_sub (n : ℕ) (f g : ℤ → ℝ) :
    avg n (fun i => f i - g i) = avg n f - avg n g := by
  simp [avg,mul_sub,sum_sub_distrib,sub_div]

lemma avg_const (hn : 0 < n) (t : ℝ) : avg n (fun _ => t) = t := by
  rw [avg,← sum_mul,show ∑ i ∈ I n, wt n i = total n from rfl,
    mul_div_cancel_left₀ _ (total_pos hn).ne']

lemma avg_comm (n : ℕ) (f : ℤ → ℤ → ℝ) :
    avg n (fun j => avg n (fun i => f i j)) = avg n (fun i => avg n (f i)) := by
  simp only [avg,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]
  simp only [mul_left_comm]

lemma avg_sq (hn : 0 < n) (f : ℤ → ℝ) :
    avg n f ^ 2 ≤ avg n (fun i => f i ^ 2) := by
  have hh := sum_nonneg (s := I n) fun i hi =>
    mul_nonneg (wt_range hi).1 (sq_nonneg (f i - avg n f))
  have he : ∑ i ∈ I n, wt n i * f i = avg n f * total n :=
    (div_mul_cancel₀ _ (total_pos hn).ne').symm
  simp only [sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    show ∀ i, wt n i * (2*f i*avg n f) = wt n i * f i * (2*avg n f) from fun i => by ring,
    ← sum_mul] at hh
  change 0 ≤ (∑ i ∈ I n, wt n i * f i ^ 2) - _ + total n * _ at hh
  rw [he] at hh
  change _ ≤ (∑ i ∈ I n, wt n i * f i ^ 2) / total n
  rw [le_div_iff₀ (total_pos hn)]
  linarith only [hh]

lemma avg_bound (hn : 0 < n) (f : ℤ → ℝ) {B : ℝ}
    (hf : ∀ i ∈ I n, f i ^ 2 ≤ B) : avg n f ^ 2 ≤ B := by
  apply (avg_sq hn f).trans
  rw [avg,div_le_iff₀ (total_pos hn),mul_comm B,total,sum_mul]
  exact sum_le_sum fun _ hi => mul_le_mul_of_nonneg_left (hf _ hi) (wt_range hi).1

lemma avg_l2 (hn : 0 < n) (f : ℤ → ℝ) :
    n * avg n f ^ 2 ≤ 6 * ∑ i ∈ I n, f i ^ 2 := by
  have hh := mul_le_mul_of_nonneg_right (total_lower n) (sq_nonneg (avg n f))
  have hs := (le_div_iff₀ (total_pos hn)).mp (avg_sq hn f)
  have hu : (∑ i ∈ I n, wt n i * f i ^ 2) ≤ (n:ℝ)^2 * ∑ i ∈ I n, f i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun _ hi => mul_le_mul_of_nonneg_right (wt_range hi).2 (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  linarith only [hh,hs,hu]

lemma by_parts (n : ℕ) (f : ℤ → ℝ) :
    total n * avg n (fun i => f (i+1) - f i) =
      ∑ i ∈ L n, (2*(i:ℝ)-n) * f i := by
  by_cases hn : 0 < n
  · rw [avg,mul_div_cancel₀ _ (total_pos hn).ne']
    let F (i : ℤ) := wt n (i-1) * f i
    have he (i : ℤ) : (2*(i:ℝ)-n) * f i =
        wt n i * (f (i+1)-f i) - (F (i+1)-F i) := by
      simp [F,wt]
      ring
    have hi : L n = insert (n:ℤ) (I n) := by ext i; simp [I,L]
    rw [hi,sum_insert (by simp [I])]
    rw [sum_congr rfl (fun i _ => he i),sum_sub_distrib,telescope F (by omega)]
    simp [F,wt]
    ring
  · have hz : n = 0 := by omega
    subst n
    have he : L 0 = {0} := by ext; simp [L,I]; omega
    simp [he,total_eq]

lemma two_sq (a b : ℝ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by linarith [sq_nonneg (a-b)]
lemma two_sub (a b : ℝ) : (a-b)^2 ≤ 2*a^2 + 2*b^2 := by linarith [sq_nonneg (a+b)]

lemma segment_pair (f : ℤ → ℝ) {i j : ℤ} (hi : i ∈ L n) (hj : j ∈ L n) :
    (f i - f j)^2 ≤ 4*n*∑ k ∈ I n, (f (k+1)-f k)^2 := by
  linarith only [segment f hi,segment f hj,sq_nonneg (f i+f j-2*f 0)]

lemma in_L {i : ℤ} (hi : i ∈ I n) : i ∈ L n := by simp [I,L] at *; omega

def slope (n : ℕ) (u : Map) (j : ℤ) :=
  avg n (fun i => (u (i+1) j).2 - (u i j).2)

lemma slope_pair (hn : 0 < n) (u : Map) {j k : ℤ} (hj : j ∈ L n) (hk : k ∈ L n) :
    (n:ℝ)^2 * (slope n u j - slope n u k)^2 ≤ 288 * energy n u := by
  let d := fun i => (u i j).2 - (u i k).2
  let w := fun i : ℤ => 2*(i:ℝ)-n
  have he : total n * (slope n u j - slope n u k) = ∑ i ∈ L n, w i * d i := by
    rw [mul_sub,slope,slope,by_parts n (fun i => (u i j).2),by_parts n (fun i => (u i k).2)]
    simp [d,w,mul_sub,sum_sub_distrib]
  have hw : (∑ i ∈ L n, w i ^ 2) ≤ 2*(n:ℝ)^3 := by
    have hh (i : ℤ) (hi : i ∈ L n) : w i ^ 2 ≤ (n:ℝ)^2 := by
      simp [L,I] at hi
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (show (0:ℝ) ≤ n by positivity)]
      unfold w
      exact_mod_cast (show |2*i-(n:ℤ)| ≤ (n:ℤ) by rw [abs_le]; omega)
    apply (sum_le_sum hh).trans
    rw [sum_const,nsmul_eq_mul,L,cardI]
    push_cast
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))]
  have hd : ∑ i ∈ L n, d i ^ 2 ≤ 4*n*energy n u := by
    have hh := dx_bound hn (flip u)
    rw [energy_flip] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(n:ℝ)))
    rw [mul_sum]
    exact sum_le_sum fun i _ => segment_pair (fun j => (u i j).2) hj hk
  have hh := (sum_mul_sq_le_sq_mul_sq (L n) w d).trans
    (mul_le_mul hw hd (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [← he,mul_pow] at hh
  have ht := pow_le_pow_left₀ (by positivity) (total_lower n) 2
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^4 by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right ht (sq_nonneg (slope n u j - slope n u k))]

end Orientation.Ext.Free.Grid

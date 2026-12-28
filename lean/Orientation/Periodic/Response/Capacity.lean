import Orientation.Periodic.Response.Position
import Orientation.Square.Capacity

/-! Center a fundamental domain at the first endpoint. For the chosen
cutoff, if the lift of a bond jumps across the seam then both possible
representatives of its head lie outside the logarithmic profile. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {ν : Dir → ℝ} {n m : ℕ} {x y z : T}

lemma red_sub_left (n : ℕ) (x y : T) : red n (x - red n y) = red n (x-y) := by
  rw [← red_shift n (x-y) (block n y)]
  congr 1
  have he : y - n • block n y = red n y := sub_eq_iff_eq_add.mpr (red_block n y).symm
  rw [← he]; abel

lemma shortest_lift (h : shortest g (.periodic n) x y) : Shortest g n x y (x-y) := by
  refine ⟨rfl,fun w hw => ?_⟩
  have he : red n (x-w) = red n y := by
    rw [← red_sub_left,hw,red_sub_left,sub_sub_cancel]
  have hh := h.2 _ he
  rw [distance,distance,sub_sub_cancel] at hh
  exact (sqrt_le_sqrt_iff (sq_nonneg' _)).mp hh

lemma diameter (hn : 0 < n) (h : shortest g (.periodic n) x y) :
    distance g x y ≤ 2 * n := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by linarith [shortest_sq hn (shortest_lift h),sq_nonneg (n:ℝ)]⟩

def corner (n : ℕ) (x : T) : T := x - ((n:ℤ)/2,(n:ℤ)/2)
def chart (n : ℕ) (x y : T) : T := red n (y-corner n x) + corner n x

lemma chart_periodic (n : ℕ) (x : T) : Torus n (chart n x) := by
  intro y z
  rw [chart,chart,show y+n • z-corner n x = y-corner n x+n • z by abel,red_shift]

lemma red_chart (n : ℕ) (x y : T) : red n (chart n x y) = red n y := by
  rw [chart,red_add,sub_add_cancel]

lemma chart_id (hn : 0 < n) (x : T) : chart n x x = x := by
  have h : x - corner n x ∈ box n := by simp [box,corner]; omega
  rw [chart,red_id h,sub_add_cancel]

lemma chart_inj (n : ℕ) (x : T) : Set.InjOn (chart n x) ↑(box n) := by
  intro y hy z hz he
  rw [← red_id hy,← red_id hz,← red_chart n x y,he,red_chart]

lemma chart_eq {u v : T} (he : red n u = red n v) (x : T) :
    chart n x u = chart n x v := by
  rw [← (chart_periodic n x).red_eq u,he,(chart_periodic n x).red_eq v]

private lemma chart_inner (hn : 4 ≤ n) (hs : 2 * (2:ℝ)^m ≤ (n:ℝ)/16)
    (hz : profile x m z ≠ 0) (d : T) (h₁ : |d.1| ≤ 1) (h₂ : |d.2| ≤ 1) :
    chart n x (z+d) = z+d := by
  have hr : radius x z < 2 * (2:ℝ)^m := lt_of_not_ge fun h => hz (profile_outside h)
  obtain ⟨ha,hb⟩ := coord_bound x z
  have hu : 8*|x.1-z.1| < (n:ℤ) := by
    exact_mod_cast (show 8*|(x.1:ℝ)-z.1| < n by linarith)
  have hv : 8*|x.2-z.2| < (n:ℤ) := by
    exact_mod_cast (show 8*|(x.2:ℝ)-z.2| < n by linarith)
  have h : z + d - corner n x ∈ box n := by
    rw [abs_le] at h₁ h₂
    have hx := le_abs_self (x.1-z.1)
    have hy := neg_le_abs (x.1-z.1)
    have hz₁ := le_abs_self (x.2-z.2)
    have hz₂ := neg_le_abs (x.2-z.2)
    simp [box,corner]
    omega
  rw [chart,red_id h,sub_add_cancel]

def torusProfile (n : ℕ) (x : T) (m : ℕ) (y : T) := profile x m (chart n x y)

lemma chart_step (hn : 4 ≤ n) (hs : 2 * (2:ℝ)^m ≤ (n:ℝ)/16) (x y : T) (i : Dir) :
    inc (torusProfile n x m) (y,i) = inc (profile x m) (chart n x y,i) := by
  let u := chart n x y
  let v := chart n x (y+step i)
  have he : red n (u+step i) = red n v := by
    rw [← red_add n u,show red n u = red n y from red_chart _ _ _,red_add]
    exact (red_chart _ _ _).symm
  have h₁ : |(step i).1| ≤ 1 := by fin_cases i <;> norm_num [a,b]
  have h₂ : |(step i).2| ≤ 1 := by fin_cases i <;> norm_num [a,b]
  change profile x m v - profile x m u = profile x m (u+step i) - profile x m u
  by_cases hv : v = u + step i
  · rw [hv]
  have hz : profile x m (u+step i) = 0 := by
    by_contra h
    have hd := chart_inner hn hs h 0 (by simp) (by simp)
    rw [add_zero,chart_eq he] at hd
    apply hv
    exact (chart_eq (red_chart n x (y+step i)) x).symm.trans hd
  have hz' : profile x m v = 0 := by
    by_contra h
    have hd := chart_inner hn hs h (-step i) (by simpa) (by simpa)
    have hb : red n (v + -step i) = red n y := by
      rw [← red_add n v,show red n v = red n (y+step i) from red_chart _ _ _,
        red_add,add_neg_cancel_right]
    rw [chart_eq hb] at hd
    exact hv (by change v = chart n x y + step i; rw [hd,neg_add_cancel_right])
  rw [hz,hz']

def torusTest (n : ℕ) (x : T) (m : ℕ) (v : V) (z : T) := torusProfile n x m z • v

lemma torus_test (n : ℕ) (x : T) (m : ℕ) (v : V) : Torus n (torusTest n x m v) := by
  intro y z
  simp only [torusTest,torusProfile,chart_periodic n x y z]

lemma test_work (hn : 0 < n) (h : shortest g (.periodic n) x y)
    (hr : 2 * (2:ℝ)^m ≤ distance g x y / 2) (v : V) :
    dot v (torusTest n x m v x - torusTest n x m v y) = (m:ℝ)*sq v := by
  have hd := h.2 _ (red_chart n x y)
  have he : distance g x (chart n x y) ≤ 2 * radius x (chart n x y) := by
    cases g
    · have hh : distance .tri x (chart n x y) = radius x (chart n x y) := by
        rw [radius,← lat_sub]; rfl
      rw [hh]
      have : 0 ≤ radius x (chart n x y) := sqrt_nonneg _
      linarith
    · exact Square.distance_le_radius _ _
  have hh : 2 * (2:ℝ)^m ≤ radius x (chart n x y) := by linarith
  simp [torusTest,torusProfile,chart_id hn,profile_center,profile_outside hh,sq,dot]
  ring

def springSum (g : Geometry) (ν : Dir → ℝ) := ∑ i ∈ dirs g, weights g ν i

lemma springSum_pos (hν : springOK g ν) : 0 < springSum g ν :=
  sum_pos (fun i _ => weight_pos hν i) ⟨0,dir0 g⟩

lemma projection_bound (hν : springOK g ν) (i : Dir) (u : V) :
    projection g (weights g ν) i u ^ 2 ≤ weights g ν i * sq u := by
  have hw := weight_pos hν i
  have hl := vector_sq_pos g i
  rw [projection,div_pow,mul_pow,sq_sqrt hw.le,sq_sqrt hl.le,div_le_iff₀ hl]
  exact (mul_le_mul_of_nonneg_left (sq_dot_le _ _) hw.le).trans_eq (by ring)

lemma test_stiffness (hν : springOK g ν) (hn : 4 ≤ n) (hs : 2 * (2:ℝ)^m ≤ (n:ℝ)/16)
    (x : T) (v : V) :
    stiffness g n ν (torusTest n x m v) ≤ 600 * springSum g ν * m * sq v := by
  have he (e : Bond) : inc (torusTest n x m v) e = inc (torusProfile n x m) e • v := by
    simp only [inc,torusTest,sub_smul]
  rw [stiffness,bonds,sum_product,sum_comm,springSum,mul_sum,sum_mul,sum_mul]
  apply sum_le_sum
  intro i _
  have hp (y : T) : projection g (weights g ν) i (inc (torusTest n x m v) (y,i)) ^ 2 ≤
      (weights g ν i * sq v) * inc (profile x m) (chart n x y,i) ^ 2 := by
    apply (projection_bound hν i _).trans
    rw [he,chart_step hn hs]
    exact le_of_eq (by simp [sq,dot]; ring)
  have hu := Square.profile_direction x m ((box n).image (chart n x)) i
  rw [sum_image (chart_inj n x)] at hu
  apply (sum_le_sum (s := box n) fun y _ => hp y).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (weight_pos hν i).le
    (sq_nonneg' v))).trans_eq (by ring)

end Orientation.Ext.Periodic

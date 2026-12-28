import Orientation.Periodic.Gradient
import Orientation.Green

/-! A periodic fan. For height at most n the affine unimodular chart
is one-to-one modulo n on the row indices. The descending diagonal
is present in both geometries. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n m : ℕ} {u : T → ℝ}

def dirichlet (g : Geometry) (n : ℕ) (u : T → ℝ) :=
  ∑ e ∈ bonds g (.periodic n), inc u e ^ 2

lemma dirichlet_nonneg (g : Geometry) (n : ℕ) (u : T → ℝ) :
    0 ≤ dirichlet g n u := sum_nonneg fun _ _ => sq_nonneg _

private def grid (x : T) (h rev : Bool) (p : T) : T :=
  let v : T := if h then (p.2,p.1-2*p.2) else (p.1-2*p.2,p.2)
  if rev then x-v else x+v

private def back (x : T) (h rev : Bool) (z : T) : T :=
  let v := if rev then x-z else z-x
  if h then (v.2+2*v.1,v.1) else (v.1+2*v.2,v.2)

private lemma back_grid (x : T) (h rev : Bool) (p : T) :
    back x h rev (grid x h rev p) = p := by
  cases h <;> cases rev <;> ext <;> simp [grid,back]

private lemma back_red (x : T) (h rev : Bool) :
    Torus n (fun z => red n (back x h rev z)) := by
  intro y z
  have he : back x h rev (y+n • z) = back x h rev y + n • back 0 h rev z := by
    cases h <;> cases rev <;> ext <;> simp [back] <;> ring
  simp only [he,red_shift]

private lemma chart_inj (x : T) (h rev : Bool) {p q : T} (hp : p ∈ box n)
    (hq : q ∈ box n) (he : red n (grid x h rev p) = red n (grid x h rev q)) : p = q := by
  have hh := (back_red (n := n) x h rev).red_eq
  have eq := congrArg (fun z => red n (back x h rev z)) he
  have ht := (hh (grid x h rev p)).symm.trans (eq.trans (hh (grid x h rev q)))
  simpa only [back_grid,red_id hp,red_id hq] using ht

private def layer (u : T → ℝ) (x : T) (h rev : Bool) : Layers :=
  fun i j => u (grid x h rev (i,j))

private def direction (h side : Bool) : Dir :=
  if side then 2 else if h then 1 else 0

private def offset (h rev side : Bool) : T :=
  if side then (if h = rev then 0 else a-b)
  else (if rev then (if h then -b else -a) else 0)

private def link (u : T → ℝ) (h rev side : Bool) (z : T) :=
  inc u (z + offset h rev side, direction h side) ^ 2

private lemma links (u : T → ℝ) (x : T) (h rev : Bool) (i j : ℕ) :
    rowCost (layer u x h rev) i j =
      link u h rev false (grid x h rev (i,j)) + link u h rev true (grid x h rev (i,j)) := by
  obtain ⟨p,q⟩ := x
  cases h <;> cases rev <;>
    simp [rowCost,layer,grid,link,inc,direction,offset,a,b,Prod.mk_add_mk,Prod.mk_sub_mk] <;>
    ring_nf

private lemma link_sum (g : Geometry) (hn : 0 < n) (hu : Torus n u) (h rev side : Bool) :
    ∑ x ∈ box n, link u h rev side x ≤ dirichlet g n u := by
  let i := direction h side
  have hi : i ∈ dirs g := by cases h <;> cases side <;> simp [i,direction,dir0,dir1,dir2]
  have hp : Torus n fun x => inc u (x,i)^2 := fun x z =>
    congrArg (fun t : ℝ => t^2) (torus_inc hu i x z)
  unfold link dirichlet
  rw [sum_shift hn hp,bonds,sum_product,sum_comm]
  exact single_le_sum (f := fun j => ∑ x ∈ box n, inc u (x,j)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hi

private lemma one_side (g : Geometry) (hn : 0 < n) (hm : m ≤ n) (hu : Torus n u)
    (x : T) (h rev side : Bool) :
    ∑ i ∈ range m, ∑ j ∈ range (i+1), link u h rev side (grid x h rev (i,j)) ≤
      dirichlet g n u := by
  let S := (range m).sigma fun i => range (i+1)
  let f := fun p : (Σ _ : ℕ, ℕ) => grid x h rev (p.1,p.2)
  have inside (p : (Σ _ : ℕ, ℕ)) (hp : p ∈ S) : ((p.1:ℤ),(p.2:ℤ)) ∈ box n := by
    simp [S] at hp
    simp [box]
    omega
  have hf : Set.InjOn (fun p => red n (f p)) ↑S := by
    rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    have eq := chart_inj x h rev (inside _ hp) (inside _ hq) he
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl
  have ht : Torus n (link u h rev side) := by
    intro y z
    unfold link
    rw [add_right_comm y (n • z)]
    exact congrArg (fun t : ℝ => t^2) (torus_inc hu _ _ z)
  rw [sum_sigma']
  change ∑ p ∈ S, link u h rev side (f p) ≤ _
  apply le_trans _ (link_sum g hn hu h rev side)
  calc
    _ = ∑ z ∈ S.image (fun p => red n (f p)), link u h rev side z := by
      rw [sum_image hf]
      exact sum_congr rfl fun p _ => (ht.red_eq _).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro z hz
      obtain ⟨p,_,rfl⟩ := mem_image.mp hz
      exact red_mem hn _) (fun _ _ _ => sq_nonneg _)

private lemma fan_bound (g : Geometry) (hn : 0 < n) (hm : m ≤ n) (hu : Torus n u)
    (x : T) (h rev : Bool) :
    (rowMean (layer u x h rev) m - u x)^2 ≤ (1 + log m) * (2 * dirichlet g n u) := by
  have hz : layer u x h rev 0 0 = u x := by
    cases h <;> cases rev <;> simp [layer,grid,show ((0:ℤ),(0:ℤ)) = (0:T) from rfl]
  have hh := fan_estimate (layer u x h rev) m
  rw [hz] at hh
  apply hh.trans
  have hl : 0 ≤ 1 + log m := by
    by_cases h : m = 0
    · simp [h]
    exact add_nonneg zero_le_one (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
  apply mul_le_mul_of_nonneg_left _ hl
  unfold fanCost
  simp_rw [links,sum_add_distrib]
  rw [two_mul]
  exact add_le_add (one_side g hn hm hu _ _ _ _) (one_side g hn hm hu _ _ _ _)

private lemma means_eq (u : T → ℝ) (x : T) (h : Bool) (m : ℕ) :
    rowMean (layer u x h false) m = rowMean (layer u (move x h m) h true) m := by
  unfold rowMean
  rw [← sum_range_reflect (layer u (move x h m) h true m) (m+1)]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  unfold layer
  congr 1
  cases h <;> ext <;> simp [grid,move,hj'] <;> omega

theorem axis_green (g : Geometry) (hn : 0 < n) (hm : m ≤ n) (hu : Torus n u)
    (x : T) (h : Bool) :
    (u (move x h m) - u x)^2 ≤ 8 * (1 + log m) * dirichlet g n u := by
  have h₁ := fan_bound g hn hm hu x h false
  have h₂ := fan_bound g hn hm hu (move x h m) h true
  rw [← means_eq] at h₂
  linarith only [h₁,h₂,sq_nonneg (2*rowMean (layer u x h false) m - u (move x h m) - u x)]

lemma log_lower {r : ℝ} (hr : 0 ≤ r) : 1/2 ≤ log (2+r) := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith [log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ 2+r by linarith)]

private lemma log_axis {r : ℝ} (hr : 0 ≤ r) (hm : (m:ℝ) ≤ 2 * r) :
    1 + log m ≤ 4 * log (2+r) := by
  have hh := log_lower hr
  have h₂ := log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ 2+r by linarith)
  by_cases h : m = 0
  · simp only [h,Nat.cast_zero,log_zero]; linarith
  have hl := log_le_log (show (0:ℝ) < m by positivity)
    (show (m:ℝ) ≤ 2*(2+r) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at hl
  linarith

lemma axis_reduced (g : Geometry) (hn : 0 < n) (hu : Torus n u)
    (x : T) (h : Bool) {r : ℝ} (hr : 0 ≤ r) (hm : (m:ℝ) ≤ 2*r) :
    (u (move x h m) - u x)^2 ≤ 32 * log (2+r) * dirichlet g n u := by
  have he : red n (move x h m) = red n (move x h (m%n)) := by
    cases h <;> ext <;> simp [red,reduce,move,Int.add_emod]
  rw [← hu.red_eq (move x h m),he,hu.red_eq]
  apply (axis_green g hn (Nat.mod_lt m hn).le hu x h).trans
  apply mul_le_mul_of_nonneg_right _ (dirichlet_nonneg _ _ _)
  have hb : ((m%n:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.mod_le m n
  linarith only [log_axis hr (hb.trans hm)]

end Orientation.Ext.Periodic

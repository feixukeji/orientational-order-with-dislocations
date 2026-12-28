import Orientation.Free.Geometry.Integral
import Orientation.Free.Geometry.Potential
import Orientation.Periodic.Green

/-! Reflect a scalar displacement in both axes. Each original axis edge
has at most four copies, and the two torus diagonals use two-step paths. -/
noncomputable section
open Real Finset
open Orientation.Ext.Periodic (dir0 dir1 Torus red red_id red_shift)
namespace Orientation.Ext.Free

variable {n : ℕ} {x y : T} {g : Geometry}

def axes (n : ℕ) := (active .tri n).filter fun e => e.2 = 0 ∨ e.2 = 1
def axisCost (n : ℕ) (u : T → ℝ) := ∑ e ∈ axes n, inc u e ^ 2

lemma axes_sub (g : Geometry) (n : ℕ) : axes n ⊆ active g n := by
  intro e he
  obtain ⟨hm,h⟩ := mem_filter.mp he
  obtain ⟨hx,_,hy⟩ := (active_iff _).mp hm
  exact (active_iff _).mpr ⟨hx,h.elim (fun h => h ▸ dir0 g) (fun h => h ▸ dir1 g),hy⟩

private def foldCoord (n : ℕ) (i : ℤ) := if i < n then i else 2*(n:ℤ)-i
private def fold (n : ℕ) (x : T) : T := (foldCoord n x.1,foldCoord n x.2)
private def mirror (n : ℕ) (u : T → ℝ) (x : T) := u (fold n (red (2*n) x))

private lemma mirror_torus (n : ℕ) (u : T → ℝ) : Torus (2*n) (mirror n u) := by
  intro x z
  rw [mirror,red_shift]
  rfl

private lemma mirror_closed (hn : 0 < n) (u : T → ℝ) (x : T)
    (hx : 0 ≤ x.1 ∧ x.1 ≤ 2*(n:ℤ) ∧ 0 ≤ x.2 ∧ x.2 ≤ 2*(n:ℤ)) :
    mirror n u x = u (fold n x) := by
  have hh (i : ℤ) (hi : 0 ≤ i) (he : i ≤ 2*(n:ℤ)) :
      foldCoord n (i % (↑(2*n:ℕ):ℤ)) = foldCoord n i := by
    push_cast
    rcases he.eq_or_lt with h|h
    · rw [h,Int.emod_self]; unfold foldCoord; split_ifs <;> omega
    · rw [Int.emod_eq_of_lt hi h]
  exact congrArg u (Prod.ext (hh _ hx.1 hx.2.1) (hh _ hx.2.2.1 hx.2.2.2))

private lemma mirror_eq (hn : 0 < n) (u : T → ℝ) (hx : x ∈ vertices n) :
    mirror n u x = u x := by
  simp [vertices,box] at hx
  rw [mirror_closed hn _ _ (by omega)]
  congr 1
  ext <;> simp [fold,foldCoord] <;> omega

private def copyEdge (n : ℕ) (i : Dir) (x : T) : Bond :=
  ((foldCoord n x.1 - (if i = 0 ∧ n ≤ x.1 then 1 else 0),
    foldCoord n x.2 - (if i = 1 ∧ n ≤ x.2 then 1 else 0)),i)

private def tag (n : ℕ) (x : T) : Bool × Bool :=
  (decide (x.1 < n),decide (x.2 < n))

private lemma copy_inj (n : ℕ) (i : Dir) :
    Function.Injective (fun x => (copyEdge n i x,tag n x)) := by
  intro x y h
  simp [copyEdge,tag,foldCoord] at h
  obtain ⟨⟨h₁,h₂⟩,hx,hy⟩ := h
  ext
  · by_cases hi : i = 0 <;> simp only [hi,true_and,false_and,↓reduceIte] at h₁ <;>
      split_ifs at h₁ <;> omega
  · by_cases hi : i = 1 <;> simp only [hi,true_and,false_and,↓reduceIte] at h₂ <;>
      split_ifs at h₂ <;> omega

private lemma copy_mem (hx : x ∈ box (2*n)) {i : Dir} (hi : i = 0 ∨ i = 1) :
    copyEdge n i x ∈ axes n := by
  simp [box] at hx
  rcases hi with rfl|rfl <;>
    simp [axes,active_iff,vertices,box,copyEdge,foldCoord,a,b,dir0,dir1] <;>
    split_ifs <;> omega

private lemma copy_eq (hn : 0 < n) (u : T → ℝ) (hx : x ∈ box (2*n))
    {i : Dir} (hi : i = 0 ∨ i = 1) :
    inc (mirror n u) (x,i) ^ 2 = inc u (copyEdge n i x) ^ 2 := by
  simp [box] at hx
  have hs : 0 ≤ (x+step i).1 ∧ (x+step i).1 ≤ 2*(n:ℤ) ∧
      0 ≤ (x+step i).2 ∧ (x+step i).2 ≤ 2*(n:ℤ) := by
    rcases hi with rfl | rfl <;> simp [a,b] <;> omega
  rw [inc,mirror_closed hn _ (x+step i) hs,mirror_closed hn _ x (by omega)]
  have h (k : ℤ) : foldCoord n (k+1) =
      if k < n then foldCoord n k + 1 else foldCoord n k - 1 := by
    unfold foldCoord
    split_ifs <;> omega
  rcases hi with rfl|rfl
  · rcases lt_or_ge x.1 (n:ℤ) with hl|hl
    · simp [inc,copyEdge,fold,a,h,hl,not_le.mpr hl]
    · simp [inc,copyEdge,fold,a,h,hl,not_lt.mpr hl,sub_sq_comm]
  · rcases lt_or_ge x.2 (n:ℤ) with hl|hl
    · simp [inc,copyEdge,fold,b,h,hl,not_le.mpr hl]
    · simp [inc,copyEdge,fold,b,h,hl,not_lt.mpr hl,sub_sq_comm]

private lemma mirror_row (hn : 0 < n) (u : T → ℝ) {i : Dir} (hi : i = 0 ∨ i = 1) :
    ∑ x ∈ box (2*n), inc (mirror n u) (x,i) ^ 2 ≤ 4 * axisCost n u := by
  let f := fun x => (copyEdge n i x,tag n x)
  let E := axes n ×ˢ (univ : Finset (Bool × Bool))
  have hs : (box (2*n)).image f ⊆ E := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨copy_mem hx hi,mem_univ _⟩
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun z => inc u z.1 ^ 2) hs
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image (copy_inj n i).injOn] at hu
  rw [sum_congr rfl (fun x hx => copy_eq hn u hx hi)]
  apply hu.trans_eq
  simp [E,sum_product,axisCost,mul_sum]

private lemma mirror_energy (g : Geometry) (hn : 0 < n) (u : T → ℝ) :
    Periodic.dirichlet g (2*n) (mirror n u) ≤ 40 * axisCost n u := by
  let w := mirror n u
  let L := box (2*n)
  have ht := Periodic.torus_inc (mirror_torus n u)
  have row (i : Dir) (hi : i = 0 ∨ i = 1) (z : T) :
      ∑ x ∈ L, inc w (x+z,i) ^ 2 ≤ 4 * axisCost n u := by
    have hs : Torus (2*n) (fun x => inc w (x,i) ^ 2) :=
      fun x v => congrArg (· ^ 2) (ht i x v)
    rw [Periodic.sum_shift (by omega : 0 < 2*n) hs z]
    exact mirror_row hn u hi
  have h0 := mirror_row hn u (i := 0) (Or.inl rfl)
  have h1 := mirror_row hn u (i := 1) (Or.inr rfl)
  have h2 (x : T) : inc w (x,2)^2 ≤ 2 * inc w (x+(-a),0)^2 + 2 * inc w (x+(-a),1)^2 := by
    have he : inc w (x,2) = inc w (x+(-a),1) - inc w (x+(-a),0) := by
      simp [inc,show x+(b-a) = x+(-a)+b by abel]
    rw [he]
    linarith only [sq_nonneg (inc w (x+(-a),1) + inc w (x+(-a),0))]
  have h3 (x : T) : inc w (x,3)^2 ≤ 2 * inc w (x,0)^2 + 2 * inc w (x+a,1)^2 := by
    have he : inc w (x,3) = inc w (x,0) + inc w (x+a,1) := by simp [inc,← add_assoc]
    rw [he]
    linarith only [sq_nonneg (inc w (x,0) - inc w (x+a,1))]
  have h₂ := sum_le_sum (s := L) fun x _ => h2 x
  have h₃ := sum_le_sum (s := L) fun x _ => h3 x
  simp only [sum_add_distrib,← mul_sum] at h₂ h₃
  rw [Periodic.dirichlet,bonds,sum_product,sum_comm]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ (dirs g))
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans
  rw [Fin.sum_univ_four]
  change (∑ x ∈ L, inc w (x,0)^2) + (∑ x ∈ L, inc w (x,1)^2) +
    (∑ x ∈ L, inc w (x,2)^2) + (∑ x ∈ L, inc w (x,3)^2) ≤ _
  linarith only [h0,h1,h₂,h₃,row 0 (Or.inl rfl) (-a),row 1 (Or.inr rfl) (-a),
    row 1 (Or.inr rfl) a]

theorem green (g : Geometry) (hn : 0 < n) (hx : x ∈ vertices n) (hy : y ∈ vertices n)
    (u : T → ℝ) :
    (u x - u y)^2 ≤ 5120 * log (2+distance g x y) * axisCost n u := by
  have h := Periodic.green g (by omega : 0 < 2*n) (mirror_torus n u) y (x-y)
  rw [show y+(x-y) = x by abel,mirror_eq hn u hx,mirror_eq hn u hy] at h
  have hl : 0 ≤ log (2+distance g x y) :=
    log_nonneg (by unfold distance; linarith [sqrt_nonneg (sq (point g (x-y)))])
  apply h.trans
  exact (mul_le_mul_of_nonneg_left (mirror_energy g hn u)
    (show 0 ≤ 128 * log (2+distance g x y) by positivity)).trans_eq (by ring)

theorem gradient_green (g : Geometry) (hn : 0 < n) (hx : x ∈ vertices n)
    (hy : y ∈ vertices n) (u : T → V) (v : V) :
    (dot v (u x) - dot v (u y))^2 ≤
      5120 * sq v * log (2+distance g x y) * normSq g n (inc u) := by
  let f := fun z => dot v (u z)
  have hh : axisCost n f ≤ sq v * normSq g n (inc u) := by
    rw [normSq,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (axes_sub g n)
      (fun _ _ _ => mul_nonneg (sq_nonneg' _) (sq_nonneg' _)))
    apply sum_le_sum
    intro e _
    rw [show inc f e = dot v (inc u e) by simp [inc,f,dot]; ring]
    exact sq_dot_le _ _
  have hl : 0 ≤ log (2+distance g x y) :=
    log_nonneg (by unfold distance; linarith [sqrt_nonneg (sq (point g (x-y)))])
  exact (green g hn hx hy f).trans ((mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 5120 * log (2+distance g x y) by positivity)).trans_eq (by ring))

end Orientation.Ext.Free

import Orientation.StatementExtensions
import Orientation.Geometry

/-! Dual differences of a zero-extended test. The exceptional cells form
the perimeter of the (n+1)-by-(n+1) array, including its corners. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Free

def inside (n : ℕ) : Region := Ico (1 : ℤ) n ×ˢ Ico (1 : ℤ) n
def rim (n : ℕ) := box (n+1) \ inside n

lemma card_box (n : ℕ) : (box n).card = n^2 := by
  simp [box,pow_two]

lemma inside_mem {n : ℕ} {x : T} (hx : x ∈ inside n) :
    x ∈ box n ∧ x-a ∈ box n ∧ x-b ∈ box n := by
  simp [inside] at hx
  simp [box,a,b]
  omega

lemma card_rim {n : ℕ} (hn : 1 ≤ n) : (rim n).card = 4*n := by
  have hi : inside n ⊆ box (n+1) := by
    intro x hx
    simp [inside] at hx
    simp [box]; omega
  have hc : (inside n).card = (n-1)^2 := by
    simp [inside,pow_two,show ((n:ℤ)-1).toNat = n-1 by omega]
  rw [rim,card_sdiff_of_subset hi,card_box,hc]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

lemma outside {n : ℕ} {x : T} (h : x ∉ box (n+1)) :
    x ∉ box n ∧ x-a ∉ box n ∧ x-b ∉ box n := by
  simp [box,a,b] at *
  omega

def last (g : Geometry) := if g = .tri then false else true
def regular (g : Geometry) (h : Face → V) (M L : ℝ) : Prop :=
  (∀ f, sq (h f) ≤ M) ∧
  ∀ x : T, ∀ z ∈ ({0,a,b} : Region), sq (h (x,true) - h (x-z,last g)) ≤ L

lemma dual_formula (g : Geometry) (h : Face → V) (x : T) :
    dualCost g h x =
      sq (h (x,true) - h (x-a,last g)) + sq (h (x,true) - h (x-b,last g)) +
        (if g = .tri then sq (h (x,true) - h (x,last g)) else 0) := by
  have hs (u v : V) : sq (u-v) = sq (v-u) := by simp [sq,dot]; ring
  cases g
  · simp only [dualCost,last,↓reduceIte,Fin.sum_univ_three]
    change sq (h (x,true) - h (x-b,false)) + sq (h (x-a,false) - h (x,true)) +
      sq (h (x,true) - h (x,false)) = _
    rw [hs (h (x-a,false)),add_comm (sq (h (x,true) - h (x-b,false)))]
  · simp [dualCost,last]

lemma extend_apply (n : ℕ) (A : Region) (h : Face → V) (x : T) (j : Bool) :
    extend (.free n) A h (x,j) = if x ∈ box n then h (x,j) else 0 := by
  by_cases hx : x ∈ box n <;> simp [extend,reduce,faceSites,cells,hx]

theorem cost_bound {n : ℕ} (hn : 1 ≤ n) (A : Region) {g : Geometry} {h : Face → V}
    {M L : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L) (hh : regular g h M L) :
    cost g (.free n) A h ≤ 12 * (n:ℝ)^2 * L + 12 * n * M := by
  let H := extend (.free n) A h
  let d := dualCost g H
  have hout (x : T) (hx : x ∉ box (n+1)) : d x = 0 := by
    obtain ⟨h₁,h₂,h₃⟩ := outside hx
    simp [d,dual_formula,H,extend_apply,h₁,h₂,h₃]
  let edge := fun (x z : T) => sq (H (x,true) - H (x-z,last g))
  let extra := fun x => if x ∈ rim n then M else 0
  have he (x : T) (hx : x ∈ box (n+1)) (z : T) (hz : z ∈ ({0,a,b} : Region)) :
      edge x z ≤ L + extra x := by
    have hu := hh.2 x z hz
    simp only [edge,H,extend_apply]
    by_cases h' : x ∈ inside n
    · obtain ⟨hi,ha,hb⟩ := inside_mem h'
      have hz' : x-z ∈ box n := by
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl|rfl <;> simp [hi,ha,hb]
      simpa [hi,hz',extra,rim,h'] using hu
    · rw [show extra x = M by simp [extra,rim,hx,h']]
      split_ifs
      · exact hu.trans (le_add_of_nonneg_right hm)
      · rw [sub_zero]; exact (hh.1 _).trans (le_add_of_nonneg_left hl)
      · rw [zero_sub,show ∀ v : V, sq (-v) = sq v from fun v => by simp [sq,dot]]
        exact (hh.1 _).trans (le_add_of_nonneg_left hl)
      · rw [sub_zero,sq_zero]; exact add_nonneg hl hm
  have hd (x : T) (hx : x ∈ box (n+1)) : d x ≤ 3*L + 3*extra x := by
    have ha := he x hx a (by simp)
    have hb := he x hx b (by simp)
    have h₀ := he x hx 0 (by simp)
    simp only [edge,sub_zero] at ha hb h₀
    rw [show d x = dualCost g H x from rfl,dual_formula]
    split
    · linarith
    · linarith [sq_nonneg' (H (x,true) - H (x,last g))]
  have heq : ∑ x ∈ box (n+1), extra x = (4*n:ℝ) * M := by
    unfold extra
    rw [← sum_filter,show (box (n+1)).filter (· ∈ rim n) = rim n by
      ext x; simp [rim],sum_const,nsmul_eq_mul,card_rim hn]
    push_cast
    rfl
  change (∑ᶠ x, d x) ≤ _
  rw [finsum_eq_sum_of_support_subset _ (s := box (n+1)) (fun x hx =>
    by_contra fun hu => hx (hout x hu))]
  apply (sum_le_sum hd).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_box,← mul_sum,heq]
  push_cast
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh' : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hh' hl]

end Orientation.Ext.Free

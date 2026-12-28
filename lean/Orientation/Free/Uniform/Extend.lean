import Orientation.Free.Uniform.Reflect

/-! Reflection and cutoff in one axis, followed by transposition and
the same operation in the other axis. The cutoff vanishes exactly at
the two new endpoints, including for odd side lengths. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Free.Grid

def m (n : ℕ) : ℤ := (n/2 : ℕ)
def band (n : ℕ) := Ico (0:ℤ) (m n)
def outer (n : ℕ) := Ico (-m n) ((n:ℤ)+m n)
def fade (n : ℕ) (k : ℤ) : ℝ := 1 - (k:ℝ)/(m n:ℝ)
def extend (n : ℕ) (u : Map) : Map := fun i j =>
  if i < 0 then fade n (-i) • reflect (u (-i) j) (u (2*(-i)) j)
  else if n < i then fade n (i-n) • reflect (u (n-(i-n)) j) (u (n-2*(i-n)) j)
  else u i j

def cost (n : ℕ) (u : Map) (i j : ℤ) := aug n (col u i j) (col u (i+1) j)

variable {n : ℕ} {k : ℤ}

lemma cost_nn (n : ℕ) (u : Map) (i j : ℤ) : 0 ≤ cost n u i j := aug_nn _ _ _
lemma cost_flip (n : ℕ) (u : Map) (i j : ℤ) : cost n (flip u) j i = cost n u i j := by
  have ht := tile_flip u i j
  unfold cost aug
  rw [show strain (col (flip u) j i) (col (flip u) (j+1) i) = strain _ _ from ht]
  simp [size,col,flip,sq,dot]
  ring

lemma limits (hn : 2 ≤ n) : 0 < m n ∧ 2*m n ≤ n ∧ (n:ℤ) ≤ 3*m n := by
  unfold m
  omega

lemma fade_sq (hn : 2 ≤ n) (hk : 0 ≤ k) (hk' : k ≤ m n) : fade n k ^ 2 ≤ 1 := by
  have hp : (0:ℝ) < m n := by exact_mod_cast (limits hn).1
  have ha : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hb : (k:ℝ) ≤ m n := by exact_mod_cast hk'
  have hd := div_le_one_of_le₀ hb hp.le
  unfold fade
  nlinarith [div_nonneg ha hp.le]

lemma fade_diff (hn : 2 ≤ n) (k : ℤ) : (n:ℝ)^2 * (fade n (k+1) - fade n k)^2 ≤ 9 := by
  have hp : (0:ℝ) < m n := by exact_mod_cast (limits hn).1
  have hh : (n:ℝ) ≤ 3 * m n := by exact_mod_cast (limits hn).2.2
  have he : fade n (k+1) - fade n k = -(1 / (m n:ℝ)) := by
    simp [fade,add_div]
  rw [he,neg_sq,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg n) hh 2]

lemma extend_mid (u : Map) {i : ℤ} (hi : i ∈ L n) (j : ℤ) : extend n u i j = u i j := by
  simp [I,L] at hi
  simp [extend,not_lt.mpr hi.1,not_lt.mpr hi.2]

lemma extend_left (u : Map) (n : ℕ) (hk : 0 ≤ k) (j : ℤ) :
    extend n u (-k) j = fade n k • reflect (u k j) (u (2*k) j) := by
  rcases hk.eq_or_lt with h|h
  · subst k
    simp [extend,fade,reflect_self]
  · simp [extend,h]

lemma extend_right (u : Map) (n : ℕ) (hk : 0 ≤ k) (j : ℤ) :
    extend n u (n+k) j = fade n k • reflect (u (n-k) j) (u (n-2*k) j) := by
  rcases hk.eq_or_lt with h|h
  · subst k
    simp [extend,fade,reflect_self]
  · simp [extend,h,show ¬ (n:ℤ)+k < 0 by omega]

lemma col_left (u : Map) (n : ℕ) (hk : 0 ≤ k) (j : ℤ) :
    col (extend n u) (-k) j = fade n k • combine (col u k j) (col u (2*k) j) := by
  simp only [col,extend_left u n hk,combine]
  rfl

lemma col_right (u : Map) (n : ℕ) (hk : 0 ≤ k) (j : ℤ) :
    col (extend n u) (n+k) j =
      fade n k • combine (col u (n-k) j) (col u (n-2*k) j) := by
  simp only [col,extend_right u n hk,combine]
  rfl

lemma cost_mid (u : Map) {i : ℤ} (hi : i ∈ I n) (j : ℤ) :
    cost n (extend n u) i j = cost n u i j := by
  have hi' : i+1 ∈ L n := by simp [L,I] at *; omega
  simp only [cost,col,extend_mid u (in_L hi),extend_mid u hi']

lemma cost_left (hn : 2 ≤ n) (u : Map) (hk : k ∈ band n) (j : ℤ) :
    cost n (extend n u) (-(k+1)) j ≤
      55808 * (cost n u k j + cost n u (2*k) j + cost n u (2*k+1) j) := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  rw [cost,show -(k+1)+1 = -k by omega,col_left u n (show 0 ≤ k+1 by omega),
    col_left u n ha,show 2*(k+1) = 2*k+1+1 by omega]
  apply (taper n _ _ (fade_sq hn (by omega) (by omega)) (fade_sq hn ha hb.le)
    (by rw [sub_sq_comm]; exact fade_diff hn k)).trans
  have h := combine_aug n (col u k j) (col u (k+1) j) (col u (2*k) j)
    (col u (2*k+1) j) (col u (2*k+1+1) j)
  unfold cost
  linarith only [h]

lemma cost_right (hn : 2 ≤ n) (u : Map) (hk : k ∈ band n) (j : ℤ) :
    cost n (extend n u) (n+k) j ≤
      55808 * (cost n u (n-k-1) j + cost n u (n-2*k-2) j + cost n u (n-2*k-1) j) := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  rw [cost,add_assoc,col_right u n ha,col_right u n (show 0 ≤ k+1 by omega)]
  apply (taper n _ _ (fade_sq hn ha hb.le) (fade_sq hn (by omega) (by omega)) (fade_diff hn k)).trans
  have h := combine_aug n (col u (n-k-1) j) (col u (n-k) j) (col u (n-2*k-2) j)
    (col u (n-2*k-1) j) (col u (n-2*k) j)
  unfold cost
  rw [show (n:ℤ)-(k+1) = n-k-1 by omega,show (n:ℤ)-2*(k+1) = n-2*k-2 by omega,
    show (n:ℤ)-2*k-2+1 = n-2*k-1 by omega,sub_add_cancel,sub_add_cancel]
  linarith only [h]

lemma extend_bound (hn : 2 ≤ n) (u : Map) (j : ℤ) :
    ∑ i ∈ outer n, cost n (extend n u) i j ≤ 334849 * ∑ i ∈ I n, cost n u i j := by
  let A := (band n).image (fun k => -(k+1))
  let B := (band n).image (fun k => (n:ℤ)+k)
  let f := fun i => cost n (extend n u) i j
  let w := fun i => cost n u i j
  have hsub : outer n ⊆ I n ∪ (A ∪ B) := by
    intro i hi
    rw [mem_union,mem_union]
    simp [outer] at hi
    by_cases ha : i < 0
    · exact Or.inr (Or.inl (mem_image.mpr ⟨-i-1,by simp [band]; omega,by omega⟩))
    by_cases hb : i < n
    · exact Or.inl (by simp [I]; omega)
    exact Or.inr (Or.inr (mem_image.mpr ⟨i-n,by simp [band]; omega,by omega⟩))
  have hnon (i) : 0 ≤ f i := cost_nn _ _ _ _
  have hmid : ∑ i ∈ I n, f i = ∑ i ∈ I n, w i := sum_congr rfl fun _ h => cost_mid u h j
  have h := (limits hn).2.1
  have row (φ : ℤ → ℤ) (hi : Function.Injective φ) (hm : ∀ k ∈ band n, φ k ∈ I n) :
      ∑ k ∈ band n, w (φ k) ≤ ∑ i ∈ I n, w i := sum_inj φ hi hm w (fun _ => cost_nn _ _ _ _)
  have hL : ∑ i ∈ A, f i ≤ 167424 * ∑ i ∈ I n, w i := by
    unfold A
    rw [sum_image (by intro x _ y _ he; dsimp at he; omega)]
    apply (sum_le_sum (s := band n) fun k hk => cost_left hn u hk j).trans
    rw [← mul_sum,sum_add_distrib,sum_add_distrib]
    have h₁ := row (fun k => k) Function.injective_id (by simp [I,band]; omega)
    have h₂ := row (fun k => 2*k) (by intro a b he; dsimp at he; omega) (by simp [I,band]; omega)
    have h₃ := row (fun k => 2*k+1) (by intro a b he; dsimp at he; omega) (by simp [I,band]; omega)
    unfold w at *
    linarith only [h₁,h₂,h₃]
  have hR : ∑ i ∈ B, f i ≤ 167424 * ∑ i ∈ I n, w i := by
    unfold B
    rw [sum_image (by intro x _ y _ he; dsimp at he; omega)]
    apply (sum_le_sum (s := band n) fun k hk => cost_right hn u hk j).trans
    rw [← mul_sum,sum_add_distrib,sum_add_distrib]
    have h₁ := row (fun k => n-k-1) (by intro a b he; dsimp at he; omega) (by simp [I,band]; omega)
    have h₂ := row (fun k => n-2*k-2) (by intro a b he; dsimp at he; omega) (by simp [I,band]; omega)
    have h₃ := row (fun k => n-2*k-1) (by intro a b he; dsimp at he; omega) (by simp [I,band]; omega)
    unfold w at *
    linarith only [h₁,h₂,h₃]
  have hU := cover_sum (show A ∪ B ⊆ A ∪ B from Subset.rfl) f hnon
  change ∑ i ∈ outer n, f i ≤ 334849 * ∑ i ∈ I n, w i
  linarith only [cover_sum hsub f hnon,hmid,hL,hR,hU]

def wide (n : ℕ) (u : Map) : Map := flip (extend n (flip (extend n u)))

lemma wide_mid (u : Map) {i j : ℤ} (hi : i ∈ L n) (hj : j ∈ L n) : wide n u i j = u i j := by
  simp only [wide,flip,extend_mid _ hj,extend_mid _ hi,Prod.swap_swap]

lemma end_zero (hn : 2 ≤ n) (u : Map) (j : ℤ) :
    extend n u (-m n) j = 0 ∧ extend n u (n + m n) j = 0 := by
  have h := (limits hn).1
  have hf : fade n (m n) = 0 := by simp [fade,h.ne']
  rw [extend_left u n h.le,extend_right u n h.le,hf,zero_smul,zero_smul]
  exact ⟨rfl,rfl⟩

lemma wide_zero (hn : 2 ≤ n) (u : Map) (i : ℤ) :
    wide n u i (-m n) = 0 ∧ wide n u i (n+m n) = 0 ∧
    wide n u (-m n) i = 0 ∧ wide n u (n+m n) i = 0 := by
  have h := end_zero hn (flip (extend n u)) i
  have keep (v : Map) (j : ℤ) (hh : ∀ k, v k j = 0) : extend n v i j = 0 := by
    simp [extend,hh,reflect,show ((0,0) : V) = 0 from rfl]
  refine ⟨congrArg Prod.swap h.1,congrArg Prod.swap h.2,?_,?_⟩
  · exact congrArg Prod.swap (keep (flip (extend n u)) _ fun k => congrArg Prod.swap (end_zero hn u k).1)
  · exact congrArg Prod.swap (keep (flip (extend n u)) _ fun k => congrArg Prod.swap (end_zero hn u k).2)

lemma wide_bound (hn : 2 ≤ n) (u : Map) :
    ∑ i ∈ outer n, ∑ j ∈ outer n, cost n (wide n u) i j ≤
      334849^2 * ∑ i ∈ I n, ∑ j ∈ I n, cost n u i j := by
  unfold wide
  simp_rw [cost_flip]
  apply (sum_le_sum (s := outer n) fun i _ => extend_bound hn (flip (extend n u)) i).trans
  rw [← mul_sum,sum_comm,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [cost_flip]
  rw [sum_comm (s := I n) (t := I n),mul_sum]
  exact sum_le_sum fun j _ => extend_bound hn u j

end Orientation.Ext.Free.Grid

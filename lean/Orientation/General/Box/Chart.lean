import Orientation.General.Box.Counting

/-! Short lifts of faces. Each selected stress lies in an injective
chart, including its finite difference stencil. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint
variable (G : Grid)

def around (p q : Face) : Face := G.lift q (G.realize p q).choose
lemma around_eq (p q) : sep p (G.around p q) = G.apart p q :=
  le_antisymm (G.realize _ _).choose_spec (G.apart_le_lift _ _ _)
lemma around_pair (p q f h) : G.apart f h ≤ sep (G.around p f) (G.around q h) :=
  G.apart_lifts _ _ _ _
lemma around_down (p : Face) {q} (hq : q ∈ G.F) : G.down (G.around p q) = q :=
  (G.down_lift _ _).trans (G.down_id hq)

lemma apart_down (p q) : G.apart (G.down p) (G.down q) ≤ sep p q := by
  obtain ⟨z,hz⟩ := G.lift_down p
  obtain ⟨w,hw⟩ := G.lift_down q
  exact (G.apart_lifts _ _ z w).trans_eq (by rw [hz,hw])

lemma down_close {p q : Face} (h : G.down p = G.down q) (hd : sep p q < G.n) : p = q := by
  by_cases hw : G.periodic
  · have key (u v : ℤ) (h : u % (G.n : ℤ) = v % (G.n : ℤ)) (h' : (u-v).natAbs < G.n) : u = v := by
      have dv : (G.n:ℤ) ∣ u-v := by
        rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,h,sub_self,Int.zero_emod]
      exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by simpa using h'))
    simp only [down,dom,hw,↓reduceIte,reduce,Prod.mk.injEq] at h
    simp only [sep,boxDist,abs_eq_max_neg] at hd
    exact Prod.ext (Prod.ext (key _ _ h.1.1 (by omega)) (key _ _ h.1.2 (by omega))) h.2
  · simpa [down,dom,hw,reduce] using h

variable {G} {b c : Block} {B : Finset Block} {p q f : Face} {k t : ℕ}

lemma short_inside (hp : 256*innerR t < G.depth p) (hf : sep p f ≤ 100*innerR t) :
    G.down f ∈ G.F := by
  by_cases hw : G.periodic
  · exact G.down_mem f hw
  simp [depth,hw] at hp
  simp only [sep_le,boxDist,abs_eq_max_neg] at hf
  simp [F,down,dom,hw,reduce,box]
  have h := inner_ge t
  omega

lemma short_unique (hp : 256*innerR t < G.depth p)
    (hf : sep p f ≤ 100*innerR t) (hq : sep p q ≤ 100*innerR t)
    (he : G.down f = G.down q) : f = q := by
  apply G.down_close he
  have hu := sep_tri f p q
  rw [sep_comm f p] at hu
  have := G.depth_le p
  omega

lemma around_short (hp : 256*innerR t < G.depth p) (hm : p ∈ G.F)
    (hf : sep p f ≤ 100*innerR t) : G.around p (G.down f) = f := by
  have hh := G.apart_down p f
  rw [G.down_id hm] at hh
  exact short_unique hp (by rw [around_eq]; exact hh.trans hf) hf
    (G.around_down p (short_inside hp hf))

lemma near_pair (hp : 256*innerR t < G.depth p)
    (hf : G.apart p f ≤ 25*innerR t) (hq : G.apart p q ≤ 25*innerR t) :
    sep (G.around p f) (G.around p q) = G.apart f q := by
  let u := G.around p f
  let v := G.around p q
  let w := G.around u v
  have hv : sep p v ≤ 25*innerR t := by unfold v; rwa [around_eq]
  have hu : sep p u ≤ 25*innerR t := by unfold u; rwa [around_eq]
  have he : G.apart u v = G.apart f q := by
    have ht (x y z w) : G.apart (G.lift x z) (G.lift y w) = G.apart x y := by
      apply le_antisymm
      · obtain ⟨r,hr⟩ := G.realize x y
        apply (G.apart_le_lift _ _ (r+z-w)).trans
        rw [lift_add,show w+(r+z-w) = r+z by abel,shift_sep,add_sub_cancel_right]
        exact hr
      · obtain ⟨r,hr⟩ := G.realize (G.lift x z) (G.lift y w)
        rw [lift_add] at hr
        exact (G.apart_lifts _ _ _ _).trans hr
    exact ht _ _ _ _
  have hdist : sep u w = G.apart f q := (G.around_eq u v).trans he
  have hw : sep p w ≤ 100*innerR t := by
    have hh := G.apart_tri f p q
    rw [G.apart_comm f p] at hh
    have := sep_tri p u w
    omega
  have hwv : w = v := short_unique hp hw (by omega) (G.down_lift v _)
  rw [hwv] at hdist
  exact hdist

lemma gap (hk : wide k) (hs : G.apartAt k B) (hb : b ∈ B) (hc : c ∈ B)
    (hne : b ≠ c) (hl : G.order c ≤ G.order b)
    (hp : p ∈ b.S) (hq : q ∈ c.S) : 80000 * 2^(G.order c) < G.apart p q := by
  have hh := hs b hb c hc hne
  rw [min_eq_right (show G.last k c ≤ G.last k b from freeze_mono _ hl)] at hh
  have h₁ : 80000 ≤ (2:ℕ)^k := by
    have h : 80000 ≤ (2:ℝ)^k := by unfold wide at hk; linarith [growth_pos]
    exact_mod_cast h
  have h₂ : (2:ℕ)^(k+G.order c) ≤ 2^G.last k c :=
    Nat.pow_le_pow_right (by decide) (by unfold last freeze; omega)
  rw [pow_add] at h₂
  exact ((Nat.mul_le_mul_right _ h₁).trans h₂).trans_lt
    (lt_of_not_ge fun he => hh ⟨p,hp,q,hq,he⟩)

lemma small (h : G.Chosen k b t p) : 4096 * innerR t ≤ 2^(G.order b) := by
  have he := Nat.pow_le_pow_right (n := 2) (by decide) h.1
  rw [pow_add] at he
  unfold innerR
  omega

end Orientation.Ext.Grid

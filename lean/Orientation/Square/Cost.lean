import Orientation.Square.Split

/-! Work against a finite field and the ordinary (non-modular) version of
the square test cost. Only the ordinary boundary potential is differenced. -/
noncomputable section
open Function
namespace Orientation.Ext.Square

lemma split_pairing {D : Finset Bond} {G : Field} {s : Bond → ℝ} {h : Test}
    (he : ∀ e, cut D G e = s e • vector .square e.2 + dual h e)
    {X : Field} (hx : HasFiniteSupport X) :
    ∑ e ∈ D, dot (G e) (X e) =
      (∑ᶠ e, s e * P X e) + ∑ᶠ x, pairing h X x := by
  have hp : HasFiniteSupport (fun e => s e * P X e) := by
    apply Set.Finite.subset hx
    intro e hu hz
    exact hu (by simp [P,hz,dot])
  rw [adjoint h hx,← finsum_add_distrib hp (finite_dot hx (dual h))]
  have hu (e : Bond) : s e * P X e + dot (dual h e) (X e) = dot (cut D G e) (X e) := by
    rw [he]
    simp [P,dot]
    ring
  simp_rw [hu]
  rw [finsum_eq_sum_of_support_subset _ (s := D)]
  · exact Finset.sum_congr rfl fun e he' => by simp [cut,he']
  · exact fun e he' => by_contra fun hn => he' (by simp [cut,dot,hn])

def cost (h : Test) (x : T) : ℝ :=
  sq (h.base x - h.base (x-b)) + sq (h.base (x-a) - h.base x) +
    sq (h.down x) + sq (h.up x)

private lemma sq_three (u v w : V) :
    sq (u+v+w) ≤ 2 * sq u + 4 * sq v + 4 * sq w := by
  rw [add_assoc]
  linarith [sq_add_le u (v+w),sq_add_le v w]

lemma cost_le (h : Test) (x : T) :
    cost h x ≤ 2 * sq (dual h (x,0)) + 2 * sq (dual h (x,1)) +
      9 * sq (dual h (x+a,2)) + 5 * sq (dual h (x,3)) + 4 * sq (dual h (x-a,3)) := by
  have hh : dual h (x,0) + (-h.down x) + (-h.up x) = h.base x - h.base (x-b) := by
    simp [dual]
    abel
  have hv : dual h (x,1) + h.down x + (-h.up (x-a)) = h.base (x-a) - h.base x := by
    simp [dual]
    abel
  have hn (v : V) : sq (-v) = sq v := by simp [sq,dot]
  have hx : dual h (x+a,2) = h.down x := by simp [dual]
  have h₁ := sq_three (dual h (x,0)) (-h.down x) (-h.up x)
  have h₂ := sq_three (dual h (x,1)) (h.down x) (-h.up (x-a))
  rw [hh,hn,hn] at h₁
  rw [hv,hn] at h₂
  rw [cost,hx,dual₃,dual₃,hn,hn]
  linarith

/-- Partial sums of the site costs require no finiteness of the potential. -/
lemma cost_bound (h : Test) {K : ℝ} (hb : ∀ S : Finset Bond, ∑ e ∈ S, sq (dual h e) ≤ K)
    (L : Region) : ∑ x ∈ L, cost h x ≤ 22 * K := by
  have hs (i : Dir) (z : T) : ∑ x ∈ L, sq (dual h (x+z,i)) ≤ K := by
    have hi : Injective (fun x => (x+z,i)) := by intro x y he; simpa using he
    have hh := hb (L.image (fun x => (x+z,i)))
    rw [Finset.sum_image hi.injOn] at hh
    exact hh
  have h₀ := hs 0 0
  have h₁ := hs 1 0
  have h₃ := hs 3 0
  have hm := hs 3 (-a)
  simp only [add_zero,← sub_eq_add_neg] at h₀ h₁ h₃ hm
  have hL := Finset.sum_le_sum (s := L) fun x _ => cost_le h x
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hL
  linarith [hs 2 a]

theorem split_test_cost (D : Finset Bond) (G : Field) :
    ∃ (s : Bond → ℝ) (h : Test),
      (∀ e, cut D G e = s e • vector .square e.2 + dual h e) ∧
      (∀ X : Field, HasFiniteSupport X → ∑ e ∈ D, dot (G e) (X e) =
        (∑ᶠ e, s e * P X e) + ∑ᶠ x, pairing h X x) ∧
      ∀ (S : Finset Bond) (L : Region), (∑ e ∈ S, s e ^ 2) + (∑ x ∈ L, cost h x) ≤
        9706 * ∑ e ∈ D, sq (G e) := by
  obtain ⟨s,h,he,hb⟩ := split_test D G
  refine ⟨s,h,he,fun _ hx => split_pairing he hx,fun S L => ?_⟩
  have hh (U : Finset Bond) : ∑ e ∈ U, sq (dual h e) ≤ 422 * ∑ e ∈ D, sq (G e) :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hb U)
  have hz : 0 ≤ ∑ e ∈ S, sq (dual h e) := Finset.sum_nonneg fun _ _ => sq_nonneg' _
  linarith [hb S,cost_bound h hh L]

end Orientation.Ext.Square

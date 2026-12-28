import Orientation.Square.Compare
import Orientation.Square.Cost

/-! The three independent dual coordinates, evaluated on a fixed-exterior
sample. In the second triangulation only circuit 2 carries a test. -/
noncomputable section
open Function Finset
namespace Orientation.Ext.Square

variable {Λ : Region}

lemma slip_outside (p : FixedDraw Λ) (e : Bond) (he : e ∉ active Λ) :
    (state p).2 e = 0 := by
  have hr : rep (.fixed Λ) e = e := rfl
  simp only [state,install,hr,dite_eq_right he]
  rfl

lemma raw_outside (p : FixedDraw Λ) (e : Bond) (he : e ∉ active Λ) :
    raw .square (state p) e = 0 := by
  have hv (x : T) (hx : x ∉ Λ) : phys .square ((state p).1 x) = 0 := by
    simp [state,install,reduce,mobile,hx,phys]
  rw [raw,inc_zero_outside Λ _ hv e he,slip_outside p e he,point_zero,sub_zero]

lemma raw_finite (p : FixedDraw Λ) : HasFiniteSupport (raw .square (state p)) :=
  (active Λ).finite_toSet.subset fun e h => by_contra fun hn => h (raw_outside p e hn)

lemma panel_first (p : FixedDraw Λ) (h : Face → V) :
    ∑ f ∈ faces Λ, dot (h f) (point .square (first p f)) =
      ∑ f ∈ panel Λ, dot (h f) (point .square (first p f)) :=
  sum_subset (faces_subset_panel Λ) fun f _ hf => by simp [first_outside p f hf,dot]

def Test.other (h : Test) (f : Face) : V := if f.2 then h.up f.1 else 0

lemma siteCost_other (Λ : Region) (h : Test) :
    siteCost Λ h.other = ∑ x ∈ cells (.fixed Λ), sq (h.up x) := by
  simp [siteCost,panel,sum_product,Test.other]

lemma pairing_outside (p : FixedDraw Λ) (h : Test) (x : T) (hx : x ∉ cells (.fixed Λ)) :
    pairing h (raw .square (state p)) x = 0 := by
  have hc := circuit_outside _ (raw_outside p) x hx
  rw [pairing,← (circuit_pair _ _).1]
  simp [hc,dot]

lemma pairing_local (p : FixedDraw Λ) (h : Test) (x : T) :
    pairing h (raw .square (state p)) x =
      -(∑ i : Bool, dot (h.tri (x,i)) (point .square (first p (x,i)))) -
        ∑ i : Bool, dot (h.other (x,i)) (point .square (second p (x,i))) := by
  rw [pairing,← (circuit_pair _ _).1]
  simp [Test.tri,Test.other,first,second,circuit_raw,dot]
  ring

lemma phase_eq_pairing (s : Bond → ℝ) (h : Test) (p : FixedDraw Λ) :
    phase s h.tri h.other p =
      (∑ᶠ e, s e * P (raw .square (state p)) e) +
        ∑ᶠ x, pairing h (raw .square (state p)) x := by
  rw [finsum_eq_sum_of_support_subset _ (s := active Λ),
    finsum_eq_sum_of_support_subset _ (s := cells (.fixed Λ))]
  · rw [phase,panel_first]
    unfold panel extn
    rw [sum_product,sum_product]
    simp_rw [pairing_local,sum_sub_distrib,sum_neg_distrib]
    ring
  · exact fun x hx => by_contra fun hn => hx (pairing_outside p h x hn)
  · exact fun e he => by_contra fun hn => he (by simp [raw_outside p e hn,P,dot])

lemma phase_eq_dual (h : Test) (p : FixedDraw Λ) :
    phase 0 h.tri h.other p =
      ∑ e ∈ active Λ, dot (dual h e) (raw .square (state p) e) := by
  rw [phase_eq_pairing,adjoint _ (raw_finite p)]
  simp only [Pi.zero_apply,zero_mul,finsum_zero,zero_add]
  apply finsum_eq_sum_of_support_subset
  exact fun e he => by_contra fun hn => he (by simp [raw_outside p e hn,dot])

lemma sq_scale (t : ℝ) (v : V) : sq (t • v) = t^2 * sq v := by
  simp [sq,dot]
  ring

lemma scaled_ordinary {h : Face → V} {H : ℝ}
    (hh : ∀ S : Finset Edge, ∑ e ∈ S, sq (Orientation.dual h e) ≤ H) (t : ℝ) :
    phaseBudget Λ (faceMap ∘ (t • h)) (t^2*H) := by
  apply budget_of_ordinary
  intro S
  have hd (e : Edge) : Orientation.dual (t • h) e = t • Orientation.dual h e := by
    unfold Orientation.dual
    split_ifs <;> simp [smul_sub]
  simp_rw [hd,sq_scale,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hh S) (sq_nonneg _)

lemma scaled_lip {h : Face → V} {H L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ f ∈ faces Λ, ∀ g ∈ faces Λ, sq (h f - h g) ≤ L * sq (center f - center g))
    (hc : (faces Λ).card * L ≤ H) (t : ℝ) :
    phaseBudget Λ (faceMap ∘ (t • h)) (t^2*H) := by
  apply budget_of_lip (show 0 ≤ t^2 * L by positivity)
  · intro f hf g hg
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,sq_scale,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh f hf g hg) (sq_nonneg _)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

lemma sq_minus (v : V) : sq (-v) = sq v := by simp [sq,dot]

private lemma up_bound {h : Test} {K : ℝ}
    (hb : ∀ D : Finset Bond, ∑ e ∈ D, sq (dual h e) ≤ K) (L : Region) :
    ∑ x ∈ L, sq (h.up x) ≤ K := by
  have hi : Injective (fun x : T => (x,(3 : Dir))) := by intro x y he; simpa using he
  have hu := hb (L.image (fun x => (x,3)))
  rw [sum_image hi.injOn] at hu
  simpa only [dual₃,sq_minus] using hu

private lemma route_bound {h : Test} {K : ℝ}
    (hb : ∀ D : Finset Bond, ∑ e ∈ D, sq (dual h e) ≤ K) (S : Finset Edge) :
    ∑ e ∈ S, sq (route h.up e) ≤ 2 * K := by
  let L := S.image Prod.fst
  have hsub : S ⊆ L ×ˢ (univ : Finset (Fin 3)) :=
    fun e he => mem_product.mpr ⟨mem_image_of_mem _ he,mem_univ _⟩
  have hi : Injective (fun x : T => x-a) := by intro x y he; simpa using he
  have hs := up_bound hb (L.image (fun x => x-a))
  rw [sum_image hi.injOn] at hs
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg' _)).trans
  rw [sum_product]
  simp [Fin.sum_univ_three,route,sum_add_distrib]
  linarith [up_bound hb L]

lemma tri_bound {h : Test} {K : ℝ}
    (hb : ∀ D : Finset Bond, ∑ e ∈ D, sq (dual h e) ≤ K) (S : Finset Edge) :
    ∑ e ∈ S, sq (Orientation.dual h.tri e) ≤ 6 * K := by
  have hu := hb (S.image bond)
  rw [sum_image bond_injective.injOn] at hu
  have he (e : Edge) : sq (Orientation.dual h.tri e) ≤
      2 * sq (dual h (bond e)) + 2 * sq (route h.up e) := by
    have hh := sq_add_le (dual h (bond e)) (-route h.up e)
    rw [sq_minus,dual_bond,add_neg_cancel_right] at hh
    rw [dual_bond]
    exact hh
  have hs := sum_le_sum (s := S) fun e _ => he e
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  linarith [route_bound hb S]

/-- Arbitrary vector tests, including edges entirely in the fixed exterior. -/
theorem edge_phase (Λ : Region) (A : Finset Bond) (G : Field) :
    ∃ (s : Bond → ℝ) (h g : Face → V) (H : ℝ), 0 ≤ H ∧
      (∀ p : FixedDraw Λ, ∑ e ∈ A, dot (G e) (distortion .square (.fixed Λ) (state p) e) =
        phase s h g p) ∧
      (∀ t : ℝ, phaseBudget Λ (faceMap ∘ (t • h)) (t^2*H)) ∧
      stressCost Λ s + H + siteCost Λ g ≤ 3376 * ∑ e ∈ A, sq (G e) := by
  obtain ⟨s,h,he,hb⟩ := split_test A G
  let K := 422 * ∑ e ∈ A, sq (G e)
  have hk : 0 ≤ K := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg' _)
  have hd (S : Finset Bond) : ∑ e ∈ S, sq (dual h e) ≤ K :=
    (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans (hb S)
  refine ⟨s,h.tri,h.other,6*K,by positivity,?_,scaled_ordinary (tri_bound hd),?_⟩
  · intro p
    rw [fixed_distortion,phase_eq_pairing]
    exact split_pairing he (raw_finite p)
  · have hs : stressCost Λ s ≤ K :=
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg' _)).trans (hb (active Λ))
    rw [siteCost_other]
    have hu := up_bound hd (cells (.fixed Λ))
    unfold K at *
    linarith only [hs,hu]

end Orientation.Ext.Square

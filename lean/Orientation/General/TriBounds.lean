import Orientation.General.TriCharges

/-! The physical face test, center phases, and constant directional loads. -/
noncomputable section
open Finset Real MeasureTheory
namespace Orientation.Ext.Range

variable {Λ : Region} {K : Kernel} {w : Core} {β ε : ℝ}

lemma dual_bound (Λ A : Region) (h : Face → V) (S : Finset Edge) :
    ∑ e ∈ S, sq (dual (Ext.extend (.fixed Λ) A h) e) ≤ Ext.cost .tri (.fixed Λ) A h := by
  let L := S.image Prod.fst ∪ A ∪ A.image (fun x => x+a) ∪ A.image (fun x => x+b)
  let U := Ext.extend (.fixed Λ) A h
  have hs : S ⊆ L ×ˢ (univ : Finset (Fin 3)) :=
    fun e he => mem_product.mpr ⟨mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_image_of_mem _ he))),mem_univ _⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg' _)).trans_eq
  rw [sum_product]
  change (∑ x ∈ L, dualCost .tri U x) = ∑ᶠ x, dualCost .tri U x
  symm
  refine finsum_eq_sum_of_support_subset _ ?_
  intro x hx
  by_contra hn
  have h₀ : x ∉ A := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
  have h₁ : x-a ∉ A := fun h => hn (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨x-a,h,sub_add_cancel _ _⟩)))
  have h₂ : x-b ∉ A := fun h => hn (mem_union_right _ (mem_image.mpr ⟨x-b,h,sub_add_cancel _ _⟩))
  exact hx (by norm_num [dualCost,U,dual,Ext.extend,reduce,faceSites,Fin.sum_univ_three,h₀,h₁,h₂])

lemma ordinary {h : Face → V} {H : ℝ} (hh : ∀ S : Finset Edge, ∑ e ∈ S, sq (dual h e) ≤ H)
    (t : ℝ) : phaseBudget Λ (t • h) (t^2*H) := by
  refine Or.inl ⟨0,fun _ => Joint.reciprocal_zero,fun S => ?_⟩
  have he (e : Edge) : dual (t • h) e = t • dual h e := by
    simp only [dual,Pi.smul_apply]
    split_ifs <;> simp [smul_sub]
  simp only [Pi.zero_apply,sub_zero,he,Square.sq_scale,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hh S) (sq_nonneg _)

theorem TriMoment.boundary (h : TriMoment Λ K w β ε) :
    ChargeBound .tri (.fixed Λ) (law .tri Λ K w β) ε := by
  intro A u
  have hm := (h _ _ (ordinary (dual_bound Λ A u))).2
  simp_rw [probe_fin,neg_sq] at hm
  exact hm

lemma lip_budget {h : Face → V} {L : ℝ} (hl : 0 ≤ L)
    (hh : ∀ f g, sq (h f-h g) ≤ L * sq (center f-center g)) (t : ℝ) :
    phaseBudget Λ (t • h) (t^2*((faces Λ).card * L)) := by
  refine Or.inr ⟨t^2*L,by positivity,fun f _ g _ => ?_,le_of_eq (by ring)⟩
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,Square.sq_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh f g) (sq_nonneg _)

lemma amplitude_eq (p : TriDraw Λ) (k : V) (ξ : Pol) :
    amplitude .tri (.fixed Λ) {0,1} k ξ (installed .tri Λ p) =
    Orientation.amplitude k ξ Λ (fill Λ 0 (toTri p)) := by
  refine sum_congr rfl fun i _ => congrArg (star (ξ i) * ·) ?_
  unfold Orientation.qHat
  have ho (f : Face) (_ : f ∈ Square.panel Λ) (hf : f ∉ faces Λ) :
      Orientation.phase (dot k (center f)) *
        (coord (lat (q (fill Λ 0 (toTri p)) f)) i : ℂ) = 0 := by
    change Orientation.phase _ * (coord (lat (Joint.charge (toTri p) f)) i : ℂ) = 0
    simp [Joint.charge_outside _ _ hf,coord]
  rw [sum_subset (Square.faces_subset_panel Λ) ho,Square.panel,sum_product]
  refine sum_congr rfl fun x _ => ?_
  have ht : center (x,true) = point .tri x + offset .tri 0 := by
    ext <;> norm_num [point,offset,center,phys,lat,cart,a,b]
    ring
  have hf : center (x,false) = point .tri x + offset .tri 1 := by
    ext <;> norm_num [point,offset,center,phys,lat,cart,a,b]
    ring
  have hq (f : Face) : q (fill Λ 0 (toTri p)) f = Joint.charge (toTri p) f := rfl
  rw [Fintype.sum_bool,ht,hf,hq,hq,tri_charge,tri_charge]
  norm_num [charge,sum_insert]
  rfl

lemma TriMoment.wave_part (h : TriMoment Λ K w β ε) (he : 0 ≤ ε)
    (k : V) (ξ : Pol) (p : ℂ → ℝ) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖)
    (ha : ∀ s, p (Orientation.amplitude k ξ Λ s) =
      faceTest (faces Λ) (polField k ξ p) s) :
    WavePart .tri (.fixed Λ) (.quadratic K) w β {0,1} k (6*ε*Λ.card*sq k) ξ p := by
  let L := sq k * ∑ i, ‖ξ i‖^2
  have hl : 0 ≤ L := mul_nonneg (sq_nonneg' _) (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨hi,hm⟩ := h _ _ (lip_budget hl (pol_lipschitz k ξ p hp))
  have hh (z : TriDraw Λ) : p (amplitude .tri (.fixed Λ) {0,1} k ξ (installed .tri Λ z))^2 =
      probe (polField k ξ p) z ^ 2 := by
    rw [amplitude_eq,ha,probe,neg_sq]
    rfl
  change (Integrable (fun z => source .tri (.fixed Λ) (.quadratic K) w β z *
    p (amplitude .tri (.fixed Λ) {0,1} k ξ (installed .tri Λ z)) ^ 2)
      (measure .tri (.fixed Λ))) ∧
    mean K w β (fun z : TriDraw Λ =>
      p (amplitude .tri (.fixed Λ) {0,1} k ξ (installed .tri Λ z)) ^ 2) ≤ _
  simp_rw [hh]
  refine ⟨hi,hm.trans ?_⟩
  have hf : ((faces Λ).card:ℝ) ≤ 6 * Λ.card := by exact_mod_cast card_faces_le Λ
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hl) he).trans_eq
    (by unfold L; ring)

theorem TriMoment.spectrum (h : TriMoment Λ K w β ε) (he : 0 ≤ ε) (hΛ : Λ.Nonempty) :
    SpectrumBound .tri (.fixed Λ) (law .tri Λ K w β) 12 ε := by
  intro I hI k _
  have hi : I = {0,1} := mem_singleton.mp hI
  subst I
  refine spectrum_of_parts (D := .fixed Λ) (M := 6*ε*Λ.card*sq k) (card_pos.mpr hΛ) ?_
    (fun ξ => h.wave_part he k ξ Complex.re (fun z u => Complex.abs_re_le_norm (z-u))
      (Orientation.amplitude_re _ _ ξ))
    (fun ξ => h.wave_part he k ξ Complex.im (fun z u => Complex.abs_im_le_norm (z-u))
      (Orientation.amplitude_im _ _ ξ))
  simp only [correction,size]
  exact le_of_eq (by ring)

theorem TriMoment.direction (h : TriMoment Λ K w β ε) (he : 0 ≤ ε)
    (G : Dir → V) {M : ℝ} (hG : ∀ i ∈ dirs .tri, sq (G i) ≤ M) :
    law .tri Λ K w β (fun s =>
      (∑ e ∈ bonds .tri (.fixed Λ), dot (G e.2) (raw .tri s e))^2) ≤
      324 * ε * Λ.card * M := by
  let H := plane (G 0) (G 1) (G 2)
  have hd (e : Edge) : dual H e = G (Square.bond e).2 := by
    obtain ⟨x,j⟩ := e
    obtain ⟨h₀,h₁,h₂⟩ := Square.plane_dual (G 0) (G 1) (G 2) x
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  have hz (p : TriDraw Λ) :
      ∑ e ∈ bonds .tri (.fixed Λ), dot (G e.2) (raw .tri (installed .tri Λ p) e) = probe H p := by
    change _ = -faceTest (faces Λ) H (fill Λ 0 (toTri p))
    rw [charge_adjoint,neg_neg,← tri_image,sum_image Square.bond_injective.injOn]
    simp only [hd,tri_B,field]
  have hM := (sq_nonneg' _).trans (hG 0 (Periodic.dir0 _))
  have hh := Square.plane_lipschitz (hG 0 (Periodic.dir0 _)) (hG 1 (Periodic.dir1 _))
    (hG 2 (Periodic.dir2 _))
  change mean K w β (fun z : TriDraw Λ => (∑ e ∈ bonds .tri (.fixed Λ),
    dot (G e.2) (raw .tri (installed .tri Λ z) e))^2) ≤ _
  simp_rw [hz]
  apply (h H _ (lip_budget (by positivity) hh)).2.trans
  have hf : ((faces Λ).card:ℝ) ≤ 6 * Λ.card := by exact_mod_cast card_faces_le Λ
  linarith only [mul_le_mul_of_nonneg_left hf (mul_nonneg he hM)]

end Orientation.Ext.Range

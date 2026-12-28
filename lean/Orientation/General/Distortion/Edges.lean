import Orientation.General.Distortion.Reference

/-! Uniform distortion bounds. A test is first decomposed into a scalar
spring functional and a face observable, then transferred to the elastic
form. All constants are independent of the core lower bound. -/
noncomputable section
open Finset Real MeasureTheory
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region} {K : Kernel} {C α D T β : ℝ} {w : Core}

def edgeValue (A : Finset Bond) (G : Field) (p : FixedDraw g Λ) :=
  ∑ e ∈ A, dot (G e) (distortion g (.fixed Λ) (installed g Λ p) e)

lemma edge_observable (A : Finset Bond) (ha : ∀ e ∈ A, observes g (.fixed Λ) e) (G : Field) :
    Observable (edgeValue (g := g) (Λ := Λ) A G) := by
  have he : edgeValue (g := g) (Λ := Λ) A G = fieldObs A id G := by
    funext p
    rw [edgeValue,fixed_distortion]
    rfl
  rw [he]
  exact observable_field _ _ _ ha

def triTest (A : Finset Bond) (G : Field) (e : Edge) := cut A G (Square.bond e)

lemma triTest_sq (Λ : Region) (A : Finset Bond) (G : Field) :
    ∑ e ∈ edges Λ, sq (triTest A G e) ≤ ∑ e ∈ A, sq (G e) := by
  have hh := cut_sq A ((edges Λ).image Square.bond) G
  rw [sum_image Square.bond_injective.injOn] at hh
  exact hh

lemma tri_edgeValue (A : Finset Bond) (ha : ∀ e ∈ A, observes .tri (.fixed Λ) e)
    (G : Field) (p : TriDraw Λ) :
    edgeValue A G p = edgeTest (edges Λ) (triTest A G) (fill Λ 0 (toTri p)) := by
  let X := arrayField (array p)
  have hx (e : Bond) (he : e ∈ A) : field .tri Λ p e = X e :=
    (array_on p e.1 e.2 (ha e he)).symm
  have hh : edgeValue A G p = ∑ e ∈ A, dot (G e) (X e) := by
    rw [edgeValue,fixed_distortion]
    exact sum_congr rfl fun e he => congrArg (dot (G e)) (hx e he)
  rw [hh,test_restrict A (bonds .tri (.fixed Λ)) G X (outside (array p)),
    ← tri_image,sum_image Square.bond_injective.injOn,edgeTest]
  apply sum_congr rfl
  intro e _
  have h : X (Square.bond e) = field .tri Λ p (Square.bond e) :=
    array_on p _ _ (bond_dir_mem .tri e)
  rw [tri_B,h]
  rfl

lemma ordinary_scaled {h : Face → V} {H : ℝ}
    (hh : ∀ S : Finset Edge, ∑ e ∈ S, sq (dual h e) ≤ H) (r : ℝ) :
    phaseBudget Λ (r • h) (r^2 * H) := by
  refine Or.inl ⟨0,fun e => ⟨⟨0,by simp [dot]⟩,⟨0,by simp [dot]⟩⟩,fun S => ?_⟩
  have hd (e : Edge) : dual (r • h) e = r • dual h e := by
    unfold dual
    split_ifs <;> simp [smul_sub]
  simp only [Pi.zero_apply,sub_zero,hd,Square.sq_scale,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hh S) (sq_nonneg _)

def EdgeReference (g : Geometry) (α D T B : ℝ) : Prop :=
  ∀ (Λ : Region) (A : Finset Bond), (∀ e ∈ A, observes g (.fixed Λ) e) →
    ∀ (G : Field) (r : ℝ), Resolved α D T (fun p : FixedDraw g Λ => r * edgeValue A G p)
      (r^2 * (B * ∑ e ∈ A, sq (G e)))

lemma tri_edge_reference (hr : FaceReference .tri α D T) (hd : 0 < D) :
    EdgeReference .tri α D T 14 := by
  intro Λ A ha G r
  obtain ⟨s,h,he,hb⟩ := split_test (edges Λ) (triTest A G)
  let H := 14 * ∑ e ∈ A, sq (G e)
  have hsum (S : Finset Edge) : (∑ e ∈ S, s e ^ 2) + ∑ e ∈ S, sq (dual h e) ≤ H :=
    (hb S).trans (mul_le_mul_of_nonneg_left (triTest_sq Λ A G) (by norm_num))
  have hs : extensionCost Λ s ≤ H :=
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg' _)).trans (hsum (edges Λ))
  have hh (S : Finset Edge) : ∑ e ∈ S, sq (dual h e) ≤ H :=
    (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans (hsum S)
  apply hr.resolve hd (s := r • s) (h := r • h) (H := r^2 * H) _
    (ordinary_scaled hh r) le_rfl
  · rw [stretchFactor,one_pow,one_mul,extensionCost_scale]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  · intro p
    rw [tri_edgeValue A ha,split_observable _ _ _ _ _ he]
    exact (jointObs_scale Λ s h r _).symm

lemma square_edge_reference (hr : BothReference α D T) (hd : 0 < D) :
    EdgeReference .square α D T 3376 := by
  intro Λ A _ G r
  obtain ⟨s,h,j,H,_,he,hh,hcost⟩ := Square.edge_phase Λ A G
  refine hr.resolve hd (s := r • s) (h := r • h) (j := r • j) ?_ (hh r) ?_
  · intro p
    rw [Square.phase_scale]
    exact congrArg (r * ·) (he p)
  · rw [Square.stressCost_scale,Square.siteCost_scale,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left hcost (sq_nonneg _)

theorem edge_reference (g : Geometry) :
    ∃ α D T B : ℝ, 0 < α ∧ 0 < D ∧ 0 < B ∧ EdgeReference g α D T B := by
  cases g
  · obtain ⟨a,t,ha,_,h⟩ := tri_reference
    exact ⟨a,5400,t,14,ha,by norm_num,by norm_num,tri_edge_reference h (by norm_num)⟩
  · obtain ⟨a,d,t,ha,hd,_,h⟩ := both_reference
    exact ⟨a,d,t,3376,ha,hd,by norm_num,square_edge_reference h hd⟩

def EdgeMoment (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β D : ℝ) : Prop :=
  ∀ A : Finset Bond, (∀ e ∈ A, observes g (.fixed Λ) e) → ∀ G : Field,
    Integrable (fun p => rangeSource g Λ K w β p * edgeValue A G p ^ 2)
      (measure g (.fixed Λ)) ∧
    rangeAvg K w β (fun p : FixedDraw g Λ => edgeValue A G p ^ 2) ≤
      D / β * ∑ e ∈ A, sq (G e)

lemma EdgeMoment.bound (h : EdgeMoment g Λ K w β D) :
    EdgeBound g (.fixed Λ) (sample g (.fixed Λ) (.quadratic K) w β 0) D β :=
  fun A ha G => (h A ha G).2

theorem edge_moments (hk : stable g K) (hs : SymbolBound g K C) (hc : 0 < C) :
    ∃ C₀ D : ℝ, 0 < C₀ ∧ 0 < D ∧
    ∀ w₀ w, coreOK g w₀ w → let l := min 1 w₀
    ∀ β : ℝ, C₀*l⁻¹*log (2/l) ≤ β → ∀ Λ : Region, EdgeMoment g Λ K w β D := by
  obtain ⟨a,d,t,B,ha,hd,hB,href⟩ := edge_reference g
  obtain ⟨C₀,h₀,ht⟩ := cold_threshold hc ha hd t
  refine ⟨C₀,2 * (1+2*C) * B,h₀,by positivity,?_⟩
  intro w₀ w hw l β hb Λ A hA G
  have h := ht w₀ β hw.1 hb
  have hm : 0 ≤ B * ∑ e ∈ A, sq (G e) :=
    mul_nonneg hB.le (sum_nonneg fun _ _ => sq_nonneg' _)
  obtain ⟨hi,hu⟩ := resolved_moment hk hs hc hw h (edge_observable A hA G) hm (href Λ A hA G)
  exact ⟨hi,hu.trans_eq (by ring)⟩

theorem edge_bound (hk : stable g K) (hs : SymbolBound g K C) (hc : 0 < C) :
    ∃ C₀ D : ℝ, 0 < C₀ ∧ 0 < D ∧
    ∀ w₀ w, coreOK g w₀ w → let l := min 1 w₀
    ∀ β : ℝ, C₀*l⁻¹*log (2/l) ≤ β → ∀ Λ : Region,
      EdgeBound g (.fixed Λ) (sample g (.fixed Λ) (.quadratic K) w β 0) D β := by
  obtain ⟨C₀,d,h₀,hd,H⟩ := edge_moments hk hs hc
  exact ⟨C₀,d,h₀,hd,fun w₀ w hw β hb Λ => (H w₀ w hw β hb Λ).bound⟩

end Orientation.Ext.Range

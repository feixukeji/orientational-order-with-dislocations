import Orientation.General.Box.Dual.Adjoint
import Orientation.General.Box.Budget

/-! Uniform control of the first-subdivision dual differences and of
the auxiliary diagonal test. In each of the three contributions to an
edge coefficient the tail map is injective on its own source set. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Grid

lemma collect_bound {D : Finset Bond} {tag : Bond → Edge} (hi : Set.InjOn tag ↑D)
    (W : Field) (S : Finset Edge) :
    (∑ e ∈ S, sq (collect D tag W e)) ≤ ∑ f ∈ D, sq (W f) := by
  have he (e : Edge) : sq (collect D tag W e) =
      ∑ f ∈ D, if tag f = e then sq (W f) else 0 := by
    by_cases h : e ∈ D.image tag
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      have hh (k) (hk : k ∈ D) (hne : k ≠ f) : tag k ≠ tag f :=
        fun ht => hne (hi hk hf ht)
      rw [collect,sum_eq_single_of_mem f hf (fun k hk hn => by simp [hh k hk hn]),
        sum_eq_single_of_mem f hf (fun k hk hn => by simp [hh k hk hn])]
      simp
    · have hh (f) (hf : f ∈ D) : tag f ≠ e := fun ht => h (mem_image.mpr ⟨f,hf,ht⟩)
      rw [collect,sum_eq_zero (fun f hf => by simp [hh f hf]),
        sum_eq_zero (fun f hf => by simp [hh f hf]),sq_zero]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun f _ => ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact sq_nonneg' _

lemma edgeLoad_cost (G : Grid) (g : Geometry) (U : Field) (S : Finset Edge) :
    (∑ e ∈ S, sq (G.edgeLoad g U e)) ≤ 16 * ∑ e ∈ bonds g G.dom, sq (U e) := by
  let W := covector g ∘ U
  let A := collect (G.low g) G.lowTag W
  let B := collect (G.high g) G.firstTag W
  let C := collect (G.high g) G.secondTag W
  have he (e) : sq (G.edgeLoad g U e) ≤
      2*sq (A e) + (4*sq (B e) + 4*sq (C e)) := by
    change sq (A e + (B e+C e)) ≤ _
    linarith only [Square.sq_add_le (A e) (B e+C e),Square.sq_add_le (B e) (C e)]
  have ha : (∑ e ∈ S, sq (A e)) ≤ ∑ f ∈ G.low g, sq (W f) :=
    collect_bound (G.lowTag_inj g) W S
  have hb : (∑ e ∈ S, sq (B e)) ≤ ∑ f ∈ G.high g, sq (W f) :=
    collect_bound (G.firstTag_inj g) W S
  have hc : (∑ e ∈ S, sq (C e)) ≤ ∑ f ∈ G.high g, sq (W f) :=
    collect_bound (G.secondTag_inj g) W S
  have ht : (∑ f ∈ bonds g G.dom, sq (W f)) ≤ 2 * ∑ f ∈ bonds g G.dom, sq (U f) := by
    rw [mul_sum]
    exact sum_le_sum fun f _ => covector_bound g (U f)
  rw [G.partition] at ht
  have hn : 0 ≤ ∑ f ∈ G.low g, sq (W f) := sum_nonneg fun _ _ => sq_nonneg' _
  apply (sum_le_sum (s := S) fun e _ => he e).trans
  simp only [sum_add_distrib,← mul_sum]
  linarith only [ha,hb,hc,ht,hn]

lemma Represents.budget {G : Grid} {g : Geometry} {U : Field} {v : Face → V}
    (h : G.Represents g U (G.onFaces v)) :
    G.Budget (G.onFaces v) (16 * ∑ e ∈ bonds g G.dom, sq (U e)) where
  repeats := G.onFaces_down v
  exterior := G.onFaces_out v
  cost := ⟨G.reciprocalPart g U (G.onFaces v),h.reciprocal,
    fun e => sq (G.edgeLoad g U e),fun _ => sq_nonneg' _,G.edgeLoad_cost g U,
    fun e => (G.reciprocal_part_sq g U _ e).le⟩

/-- Modular decomposition, with the constant specified. Only positivity
of the box side, already part of `Grid`, is used. -/
theorem split_closed_test (G : Grid) (g : Geometry) (U : Field) (hu : ClosedTest g G.dom U) :
    ∃ (h u : Face → V) (H : ℝ), G.Budget h H ∧ 0 ≤ H ∧ (g = .tri → u = 0) ∧
      H + (∑ f ∈ G.F, sq (u f)) ≤ 18 * ∑ e ∈ bonds g G.dom, sq (U e) ∧
      ∀ m : Bond → T, ∃ j : ℤ, (∑ e ∈ bonds g G.dom, dot (U e) (point g (m e))) =
        Joint.probe G.F h (fun f => circuit (m ∘ rep G.dom) f.1 (if f.2 then 0 else 1)) +
        (∑ f ∈ G.F, -dot (u f) (lat (circuit (m ∘ rep G.dom) f.1 (if f.2 then 2 else 3)))) +
        j*(2*π) := by
  obtain ⟨v,hv⟩ := G.face_representation hu
  refine ⟨G.onFaces v,G.auxiliary g U,_,hv.budget,
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg' _),?_,?_,hv.formula⟩
  · rintro rfl; exact G.auxiliary_tri U
  · linarith only [G.auxiliary_cost g U]

theorem dual_decomposition :
    ∃ D : ℝ, 0 < D ∧ ∀ G : Grid, 2 ≤ G.n → ∀ (g : Geometry) (U : Field),
      ClosedTest g G.dom U →
      ∃ (h u : Face → V) (H : ℝ), G.Budget h H ∧ 0 ≤ H ∧ (g = .tri → u = 0) ∧
        H + (∑ f ∈ G.F, sq (u f)) ≤ D * ∑ e ∈ bonds g G.dom, sq (U e) ∧
        ∀ m : Bond → T, ∃ j : ℤ, (∑ e ∈ bonds g G.dom, dot (U e) (point g (m e))) =
          Joint.probe G.F h (fun f => circuit (m ∘ rep G.dom) f.1 (if f.2 then 0 else 1)) +
          (∑ f ∈ G.F, -dot (u f) (lat (circuit (m ∘ rep G.dom) f.1 (if f.2 then 2 else 3)))) +
          j*(2*π) :=
  ⟨18,by norm_num,fun G _ => G.split_closed_test⟩

end Orientation.Ext.Grid

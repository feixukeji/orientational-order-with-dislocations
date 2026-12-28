import Orientation.Square.Gibbs.Kernel
import Orientation.Infinite.Translate

/-! Translation covariance on the cover. The site reindexing is the same
as for the triangular model; both independent diagonal slips move by tail. -/
noncomputable section
open MeasureTheory
open Orientation.Infinite (siteEquiv indexEquiv count_equiv)
namespace Orientation.Ext.Square.Gibbs

abbrev Translates := Orientation.Infinite.Translates

lemma trans_box (z r : T) (n : ℕ) :
    Translates (Orientation.box z n) (Orientation.box (z+r) n) r :=
  Orientation.Infinite.trans_box z r n

lemma cont_shift (r : T) : Continuous (Ext.shift r) := by unfold Ext.shift; fun_prop

lemma shift_raw (r : T) (s : Config) (e : Bond) :
    raw .square (Ext.shift r s) e = raw .square s (Orientation.Infinite.move r e) := by
  simp [raw,inc,Ext.shift,Orientation.Infinite.move,add_right_comm e.1 r]

lemma shift_circuit (r : T) (s : Config) (x : T) (i : Dir) :
    circuit (Ext.shift r s).2 x i = circuit s.2 (x+r) i := by
  simp [circuit,Ext.shift,add_right_comm x r]

variable {Λ Δ : Region} {r : T}

lemma trans_active (h : Translates Λ Δ r) (e : Bond) :
    Orientation.Infinite.move r e ∈ active Δ ↔ e ∈ active Λ := by
  rw [bond_mem_iff,bond_mem_iff]
  simp only [Orientation.Infinite.move,add_right_comm e.1 r,h _]

lemma trans_cells (h : Translates Λ Δ r) :
    Translates (cells (.fixed Λ)) (cells (.fixed Δ)) r := by
  intro x
  simp only [cell_mem,add_right_comm _ r,h _]

def copySample (h : Translates Λ Δ r) : FixedDraw Λ ≃ᵐ FixedDraw Δ :=
  (MeasurableEquiv.arrowCongr' (indexEquiv (trans_active h)) (MeasurableEquiv.refl T)).prodCongr
    (MeasurableEquiv.arrowCongr' (siteEquiv h) (MeasurableEquiv.refl V))

lemma copy_fill (h : Translates Λ Δ r) (p : FixedDraw Λ) :
    Ext.shift r (fill Δ 0 (copySample h p)) = fill Λ 0 p := by
  have hs (i : ↥Λ) : (copySample h p).2 (siteEquiv h i) = p.2 i := by
    change p.2 ((siteEquiv h).symm (siteEquiv h i)) = _
    rw [Equiv.symm_apply_apply]
  have he (e : ↥(active Λ)) :
      (copySample h p).1 (indexEquiv (trans_active h) e) = p.1 e := by
    change p.1 ((indexEquiv (trans_active h)).symm _) = _
    rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · funext x
    by_cases hx : x ∈ Λ
    · simp only [Ext.shift,fill,hx,(h x).mpr hx,↓reduceDIte]
      exact hs ⟨x,hx⟩
    · simp [Ext.shift,fill,hx,h x]
  · funext e
    change (fill Δ 0 (copySample h p)).2 (Orientation.Infinite.move r e) = _
    by_cases hx : e ∈ active Λ
    · simp only [fill,hx,(trans_active h e).mpr hx,↓reduceDIte]
      exact he ⟨e,hx⟩
    · simp [fill,trans_active h,hx]

lemma copy_ref (h : Translates Λ Δ r) :
    MeasurePreserving (copySample h) (ref Λ) (ref Δ) := by
  let e := MeasurableEquiv.arrowCongr' (siteEquiv h) (MeasurableEquiv.refl V)
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_arrowCongr' (siteEquiv h) (MeasurableEquiv.refl V) (MeasurePreserving.id _)
  have he : e ⁻¹' cell Δ = cell Λ := by
    ext z
    change (∀ i, z ((siteEquiv h).symm i) ∈ unitCell) ↔ _
    exact ((siteEquiv h).symm.surjective.forall (p := fun i => z i ∈ unitCell)).symm
  have ht : MeasurePreserving e (volume.restrict (cell Λ)) (volume.restrict (cell Δ)) := by
    refine ⟨e.measurable,?_⟩
    rw [← he,← Measure.restrict_map hm.measurable (cell_measurable Δ),hm.map_eq]
  rw [ref,ref,fixed_measure,fixed_measure]
  exact (count_equiv (MeasurableEquiv.arrowCongr' (indexEquiv (trans_active h))
    (MeasurableEquiv.refl T))).prod ht

lemma weight_move (h : Translates Λ Δ r) (ν : Dir → ℝ) (w : Core) (β : ℝ) (s : Config) :
    weightAt Λ ν w β (Ext.shift r s) = weightAt Δ ν w β s := by
  have hc : coreCost .square (.fixed Λ) w (Ext.shift r s) =
      coreCost .square (.fixed Δ) w s := by
    simp only [coreCost,shift_circuit]
    rw [← Finset.sum_attach,← Finset.sum_attach (cells (.fixed Δ))]
    exact (siteEquiv (trans_cells h)).sum_comp
      (fun x => ∑ i ∈ triangles .square, w (circuit s.2 x i))
  have he : localElastic .square (.fixed Λ) (.springs ν) (raw .square (Ext.shift r s)) =
      localElastic .square (.fixed Δ) (.springs ν) (raw .square s) := by
    simp only [localElastic,shift_raw]
    congr 1
    rw [← Finset.sum_attach,← Finset.sum_attach (bonds .square (.fixed Δ))]
    exact (indexEquiv (trans_active h)).sum_comp
      (fun e => projection .square ν e.val.2 (raw .square s e.val)^2)
  simp [weightAt,boltzmann,fixed_distortion,hc,he]

theorem gibbs_move (h : Translates Λ Δ r) (ν : Dir → ℝ) (w : Core) (β : ℝ) (g : Config → ℝ) :
    law Δ ν w β (g ∘ Ext.shift r) = law Λ ν w β g := by
  have hw (p : FixedDraw Λ) : dens Δ ν w β 0 (copySample h p) = dens Λ ν w β 0 p := by
    rw [dens_eq,dens_eq,← weight_move h,copy_fill]
  change kernel Δ ν w β 0 (g ∘ Ext.shift r) = kernel Λ ν w β 0 g
  have hm (D : Region) : massAt D ν w β 0 = ∫ p, dens D ν w β 0 p ∂ref D := rfl
  rw [kernel_eq,kernel_eq,hm,hm,
    ← (copy_ref h).integral_comp' (fun p => dens Δ ν w β 0 p * (g ∘ Ext.shift r) (fill Δ 0 p)),
    ← (copy_ref h).integral_comp' (dens Δ ν w β 0)]
  simp only [Function.comp_apply,hw,copy_fill]

theorem gibbs_box (z r : T) (n : ℕ) (ν : Dir → ℝ) (w : Core) (β : ℝ) (g : Config → ℝ) :
    law (Orientation.box (z+r) n) ν w β (g ∘ Ext.shift r) =
      law (Orientation.box z n) ν w β g :=
  gibbs_move (trans_box z r n) ν w β g

end Orientation.Ext.Square.Gibbs

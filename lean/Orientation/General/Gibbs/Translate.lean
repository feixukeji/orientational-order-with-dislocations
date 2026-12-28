import Orientation.General.Gibbs.Variation
import Orientation.Infinite.Translate

/-! Translation covariance on both lattices. Reindexing by tails
preserves each displacement in the support of the convolution kernel
and the half weight precisely on pairs internal to the update. -/
noncomputable section
open MeasureTheory
open Orientation.Infinite (siteEquiv indexEquiv count_equiv)
namespace Orientation.Ext.Range.Gibbs

variable {g : Geometry}

abbrev Translates := Orientation.Infinite.Translates

lemma trans_box (z r : T) (n : ℕ) :
    Translates (Orientation.box z n) (Orientation.box (z+r) n) r :=
  Orientation.Infinite.trans_box z r n

lemma cont_shift (r : T) : Continuous (Ext.shift r) := by unfold Ext.shift; fun_prop

lemma shift_raw (g : Geometry) (r : T) (s : Config) (e : Bond) :
    raw g (Ext.shift r s) e = raw g s (Orientation.Infinite.move r e) := by
  simp [raw,inc,Ext.shift,Orientation.Infinite.move,add_right_comm e.1 r]

lemma shift_circuit (r : T) (s : Config) (x : T) (i : Dir) :
    circuit (Ext.shift r s).2 x i = circuit s.2 (x+r) i := by
  simp [circuit,Ext.shift,add_right_comm x r]

variable {Λ Δ : Region} {r : T}

lemma trans_active (g : Geometry) (h : Translates Λ Δ r) (e : Bond) :
    Orientation.Infinite.move r e ∈ active g Δ ↔ e ∈ active g Λ := by
  rw [active,active,bond_mem,bond_mem]
  simp only [Orientation.Infinite.move,add_right_comm e.1 r,h _]

lemma trans_cells (h : Translates Λ Δ r) :
    Translates (cells (.fixed Λ)) (cells (.fixed Δ)) r := by
  intro x
  simp only [cell_mem,add_right_comm _ r,h _]

def copySample (g : Geometry) (h : Translates Λ Δ r) : FixedDraw g Λ ≃ᵐ FixedDraw g Δ :=
  (MeasurableEquiv.arrowCongr' (indexEquiv (trans_active g h)) (MeasurableEquiv.refl T)).prodCongr
    (MeasurableEquiv.arrowCongr' (siteEquiv h) (MeasurableEquiv.refl V))

lemma copy_fill (h : Translates Λ Δ r) (s : Config) (p : FixedDraw g Λ) :
    Ext.shift r (fill g Δ s (copySample g h p)) = fill g Λ (Ext.shift r s) p := by
  have hs (i : ↥Λ) : (copySample g h p).2 (siteEquiv h i) = p.2 i := by
    change p.2 ((siteEquiv h).symm (siteEquiv h i)) = _
    rw [Equiv.symm_apply_apply]
  have he (e : ↥(active g Λ)) :
      (copySample g h p).1 (indexEquiv (trans_active g h) e) = p.1 e := by
    change p.1 ((indexEquiv (trans_active g h)).symm _) = _
    rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · funext x
    by_cases hx : x ∈ Λ
    · simp only [Ext.shift,fill,hx,(h x).mpr hx,↓reduceDIte]
      exact hs ⟨x,hx⟩
    · simp [Ext.shift,fill,hx,h x]
  · funext e
    change (fill g Δ s (copySample g h p)).2 (Orientation.Infinite.move r e) = _
    by_cases hx : e ∈ active g Λ
    · simp only [fill,hx,(trans_active g h e).mpr hx,↓reduceDIte]
      exact he ⟨e,hx⟩
    · simp [fill,trans_active g h,hx]; rfl

lemma copy_ref (g : Geometry) (h : Translates Λ Δ r) :
    MeasurePreserving (copySample g h) (ref g Λ) (ref g Δ) := by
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
  exact (count_equiv (MeasurableEquiv.arrowCongr' (indexEquiv (trans_active g h))
    (MeasurableEquiv.refl T))).prod ht

lemma half_shift (g : Geometry) (h : Translates Λ Δ r) (s : Config) (e : Bond) :
    halfInside g Λ (raw g (Ext.shift r s)) e =
      halfInside g Δ (raw g s) (Orientation.Infinite.move r e) := by
  simp only [halfInside,shift_raw,trans_active g h]

lemma convolve_shift (g : Geometry) (h : Translates Λ Δ r) (K : Kernel) (s : Config)
    (e : Bond) :
    convolve g K (halfInside g Λ (raw g (Ext.shift r s))) e =
      convolve g K (halfInside g Δ (raw g s)) (Orientation.Infinite.move r e) := by
  simp only [convolve,half_shift g h,Orientation.Infinite.move,add_right_comm e.1 r]

lemma weight_move (g : Geometry) (h : Translates Λ Δ r) (K : Kernel) (w : Core) (β : ℝ) (s : Config) :
    weightAt g Λ K w β (Ext.shift r s) = weightAt g Δ K w β s := by
  have hc : coreCost g (.fixed Λ) w (Ext.shift r s) =
      coreCost g (.fixed Δ) w s := by
    simp only [coreCost,shift_circuit]
    rw [← Finset.sum_attach,← Finset.sum_attach (cells (.fixed Δ))]
    exact (siteEquiv (trans_cells h)).sum_comp
      (fun x => ∑ i ∈ triangles g, w (circuit s.2 x i))
  have he : localElastic g (.fixed Λ) (.quadratic K) (raw g (Ext.shift r s)) =
      localElastic g (.fixed Δ) (.quadratic K) (raw g s) := by
    change pairing g K Λ (raw g (Ext.shift r s)) (halfInside g Λ (raw g (Ext.shift r s))) =
      pairing g K Δ (raw g s) (halfInside g Δ (raw g s))
    unfold pairing
    rw [← Finset.sum_attach,← Finset.sum_attach (active g Δ)]
    simp_rw [convolve_shift g h,shift_raw]
    exact (indexEquiv (trans_active g h)).sum_comp (fun e =>
      dot (raw g s e.val) (convolve g K (halfInside g Δ (raw g s)) e.val))
  simp [weightAt,boltzmann,fixed_distortion,hc,he]

theorem kernel_move (g : Geometry) (h : Translates Λ Δ r) (K : Kernel) (w : Core)
    (β : ℝ) (s : Config) (φ : Config → ℝ) :
    kernel g Δ K w β s (φ ∘ Ext.shift r) = kernel g Λ K w β (Ext.shift r s) φ := by
  have hw (p : FixedDraw g Λ) :
      dens g Δ K w β s (copySample g h p) = dens g Λ K w β (Ext.shift r s) p := by
    rw [dens_eq,dens_eq,← weight_move g h,copy_fill]
  have hm (D : Region) (y : Config) :
      massAt g D K w β y = ∫ p, dens g D K w β y p ∂ref g D := rfl
  rw [kernel_eq,kernel_eq,hm,hm,
    ← (copy_ref g h).integral_comp' (fun p => dens g Δ K w β s p * (φ ∘ Ext.shift r) (fill g Δ s p)),
    ← (copy_ref g h).integral_comp' (dens g Δ K w β s)]
  simp only [Function.comp_apply,hw,copy_fill]

theorem gibbs_move (g : Geometry) (h : Translates Λ Δ r) (K : Kernel) (w : Core) (β : ℝ) (φ : Config → ℝ) :
    lawAt g Δ K w β (φ ∘ Ext.shift r) = lawAt g Λ K w β φ :=
  kernel_move g h K w β 0 φ

theorem gibbs_box (g : Geometry) (z r : T) (n : ℕ) (K : Kernel) (w : Core) (β : ℝ) (φ : Config → ℝ) :
    lawAt g (Orientation.box (z+r) n) K w β (φ ∘ Ext.shift r) =
      lawAt g (Orientation.box z n) K w β φ :=
  gibbs_move g (trans_box z r n) K w β φ

end Orientation.Ext.Range.Gibbs

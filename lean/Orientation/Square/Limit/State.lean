import Orientation.Square.Limit.Specification
import Orientation.Square.Fourier.Net

/-! The spectral density and the other bounds concern a single measure. -/
noncomputable section
open MeasureTheory Filter Real
namespace Orientation.Ext.Square.Limit

variable {ν : Dir → ℝ} {w : Core} {β C c ε : ℝ} {K : Prefactor}
  {μ : Measure Config} {l : Filter ℕ}

theorem state [IsProbabilityMeasure μ] [l.NeBot]
    (H : Input ν w β C c ε K) (hC : 432 ≤ C) (hβ : C < β)
    (hl : WeakLimit (average ν w β) μ l) (ht : l ≤ atTop)
    (hd : DLR .square (.springs ν) w β μ)
    (hi : ∀ z, μ.map (Ext.shift z) = μ)
    (hr : ∀ t, DLR .square (.springs ν) w β (μ.map (Ext.rotate .square t)))
    (hbreak : 0 < expect μ (orient .square plane 0) →
      ∃ t, μ.map (Ext.rotate .square t) ≠ μ) :
    InfiniteState .square (.springs ν) w β C c ε K := by
  have ho := orientation H hl
  have hp := (sub_pos.mpr ((div_lt_one H.hb).mpr hβ)).trans_le (ho 0 0 trivial trivial).2.1
  have hq := charge_bound H hl
  have hs := Fourier.spectrum hi (channel_int H hl) hq (slot_bound H hl)
  obtain ⟨_,_,_,he,he',_⟩ := H.aux
  exact ⟨μ,hd,hi,fun e _ => edge_int H hl e,
    ⟨edge H hl,ho,hq,Fourier.spectrum_mono hs (mul_le_mul_of_nonneg_right hC (by linarith)),
      positions H hl ht,hp⟩,hr,hbreak hp⟩

end Orientation.Ext.Square.Limit

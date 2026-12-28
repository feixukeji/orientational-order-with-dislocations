import Orientation.Square.Fourier.Coefficients
import Mathlib.MeasureTheory.Function.L2Space

/-! The hypotheses on the stationary field. Tests use the physical
charge vectors, with a separate estimate for the square boundary. -/
noncomputable section
open MeasureTheory
namespace Orientation.Ext.Square.Fourier

def slotTest (i : Slot) (A : Region) (h : T → V) (s : Config) :=
  ∑ x ∈ A, dot (h x) (charge .square s x i)

def SlotBound (μ : Measure Config) (ε : ℝ) : Prop :=
  ∀ i : Slot, ∀ A : Region, ∀ h : T → V,
    (∫ s, slotTest i A h s ^ 2 ∂μ) ≤ 100 * ε * ∑ x ∈ A, sq (h x)

structure ChargeData (μ : Measure Config) (ε : ℝ) : Prop where
  invariant : ∀ z, μ.map (Ext.shift z) = μ
  moment : ∀ x i, Integrable (fun s => channel .square x i s ^ 2) μ
  boundary : Ext.ChargeBound .square (.fixed ∅) (fun f => ∫ s, f s ∂μ) ε
  slots : SlotBound μ ε

variable {μ : Measure Config} {ε : ℝ}

lemma SlotBound.nonneg (h : SlotBound μ ε) : 0 ≤ ε := by
  have hh := (integral_nonneg fun _ => sq_nonneg _).trans (h 4 {0} (fun _ => (1,0)))
  norm_num [sq,dot] at hh
  linarith

lemma ChargeData.nonneg (H : ChargeData μ ε) : 0 ≤ ε := H.slots.nonneg

lemma cont_shift (r : T) : Continuous (Ext.shift r) := by
  unfold Ext.shift
  fun_prop

lemma channel_cont (x : T) (i : Component) : Continuous (channel .square x i) := by
  apply (continuous_of_discreteTopology
    (f := fun m : T => coord (point .square m) i.2)).comp
    (f := fun s : Config => if h : i.1.val < 4 then circuit s.2 x ⟨_,h⟩ else boundary s.2 x)
  split
  · unfold circuit
    split_ifs <;> fun_prop
  · unfold boundary
    fun_prop

lemma charge_shift (x r : T) (i : Slot) (s : Config) :
    charge .square (Ext.shift r s) x i = charge .square s (x+r) i := by
  simp only [charge,Ext.shift,circuit,boundary,add_right_comm x a r,add_right_comm x b r]

lemma channel_shift (x r : T) (i : Component) (s : Config) :
    channel .square x i (Ext.shift r s) = channel .square (x+r) i s := by
  simp only [channel,charge_shift]

lemma channel_mem (H : ChargeData μ ε) (x : T) (i : Component) :
    MemLp (channel .square x i) 2 μ :=
  (memLp_two_iff_integrable_sq (channel_cont _ _).measurable.aestronglyMeasurable).mpr
    (H.moment _ _)

lemma slotTest_mem (H : ChargeData μ ε) (i : Slot) (A : Region) (h : T → V) :
    MemLp (slotTest i A h) 2 μ := by
  refine memLp_finsetSum A (f := fun x s => dot (h x) (charge .square s x i)) ?_
  intro x _
  exact ((channel_mem H x (i,0)).const_mul (h x).1).add
    ((channel_mem H x (i,1)).const_mul (h x).2)

lemma slotTest_sq (H : ChargeData μ ε) (i : Slot) (A : Region) (h : T → V) :
    Integrable (fun s => slotTest i A h s ^ 2) μ := (slotTest_mem H i A h).integrable_sq

lemma boundary_test (H : ChargeData μ ε) (A : Region) (h : Face → V) :
    (∫ s, slotTest 4 A (fun x => h (x,true)) s ^ 2 ∂μ) ≤
      ε * cost .square (.fixed ∅) A h := H.boundary A h

lemma slot_estimate (H : ChargeData μ ε) (i : Slot) (A : Region) (h : T → V)
    {M : ℝ} (hm : ∀ x, sq (h x) ≤ M) :
    (∫ s, slotTest i A h s ^ 2 ∂μ) ≤ 100 * ε * (A.card * M) := by
  apply (H.slots i A h).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) H.nonneg)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => hm x

end Orientation.Ext.Square.Fourier

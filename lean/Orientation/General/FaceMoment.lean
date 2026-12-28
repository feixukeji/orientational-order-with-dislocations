import Orientation.General.Spectrum
import Orientation.General.Fixed

/-! Integrability of arbitrary real face tests on every integration domain. -/
noncomputable section
open MeasureTheory Real
namespace Orientation.Ext

variable {g : Geometry} {D : Domain} {L : Law} {w : Core} {β : ℝ}

def realWork (g : Geometry) (D : Domain) (A : Region) (h : Face → V) (X : Field) :=
  ∑ x ∈ faceSites D A, if g = .tri then
    dot (h (x,true)) (circuit X x 0) + dot (h (x,false)) (circuit X x 1)
    else dot (h (x,true)) (boundary X x)

def realSlips (g : Geometry) (D : Domain) (X : ↥(bonds g D) → V) (e : Bond) :=
  if h : rep D e ∈ bonds g D then phys g (X ⟨_,h⟩) else 0
def embedInt (g : Geometry) (D : Domain) (m : Slips g D) (e : ↥(bonds g D)) : V :=
  ((m e).1,(m e).2)

lemma realWork_int (A : Region) (h : Face → V) (p : Draw g D) :
    realWork g D A h (realSlips g D (embedInt g D p.1)) = faceWork g D A h (install g D 0 p) := by
  have he (e : Bond) : realSlips g D (embedInt g D p.1) e = point g ((install g D 0 p).2 e) := by
    simp only [realSlips,install]
    split
    · rfl
    · exact (point_zero g).symm
  simp [realWork,faceWork,he,boundary,circuit,point_add,point_sub]

lemma realWork_cont (g : Geometry) (D : Domain) (A : Region) (h : Face → V) :
    Continuous fun X => realWork g D A h (realSlips g D X) := by
  have he (e : Bond) : Continuous fun X => realSlips g D X e := by
    unfold realSlips
    split
    · exact (phys_cont g).comp (continuous_apply _)
    · exact continuous_const
  have hc (x : T) (i : Dir) : Continuous fun X => circuit (realSlips g D X) x i := by
    unfold circuit
    split_ifs <;> fun_prop
  have hb (x : T) : Continuous fun X => boundary (realSlips g D X) x := by
    unfold boundary
    fun_prop
  refine continuous_finsetSum _ fun x _ => ?_
  split <;> unfold dot <;> fun_prop

lemma realWork_scale (g : Geometry) (D : Domain) (A : Region) (h : Face → V)
    (X : ↥(bonds g D) → V) (r : ℝ) :
    realWork g D A h (realSlips g D (r • X)) = r * realWork g D A h (realSlips g D X) := by
  have he : realSlips g D (r • X) = r • realSlips g D X := by
    funext e
    simp only [realSlips,Pi.smul_apply]
    split
    · cases g <;> ext <;> simp [phys,cart] <;> ring
    · simp
  have hb (x : T) : boundary (r • realSlips g D X) x = r • boundary (realSlips g D X) x := by
    simp [boundary,smul_add,smul_sub]
  rw [he,realWork,realWork,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> simp [hb,circuit_smul,dot] <;> ring

lemma Normalized.face (hn : Normalized g D L w β) (A : Region) (h : Face → V) :
    Integrable (fun p => source g D L w β p * faceWork g D A h (install g D 0 p)^2)
      (measure g D) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ↥(bonds g D) → V) 1).exists_bound_of_continuousOn
    (realWork_cont g D A h).continuousOn
  have hf : Measurable fun p => faceWork g D A h (install g D 0 p) :=
    measurable_from_prod_countable_right fun m =>
      measurable_const (a := faceWork g D A h (install g D 0 (m,0)))
  refine (((hn 0 0).2 2).mul_const (K^2)).mono'
    ((density_measurable _ _ _ _ _ _ _ _).mul (hf.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards with p
  let u := 1 + ‖p.1‖
  have hu : 0 < u := by unfold u; positivity
  have hm : ‖embedInt g D p.1‖ ≤ u := by
    refine (pi_norm_le_iff_of_nonneg hu.le).mpr fun i => ?_
    have hi : ‖embedInt g D p.1 i‖ = ‖p.1 i‖ := by simp [embedInt,Prod.norm_def,Int.norm_eq_abs]
    rw [hi]
    exact (norm_le_pi_norm _ i).trans (le_add_of_nonneg_left zero_le_one)
  have hk := hK (u⁻¹ • embedInt g D p.1) (by
    simpa [norm_smul,abs_of_pos hu,inv_mul_le_iff₀ hu] using hm)
  rw [realWork_scale,realWork_int A h p,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hu),
    inv_mul_le_iff₀ hu] at hk
  have hd : 0 ≤ source g D L w β p := density_nn _ _ _ _ _ _ _ _ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hd (sq_nonneg _)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hk 2

end Orientation.Ext

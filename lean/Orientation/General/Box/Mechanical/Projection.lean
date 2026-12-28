import Orientation.General.Box.Mechanical.Phase
import Orientation.Free.Geometry.Capacity

/-! The zero-spin projection is self-adjoint in the active bond sum.
The unweighted Korn constant is common to the two boundary conditions. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Mechanical

variable {g : Geometry} {D : Domain} {X : Field}

def strip (g : Geometry) (D : Domain) (X : Field) : Field :=
  X - spin g D X • R g

lemma strip_raw (hD : Box D) (g : Geometry) (s : Config) :
    strip g D (raw g s) = distortion g D s := by
  funext e
  simp only [distortion,angle_eq hD,strip,Pi.sub_apply,Pi.smul_apply]

lemma rot_pos (hD : Box D) (g : Geometry) : 0 < rotNorm g D := by
  cases hD with
  | free hn => exact Free.rot_pos _ hn
  | periodic hn => exact Periodic.rot_pos _ hn

lemma work_symm (g : Geometry) (D : Domain) (F X : Field) :
    work g D F X = work g D X F :=
  sum_congr rfl fun _ _ => by simp [dot,mul_comm]

lemma spin_num (hD : Box D) (g : Geometry) (F : Field) :
    spin g D F * rotNorm g D = work g D F (R g) := div_mul_cancel₀ _ (rot_pos hD g).ne'

lemma strip_work (g : Geometry) (D : Domain) (F X : Field) :
    work g D (strip g D F) X = work g D F (strip g D X) := by
  rw [strip,work_sub,work_scale,work_symm g D (R g) X,
    work_symm g D F (strip g D X),strip,work_sub,work_scale,
    work_symm g D (R g) F,work_symm g D X F]
  change _ - (work g D F (R g) / rotNorm g D) * _ =
    _ - (work g D X (R g) / rotNorm g D) * _
  ring

lemma norm_strip (hD : Box D) (g : Geometry) (F : Field) :
    normSq g D (strip g D F) ≤ normSq g D F := by
  have hh : work g D (strip g D F) (R g) = 0 := by
    rw [strip,work_sub,work_scale,show work g D (R g) (R g) = rotNorm g D from rfl,
      spin_num hD,sub_self]
  change work g D (strip g D F) (strip g D F) ≤ work g D F F
  rw [strip_work]
  have hs : strip g D (strip g D F) = strip g D F := by
    have hz : spin g D (strip g D F) = 0 := by
      change work g D (strip g D F) (R g) / rotNorm g D = _
      rw [hh,zero_div]
    rw [strip,hz,zero_smul,sub_zero]
  rw [hs,work_symm,strip,work_sub,work_scale,work_symm g D (R g) F,← spin_num hD]
  have hp := rot_pos hD g
  linarith only [mul_nonneg (sq_nonneg (spin g D F)) hp.le]

lemma ext_strip (g : Geometry) (D : Domain) (X : Field) :
    extSq g D (strip g D X) = extSq g D X := by
  apply sum_congr rfl
  intro e _
  have he : dot (vector g e.2) (strip g D X e) = dot (vector g e.2) (X e) := by
    simp [strip,R,J,dot]
    ring
  rw [he]

lemma periodic_spin {n : ℕ} (g : Geometry) (X : Field) :
    spin g (.periodic n) (Periodic.periodize n X) = spin g (.periodic n) X := by
  unfold spin
  congr 1
  exact sum_congr rfl fun e he => by rw [Periodic.periodize_on he]

lemma periodic_strip {n : ℕ} (g : Geometry) (X : Field) :
    Periodic.periodize n (strip g (.periodic n) X) =
      Periodic.removeSpin g n (Periodic.periodize n X) := by
  funext e
  rw [Periodic.removeSpin,periodic_spin]
  rfl

lemma periodic_norm {n : ℕ} (g : Geometry) (X : Field) :
    Periodic.normSq g n (Periodic.periodize n X) = normSq g (.periodic n) X :=
  sum_congr rfl fun e he => by rw [Periodic.periodize_on he]

lemma periodic_ext {n : ℕ} (g : Geometry) (X : Field) :
    Periodic.extSq g n (Periodic.periodize n X) = extSq g (.periodic n) X :=
  sum_congr rfl fun e he => by rw [Periodic.periodize_on he]

def kornCost : ℝ := max Free.kornConstant 18
lemma kornCost_pos : 0 < kornCost := lt_max_of_lt_left Free.kornConstant_pos

theorem korn (hD : Box D) (hx : Closed g D X) :
    normSq g D (strip g D X) ≤ kornCost * extSq g D X := by
  rw [← ext_strip]
  cases hD with
  | @free n hn =>
    have h : Free.Closed g n X := hx
    exact (Free.korn hn h.remove (Free.remove_spin g hn X)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (ext_nonneg g (.free n) _))
  | @periodic n hn =>
    have h : Periodic.ClosedBox g n X := hx
    have hi := Periodic.korn hn ((h.closed hn).remove n)
      ((Periodic.periodize_repeats n X).remove g) (Periodic.remove_spin _ hn _)
    rw [← periodic_strip,periodic_norm,periodic_ext] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (ext_nonneg _ _ _))

lemma work_sq (g : Geometry) (D : Domain) (F X : Field) :
    work g D F X ^ 2 ≤ normSq g D F * normSq g D X :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := fun e => sq (F e)) (g := fun e => sq (X e))
    (fun _ _ => sq_nonneg' _) (fun _ _ => sq_nonneg' _) (fun _ _ => sq_dot_le _ _)

lemma work_bound (hD : Box D) (hx : Closed g D X) (F : Field) :
    work g D (strip g D F) X ^ 2 ≤
      kornCost * normSq g D F * extSq g D X := by
  rw [strip_work]
  apply (work_sq _ _ _ _).trans
  exact (mul_le_mul_of_nonneg_left (korn hD hx) (norm_nonneg _ _ _)).trans_eq (by ring)

end Orientation.Ext.Mechanical

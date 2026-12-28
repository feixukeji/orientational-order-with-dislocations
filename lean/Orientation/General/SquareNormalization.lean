import Orientation.General.Normalization
import Orientation.General.Response
import Orientation.Square.Korn

/-! The square lattice with two independent diagonal slips: normalization
for arbitrary fixed sets and all affine tilts. -/
noncomputable section
open MeasureTheory Real
namespace Orientation.Ext.Square

variable {ν : Dir → ℝ} {w : Core} {w₀ β : ℝ} {Λ : Region}

lemma length_pos (i : Dir) : 0 < sq (vector .square i) := by
  fin_cases i <;> norm_num [sq,dot]

theorem strictLocal (Λ : Region) (hν : ∀ i, 0 < ν i) (hw : 0 < w₀) :
    StrictLocal .square Λ (.springs ν) w₀ := by
  intro X hx
  let D := Domain.fixed Λ
  let Y := embed X
  have hz (e : Bond) (h : e ∉ bonds .square D) : Y e = 0 := by simp [Y,embed,h,D] at *
  have hf : Function.HasFiniteSupport Y :=
    (bonds .square D).finite_toSet.subset fun e he => by_contra fun hn => he (hz e hn)
  have he : 0 ≤ (∑ e ∈ bonds .square D, projection .square ν e.2 (Y e)^2) / 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hq (x : T) (i : Dir) : 0 ≤ w₀ * sq (circuit Y x i) := mul_nonneg hw.le (sq_nonneg' _)
  have hc (x : T) : 0 ≤ ∑ i ∈ triangles .square, w₀ * sq (circuit Y x i) :=
    Finset.sum_nonneg fun i _ => hq x i
  simp only [lowerEnergy,zero_mul,show (0:ℝ)^2 = 0 by norm_num,zero_div,add_zero,localElastic]
  refine lt_of_le_of_ne (add_nonneg he (Finset.sum_nonneg fun x _ => hc x)) ?_
  intro h
  obtain ⟨hp,hr⟩ := (add_eq_zero_iff_of_nonneg he (Finset.sum_nonneg fun x _ => hc x)).mp h.symm
  apply hx
  apply embed_eq_zero
  apply rigid hf
  · intro e
    by_cases hem : e ∈ bonds .square D
    · have hsum := (div_eq_zero_iff.mp hp).resolve_right (by norm_num)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum e hem
      have hs := (sq_eq_zero_iff.mp hi)
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hs).resolve_right
        (sqrt_pos.mpr (length_pos _)).ne')).resolve_left (sqrt_pos.mpr (hν _)).ne'
    · simp [P,hz e hem,dot]
  · intro x i
    by_cases hm : x ∈ cells D
    · have hs := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hc x).mp hr x hm
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hq x i).mp hs i (by simp [triangles])
      exact sq_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hw.ne')
    · exact circuit_outside Y hz x hm i

theorem normalized (Λ : Region) (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β) :
    Normalized .square (.fixed Λ) (.springs ν) w β :=
  fixed_normalized (strictLocal Λ hν hw.1) hw hb

theorem local_normalized (Λ : Region) (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w)
    (hb : 0 < β) {s : Config} (hs : allowed .square w s) :
    0 < mass .square (.fixed Λ) (.springs ν) w β 0 0 s ∧
      Integrable (density .square (.fixed Λ) (.springs ν) w β 0 0 s)
        (measure .square (.fixed Λ)) :=
  fixed_local (strictLocal Λ hν hw.1) hw hb s hs.2.2 0 0

theorem hessian (hΛ : Λ.Nonempty) (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w)
    (hb : 0 < β) (F : Strain) :
    let f := freeEnergy .square (.fixed Λ) (.springs ν) w β F
    let gap := bareTotal .square (.fixed Λ) (.springs ν) F / Λ.card - deriv (deriv f) 0
    let E := sample .square (.fixed Λ) (.springs ν) w β 0
    let W := strainWork .square (.fixed Λ) (.springs ν) F
    ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap = β / Λ.card * (E (fun s => W s ^ 2) - E W ^ 2) :=
  Ext.hessian (normalized Λ hν hw hb) hb (Finset.card_pos.mpr hΛ) F

end Orientation.Ext.Square

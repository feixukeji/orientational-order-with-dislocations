import Orientation.General.Compatible
import Orientation.General.Response

/-! Strict local coercivity, normalization and the response identity for
finite-range interactions on both lattices, with no restriction on the shape
of the updated set. -/
noncomputable section
open Real MeasureTheory Finset
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region} {K : Kernel} {w₀ β : ℝ} {w : Core}

def tails (g : Geometry) (Λ : Region) := (bonds g (.fixed Λ)).image Prod.fst

lemma supported (X : ArrayAt g Λ) : Supported (tails g Λ) (embed X) := by
  intro x hx i
  have he : (x,i) ∉ bonds g (.fixed Λ) := fun h => hx (mem_image_of_mem Prod.fst h)
  simp [embed,he]

lemma convolve_half (g : Geometry) (K : Kernel) (X : Field) (e : Bond) :
    convolve g K (fun i => (1/2:ℝ) • X i) e = (1/2:ℝ) • convolve g K X e := by
  simp only [convolve,smul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ext <;> simp [action] <;> ring

theorem fixed_energy (K : Kernel) (X : Field)
    (hx : ∀ e, e ∉ bonds g (.fixed Λ) → X e = 0) :
    localElastic g (.fixed Λ) (.quadratic K) X = energySum g K (tails g Λ) X / 2 := by
  have hy : (fun e => if e ∈ bonds g (.fixed Λ) then (1/2:ℝ) • X e else X e) =
      fun e => (1/2:ℝ) • X e := by
    funext e
    by_cases h : e ∈ bonds g (.fixed Λ) <;> simp [h,hx]
  have hs : bonds g (.fixed Λ) ⊆ tails g Λ ×ˢ dirs g := fun e he =>
    mem_product.mpr ⟨mem_image_of_mem _ he,(bond_mem _).mp he |>.1⟩
  simp only [localElastic,hy,convolve_half,dot_smul,← mul_sum]
  rw [one_div,inv_mul_eq_div,energySum,
    ← sum_product (f := fun e => dot (X e) (convolve g K X e))]
  congr 1
  exact sum_subset hs fun e _ h => by simp [hx _ h,dot]

theorem strictLocal (Λ : Region) (hk : stable g K) (hw : 0 < w₀) :
    StrictLocal g Λ (.quadratic K) w₀ := by
  intro X hn
  have hz (e) (h : e ∉ bonds g (.fixed Λ)) : embed X e = 0 := by simp [embed,h]
  have hi := supported X
  have he := div_nonneg (energy_nonneg hi hk) (by norm_num : (0:ℝ) ≤ 2)
  have hq (x : T) (i : Dir) : 0 ≤ w₀ * sq (circuit (embed X) x i) :=
    mul_nonneg hw.le (sq_nonneg' _)
  have hc (x : T) : 0 ≤ ∑ i ∈ triangles g, w₀ * sq (circuit (embed X) x i) :=
    sum_nonneg fun i _ => hq x i
  simp only [lowerEnergy,zero_mul,show (0 : ℝ)^2 = 0 by norm_num,zero_div,add_zero,
    fixed_energy K _ hz]
  refine lt_of_le_of_ne (add_nonneg he (sum_nonneg fun x _ => hc x)) ?_
  intro h
  obtain ⟨hp,hr⟩ := (add_eq_zero_iff_of_nonneg he (sum_nonneg fun x _ => hc x)).mp h.symm
  have hclosed : Periodic.Closed g (embed X) := by
    intro x i hmem
    by_cases hm : x ∈ cells (.fixed Λ)
    · have hs := (sum_eq_zero_iff_of_nonneg fun x _ => hc x).mp hr x hm
      have hi' := (sum_eq_zero_iff_of_nonneg fun i _ => hq x i).mp hs i hmem
      exact sq_eq_zero.mp ((mul_eq_zero.mp hi').resolve_left hw.ne')
    · exact circuit_outside _ hz x hm i
  have hzero := strict hi hclosed hk ((div_eq_zero_iff.mp hp).resolve_right (by norm_num))
  apply hn
  apply embed_eq_zero
  funext e
  by_cases hem : e ∈ bonds g (.fixed Λ)
  · exact hzero e.1 e.2 ((bond_mem _).mp hem).1
  · exact hz e hem

theorem normalized (Λ : Region) (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β) :
    Normalized g (.fixed Λ) (.quadratic K) w β :=
  fixed_normalized (strictLocal Λ hk hw.1) hw hb

theorem local_normalized (Λ : Region) (hk : stable g K) (hw : coreOK g w₀ w)
    (hb : 0 < β) {s : Config} (hs : allowed g w s) :
    0 < mass g (.fixed Λ) (.quadratic K) w β 0 0 s ∧
      Integrable (density g (.fixed Λ) (.quadratic K) w β 0 0 s) (measure g (.fixed Λ)) :=
  fixed_local (strictLocal Λ hk hw.1) hw hb s hs.2.2 0 0

theorem hessian (hΛ : Λ.Nonempty) (hk : stable g K) (hw : coreOK g w₀ w)
    (hb : 0 < β) (F : Strain) :
    let f := freeEnergy g (.fixed Λ) (.quadratic K) w β F
    let gap := modulus g K F - deriv (deriv f) 0
    let E := sample g (.fixed Λ) (.quadratic K) w β 0
    let W := strainWork g (.fixed Λ) (.quadratic K) F
    ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap = β / Λ.card * (E (fun s => W s ^ 2) - E W ^ 2) := by
  have h := Ext.hessian (normalized Λ hk hw hb) hb (card_pos.mpr hΛ) F
  have hn : (Λ.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hΛ).ne'
  simpa only [bareTotal,size,mul_div_cancel_left₀ _ hn] using h

end Orientation.Ext.Range

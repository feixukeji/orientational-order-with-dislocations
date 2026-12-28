import Orientation.General.KernelTests
import Orientation.Square.Spectrum
import Orientation.Square.Limit.Slots

/-! Square charge tests with a finite-range elastic interaction. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Range

variable {K : Kernel} {β C ε w₀ : ℝ} {w : Core} {Λ : Region}

def law (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :=
  sample g (.fixed Λ) (.quadratic K) w β 0
def mean {g : Geometry} (K : Kernel) (w : Core) (β : ℝ) (f : FixedDraw g Λ → ℝ) :=
  (∫ p, density g (.fixed Λ) (.quadratic K) w β 0 0 0 p * f p ∂measure g (.fixed Λ)) /
    mass g (.fixed Λ) (.quadratic K) w β 0 0 0

def SquareMoment (Λ : Region) (K : Kernel) (w : Core) (β ε : ℝ) : Prop :=
  ∀ h u : Face → V, ∀ H : ℝ, (∀ t : ℝ, phaseBudget Λ (Square.faceMap ∘ (t • h)) (t^2 * H)) →
    Integrable (fun p => density .square (.fixed Λ) (.quadratic K) w β 0 0 0 p *
      Square.phase 0 h u p ^ 2) (Square.ref Λ) ∧
    mean K w β (fun p : Square.FixedDraw Λ => Square.phase 0 h u p ^ 2) ≤
      ε * (H + Square.siteCost Λ u)

theorem square_moments (hk : stable .square K) (hs : SymbolBound .square K C) (hc : 0 < C) :
    ∃ A a T : ℝ, 0 < A ∧ 0 < a ∧ 0 < T ∧
    ∀ w₀ w, coreOK .square w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, SquareMoment Λ K w β (A * exp (-a * min 1 w₀ * β)) := by
  obtain ⟨A,a,T,hA,ha,hT,H⟩ := Square.joint_compare (coefficients_pos .square)
  have hd := rate_pos hc
  refine ⟨2*A,a * rate C,T / rate C,by positivity,by positivity,by positivity,?_⟩
  intro w₀ w hw β hb ht Λ h u B hB
  let b := β * (rate C * min 1 w₀)
  have ht' : T ≤ min 1 (1:ℝ) * b := by
    rw [min_self,one_mul]
    unfold b
    linarith only [(div_le_iff₀ hd).mp ht]
  have hb' : 0 < b := hT.trans_le (by simpa using ht')
  have hz := normalized Λ hk hw hb
  have hB' : 0 ≤ B := by simpa using Square.budget_nonneg (hB 1)
  have hu : 0 ≤ Square.siteCost Λ u := sum_nonneg fun _ _ => sq_nonneg' _
  let M := A * exp (-a*b) * (B + Square.siteCost Λ u)
  have hm : 0 ≤ M := by unfold M; positivity
  rw [show 2*A*exp (-(a * rate C)*min 1 w₀*β)*(B+Square.siteCost Λ u) = 2*M by
    unfold M b; ring_nf]
  apply Ext.variance_of_cosine (u := Square.phase 0 h u)
    (density_measurable _ _ _ _ _ _ _ _) (hz.integrable 0 0)
    (density_nn _ _ _ _ _ _ _ _) (hz.mass_pos 0 0) (Square.phase_measurable Λ 0 h u) hm
  intro t
  have he (p : Square.FixedDraw Λ) :
      t * Square.phase 0 h u p = Square.phase 0 (t • h) (t • u) p := by
    simpa only [smul_zero] using (Square.phase_scale 0 h u t p).symm
  simp_rw [he]
  rw [neg_mul]
  refine kernel_test hk hs hc hw hb _ (Square.phase_measurable Λ 0 (t • h) (t • u))
    (Square.phase_invariant _ _ _) (Square.phase_sub _ _ _) (M*t^2) ?_
  intro w' hw' N p
  have hcmp := H 1 w' hw' b hb' ht' Λ 0 (t • h) (t • u) _ (hB t) N p
  exact hcmp.weaken (le_of_eq (by
    rw [min_self,mul_one,Square.siteCost_scale,
      show Square.stressCost Λ 0 = 0 by simp [Square.stressCost]]
    unfold M
    ring))

theorem SquareMoment.boundary (h : SquareMoment Λ K w β ε) (he : 0 ≤ ε) :
    ChargeBound .square (.fixed Λ) (law .square Λ K w β) ε := by
  intro A v
  obtain ⟨u,H,_,heq,hB,hcost⟩ := Square.face_phase Λ A v
  change mean K w β (fun p : Square.FixedDraw Λ =>
    faceWork .square (.fixed Λ) A v (Square.state p)^2) ≤ _
  simp_rw [heq]
  apply (h u 0 H hB).2.trans
  simp only [Square.siteCost,Pi.zero_apply,sq_zero,sum_const_zero,add_zero]
  exact mul_le_mul_of_nonneg_left hcost he

theorem SquareMoment.direction (h : SquareMoment Λ K w β ε) (he : 0 ≤ ε)
    (G : Dir → V) {M : ℝ} (hG : ∀ i, sq (G i) ≤ M) :
    law .square Λ K w β (fun s =>
      (∑ e ∈ Square.active Λ, dot (G e.2) (raw .square s e))^2) ≤
      1300 * ε * Λ.card * M := by
  obtain ⟨u,v,H,_,heq,hB,hcost⟩ := Square.direction_phase Λ G hG
  change mean K w β (fun p : Square.FixedDraw Λ =>
    (∑ e ∈ Square.active Λ, dot (G e.2) (raw .square (Square.state p) e))^2) ≤ _
  simp_rw [heq]
  apply (h u v H hB).2.trans
  linarith only [mul_le_mul_of_nonneg_left hcost he]

lemma SquareMoment.wave_part (h : SquareMoment Λ K w β ε) (he : 0 ≤ ε)
    {I : Finset Slot} (hI : I ∈ spectra .square) (k : V) (ξ : Pol) (p : ℂ → ℝ)
    (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖)
    (ha : ∀ s, p (amplitude .square (.fixed Λ) I k ξ s) =
      Square.slotSum Λ I (Square.waveTest k ξ p) s) :
    WavePart .square (.fixed Λ) (.quadratic K) w β I k
      (700 * ε * Λ.card * sq k) ξ p := by
  let u := Square.waveTest k ξ p
  let h₁ := Square.primaryTest I u
  let h₂ := Square.secondaryTest I u
  obtain ⟨H,hH,hcost⟩ := Square.wave_budget Λ I k ξ hp
  obtain ⟨hi,hm⟩ := h h₁ h₂ H hH
  have hh (z : Square.FixedDraw Λ) :
      p (amplitude .square (.fixed Λ) I k ξ (Square.state z)) ^ 2 =
        Square.phase 0 h₁ h₂ z ^ 2 := by
    rw [ha,Square.slot_phase hI,neg_sq]
  change (Integrable (fun z => source .square (.fixed Λ) (.quadratic K) w β z *
    p (amplitude .square (.fixed Λ) I k ξ (Square.state z)) ^ 2) (Square.ref Λ)) ∧
    mean K w β (fun z : Square.FixedDraw Λ =>
      p (amplitude .square (.fixed Λ) I k ξ (Square.state z)) ^ 2) ≤ _
  simp_rw [hh]
  refine ⟨hi,hm.trans ?_⟩
  change H + Square.siteCost Λ h₂ ≤ 700 * Λ.card * Square.waveSize k ξ at hcost
  unfold Square.waveSize at hcost
  linarith only [mul_le_mul_of_nonneg_left hcost he]

theorem SquareMoment.spectrum (h : SquareMoment Λ K w β ε) (he : 0 ≤ ε) (hΛ : Λ.Nonempty) :
    SpectrumBound .square (.fixed Λ) (law .square Λ K w β) 1400 ε := by
  intro I hI k _
  refine spectrum_of_parts (D := .fixed Λ) (M := 700 * ε * Λ.card * sq k) (card_pos.mpr hΛ) ?_
    (fun ξ => h.wave_part he hI k ξ Complex.re (fun z u => Complex.abs_re_le_norm (z-u))
      (Square.amplitude_re _ _ _ ξ))
    (fun ξ => h.wave_part he hI k ξ Complex.im (fun z u => Complex.abs_im_le_norm (z-u))
      (Square.amplitude_im _ _ _ ξ))
  simp only [correction,size]
  exact le_of_eq (by ring)

end Orientation.Ext.Range

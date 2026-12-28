import Orientation.General.Distortion.Tests
import Orientation.General.Wrapped

/-! Charge-only comparison kernels in triangular coordinates. For the
square path observable the reciprocal shifts are tested after `backTest`.
General square edge observables use both subdivisions. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Range

theorem tri_reference : ∃ α T : ℝ, 0 < α ∧ 0 < T ∧ FaceReference .tri α 5400 T := by
  obtain ⟨α,T,ha,hT,hh⟩ := Square.triangular_compare
  refine ⟨α,T,ha,hT,?_⟩
  intro Λ h H hH w hw b hb ht N p
  have he := hh 1 w hw b hb (by simpa using ht) Λ h H hH N (toTri ∘ p)
  simp only [tri_density hw,toTri_sub,oldDraw]
  simpa only [Function.comp_apply,Joint.obs_eq,Pi.zero_apply,zero_mul,sum_const_zero,
    zero_sub,min_self,mul_one] using he

theorem square_reference :
    ∃ α T : ℝ, 0 < α ∧ 0 < T ∧ FaceReference .square α 5400 T := by
  obtain ⟨c,T,hc,hT,H⟩ := Square.wrapped_compare
  obtain ⟨d,hd⟩ := Square.buffer_exists (coefficients_pos .square)
  have hp : 0 < d := zero_lt_one.trans_le hd.1
  refine ⟨c/(18*d),max (18*d*T) (2*Joint.siteThreshold),by positivity,
    lt_max_of_lt_left (by positivity),?_⟩
  intro Λ h M hm w hw b hb ht N p
  have ht' : T ≤ min 1 ((1:ℝ)/18) * (b/d) := by
    norm_num
    rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith only [(le_max_left _ _).trans ht]
  have hs : Joint.siteThreshold ≤ b * (1/2) := by linarith only [(le_max_right _ _).trans ht]
  have he := H _ d (coefficients_pos .square) hd 1 w hw b hb ht' hs Λ 0 h M hm N p
  apply he.weaken
  rw [show extensionCost Λ 0 = 0 by simp [extensionCost],mul_zero,zero_add,
    show -c * min 1 ((1:ℝ)/18) * (b/d) = -(c/(18*d)) * b by norm_num; ring]

theorem face_reference (g : Geometry) :
    ∃ α T : ℝ, 0 < α ∧ 0 < T ∧ FaceReference g α 5400 T := by
  cases g
  · exact tri_reference
  · exact square_reference

def BothReference (α D T : ℝ) : Prop :=
  ∀ (Λ : Region) (h j : Face → V) (H : ℝ), phaseBudget Λ (Square.faceMap ∘ h) H →
    ∀ w : Core, coreOK .square 1 w → ∀ b : ℝ, 0 < b → T ≤ b →
    ∀ N : ℕ, ∀ p : Fin N → Square.FixedDraw Λ,
    Joint.Compare (fun i k => density .square (.fixed Λ) (referenceLaw .square)
      w b 0 0 0 (p i-p k))
      (fun i => Square.phase 0 h j (p i))
      (D * exp (-α*b) * (H + Square.siteCost Λ j))

theorem both_reference :
    ∃ α D T : ℝ, 0 < α ∧ 0 < D ∧ 0 < T ∧ BothReference α D T := by
  obtain ⟨D,α,T,hd,ha,ht,H⟩ := Square.joint_compare (coefficients_pos .square)
  refine ⟨α,D,T,ha,hd,ht,?_⟩
  intro Λ h j M hm w hw b hb ht' N p
  have he := H 1 w hw b hb (by simpa using ht') Λ 0 h j M hm N p
  apply he.weaken
  rw [show Square.stressCost Λ 0 = 0 by simp [Square.stressCost],mul_zero,zero_add,
    min_self,mul_one]

lemma BothReference.resolve {α D T M H : ℝ} (hr : BothReference α D T) (hd : 0 < D)
    {Λ : Region} {s : Bond → ℝ} {h j : Face → V} {u : Square.FixedDraw Λ → ℝ}
    (hu : ∀ p, u p = Square.phase s h j p)
    (hh : phaseBudget Λ (Square.faceMap ∘ h) H)
    (hb : Square.stressCost Λ s + H + Square.siteCost Λ j ≤ M) : Resolved α D T u M := by
  have hs : 0 ≤ Square.stressCost Λ s := sum_nonneg fun _ _ => sq_nonneg _
  have hH := Square.budget_nonneg hh
  have hj : 0 ≤ Square.siteCost Λ j := sum_nonneg fun _ _ => sq_nonneg' _
  have hm : 0 ≤ M := by linarith
  let A := Square.active Λ
  let L := loadSum .square Λ A id s
  have ha (e : Bond) (he : e ∈ A) : id e ∈ bonds .square (.fixed Λ) := he
  refine ⟨hm,Square.phase 0 h j,L,fun X => ?_,fun p => ?_,?_⟩
  · have hn : 0 ≤ springForm .square Λ X := by
      rw [springForm_eq]
      exact sum_nonneg fun _ _ => sq_nonneg _
    apply (loadSum_bound Function.injective_id ha s X).trans
    apply mul_le_mul_of_nonneg_right _ hn
    change Square.stressCost Λ s ≤ M
    linarith
  · rw [hu,Square.phase,Square.phase]
    have he : L (array p) = ∑ e ∈ A, s e * Square.extn p e := loadSum_array ha s p
    rw [he]
    simp only [Pi.zero_apply,zero_mul,sum_const_zero,A]
    ring
  · intro w hw b hb' ht N p
    exact (hr Λ h j H hh w hw b hb' ht N p).weaken
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Orientation.Ext.Range

import Orientation.General.TriBounds
import Orientation.General.ZeroMode
import Orientation.General.Symbol.Stability

/-! Charge and affine response bounds, uniform over the core and the
finite set, for a general stable interaction. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Range
variable {g : Geometry} {K : Kernel} {Λ : Region} {w : Core} {w₀ β ε : ℝ}

def ChargeMoment (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β ε : ℝ) :=
  match g with
  | .tri => TriMoment Λ K w β ε
  | .square => SquareMoment Λ K w β ε

theorem stability (g : Geometry) (K : Kernel) (hk : stable g K) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : Region, ∀ X : Field, (∀ e, e ∉ bonds g (.fixed Λ) → X e = 0) →
      springSq g Λ X ≤ C * (2 * localElastic g (.fixed Λ) (.quadratic K) X + curlSq g Λ X) := by
  obtain ⟨C,hC,h⟩ := symbol_stability g K hk
  exact ⟨C,hC,fun _ _ hx => stability_of_symbol h hx⟩

theorem moments (hk : stable g K) :
    ∃ A a T : ℝ, 0 < A ∧ 0 < a ∧ 0 < T ∧
    ∀ w₀ w, coreOK g w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, ChargeMoment g Λ K w β (A * exp (-a * min 1 w₀ * β)) := by
  obtain ⟨C,hC,hs⟩ := symbol_stability g K hk
  cases g
  · exact tri_moments hk hs hC
  · exact square_moments hk hs hC

lemma ChargeMoment.boundary (h : ChargeMoment g Λ K w β ε) (he : 0 ≤ ε) :
    ChargeBound g (.fixed Λ) (law g Λ K w β) ε := by
  cases g
  · exact TriMoment.boundary h
  · exact SquareMoment.boundary h he

lemma ChargeMoment.spectrum (h : ChargeMoment g Λ K w β ε) (he : 0 ≤ ε) (hΛ : Λ.Nonempty) :
    SpectrumBound g (.fixed Λ) (law g Λ K w β) 1400 ε := by
  cases g
  · intro I hi k hk ξ
    obtain ⟨h₁,h₂,h₃⟩ := TriMoment.spectrum h he hΛ I hi k hk ξ
    refine ⟨h₁,h₂,h₃.trans ?_⟩
    simp only [correction,add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) he) (sq_nonneg' k))
      (sum_nonneg fun _ _ => sq_nonneg _)
  · exact SquareMoment.spectrum h he hΛ

theorem ChargeMoment.response (h : ChargeMoment g Λ K w β ε) (he : 0 ≤ ε)
    (hz : Normalized g (.fixed Λ) (.quadratic K) w β) (hΛ : Λ.Nonempty) (hb : 0 < β)
    {M : ℝ} (hm : 0 < M)
    (hs : ∀ F, ∀ i ∈ dirs g, sq (stress g K F i) ≤ M * symSq F) :
    Response g (.fixed Λ) (.quadratic K) w β (1300*M) ε := by
  apply response_of_work hz hb (card_pos.mpr hΛ)
  intro F
  simp only [strainWork,fixed_distortion,work,size]
  cases g
  · apply (TriMoment.direction h he _ (hs F)).trans
    have := sym_nonneg F
    linarith only [show 0 ≤ ε * Λ.card * M * symSq F by positivity]
  · exact (SquareMoment.direction h he _ (fun i => hs F i (by simp [dirs]))).trans_eq
      (by ring)

theorem charge_response (hk : stable g K) :
    ∃ A a T D : ℝ, 0 < A ∧ 0 < a ∧ 0 < T ∧ 0 < D ∧
    ∀ w₀ w, coreOK g w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    let ε := A * exp (-a * min 1 w₀ * β)
    ∀ Λ : Region, Λ.Nonempty →
      Normalized g (.fixed Λ) (.quadratic K) w β ∧
      ChargeBound g (.fixed Λ) (law g Λ K w β) ε ∧
      SpectrumBound g (.fixed Λ) (law g Λ K w β) 1400 ε ∧
      Response g (.fixed Λ) (.quadratic K) w β D ε := by
  obtain ⟨A,a,T,hA,ha,hT,H⟩ := moments hk
  obtain ⟨M,hM,hs⟩ := stress_bound hk
  refine ⟨A,a,T,1300*M,hA,ha,hT,by positivity,?_⟩
  intro w₀ w hw β hb ht η Λ hΛ
  have hh := H w₀ w hw β hb ht Λ
  have hz := normalized Λ hk hw hb
  have he : 0 ≤ η := by unfold η; positivity
  exact ⟨hz,hh.boundary he,hh.spectrum he hΛ,hh.response he hz hΛ hb hM hs⟩

end Orientation.Ext.Range

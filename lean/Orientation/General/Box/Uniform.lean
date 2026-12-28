import Orientation.General.Box.Net
import Orientation.General.Box.Dual.Bounds
import Orientation.General.Box.Mechanical.Results
import Orientation.Free.Geometry.PositionUpper
import Orientation.Temperature

/-! A common choice of temperature and rate for the two spring models.
The input `A` allows for the numerical constant in the Fourier estimate. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid

structure Estimates (G : Grid) (g : Geometry) (ν : Dir → ℝ) (w : Core) (β C ε : ℝ) : Prop where
  normalized : Normalized g G.dom (springs g ν) w β
  mechanical : Mechanical.Bounds g G.dom (sample g G.dom (springs g ν) w β 0) C β
  charge : ChargeBound g G.dom (sample g G.dom (springs g ν) w β 0) ε
  slots : G.LocalBound g (springs g ν) w β ε

variable {G : Grid} {g : Geometry} {ν : Dir → ℝ} {w : Core} {w₀ β C c ε A : ℝ}

lemma mechanical_box (G : Grid) : Mechanical.Box G.dom := by
  unfold dom
  split
  · exact .periodic G.pos
  · exact .free G.pos

lemma estimates (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β)
    {D η : ℝ} (hd : 0 < D) (he : 0 ≤ η) (hu : 18*η ≤ 1/β)
    (h₁ : Mechanical.constant D ≤ C) (h₂ : 24*η ≤ ε)
    (hc : G.Characteristic g ν w β D η) : G.Estimates g ν w β C ε := by
  have hz := G.normalized hν hw hb
  have hm := Mechanical.bounds_of_normalized G.mechanical_box hz hb hd hu (hc.dual_bound he)
  exact ⟨hz,hm.mono hb h₁,hc.charge_bound hz he (by linarith),hc.local_bound hz he h₂⟩

lemma enlarge_spectrum {E : Average} (hh : SpectrumBound g G.dom E A ε)
    (ha : A ≤ C) (he : 0 ≤ ε) : SpectrumBound g G.dom E C ε := by
  intro I hI k hk ξ
  obtain ⟨h₀,h₁,h₂⟩ := hh I hI k hk ξ
  have hm : 0 ≤ correction G.dom := by unfold dom; split <;> simp [correction]
  exact ⟨h₀,h₁,h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha he)
      (add_nonneg (sq_nonneg' _) hm)) (sum_nonneg fun _ _ => sq_nonneg _))⟩

lemma rate_bound {a l : ℝ} (ha : c ≤ a) (hl : 0 < l) (hb : 0 < β) :
    exp (-a*l*β) ≤ exp (-c*l*β) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg ha) hl.le) hb.le)

theorem uniform (hν : springOK g ν) (A : ℝ) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧ A ≤ C ∧
    c ≤ Free.positionRate g ν ∧ c ≤ Periodic.positionRate g ν ∧
    ∀ w₀ w, coreOK g w₀ w → let l := min 1 w₀
    ∀ β : ℝ, C₀ * l⁻¹ * log (2/l) ≤ β → let ε := C * exp (-c*l*β)
      1 ≤ β ∧ 0 < ε ∧ (∀ G : Grid, G.Estimates g ν w β C ε) ∧
      ∀ n : ℕ, 4 ≤ n → Response g (.periodic n) (springs g ν) w β C ε := by
  obtain ⟨D,a,T,hD,ha,hT,hG⟩ := characteristic hν
  obtain ⟨R,b,S,hR,hb,_,hres⟩ := dual_response hν
  let C := max (max 1 R) (max A (max (Mechanical.constant D) (24*D)))
  let c := min (min a b) (min (Free.positionRate g ν) (Periodic.positionRate g ν))
  have hC : 1 ≤ C := le_max_of_le_left (le_max_left _ _)
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hc : 0 < c := lt_min (lt_min ha hb) (lt_min (Free.positionRate_pos hν)
    (Periodic.positionRate_pos hν))
  have ha' : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hb' : c ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hR' : R ≤ C := le_max_of_le_left (le_max_right _ _)
  have hm : max (Mechanical.constant D) (24*D) ≤ C := le_max_of_le_right (le_max_right _ _)
  obtain ⟨C₀,h₀,H⟩ := beta_threshold a (1/(18*D)) (max 1 (max T S)) ha (by positivity)
  refine ⟨C₀,C,c,h₀,hC',hc,le_max_of_le_right (le_max_left _ _),
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro w₀ w hw l β ht ε
  have hl : 0 < l := lt_min zero_lt_one hw.1
  have h1 : l ≤ 1 := min_le_left _ _
  obtain ⟨hp,hs,hδ⟩ := H l β hl h1 ht
  have hβ : 1 ≤ β := (le_max_left _ _).trans (hs.trans (mul_le_of_le_one_left hp.le h1))
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ((le_max_right _ _).trans hs)
  have hu : 18*(D*exp (-a*l*β)) ≤ 1/β := by
    rw [le_div_iff₀ hp]
    linarith only [(le_div_iff₀ (by positivity : 0 < 18*D)).mp hδ]
  have he : 24*(D*exp (-a*l*β)) ≤ ε := by
    rw [← mul_assoc]
    exact mul_le_mul ((le_max_right _ _).trans hm) (rate_bound ha' hl hp) (exp_nonneg _) hC'.le
  refine ⟨hβ,mul_pos hC' (exp_pos _),fun G =>
    estimates hν hw hp hD (by positivity) hu ((le_max_left _ _).trans hm) he
      (hG _ _ hw _ hp ht₁ G),fun n hn => ?_⟩
  apply Periodic.response_enlarge (hres _ _ hw _ hp ht₂ n hn) hp.le
  have he' : exp (-b*l*β) ≤ ε := (rate_bound hb' hl hp).trans
    (le_mul_of_one_le_left (exp_nonneg _) hC)
  exact mul_le_mul hR' he' (exp_nonneg _) hC'.le

end Orientation.Ext.Grid

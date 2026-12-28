import Orientation.General.Distortion.Split
import Orientation.Square.Mapping

/-! Reserve half of the transferred circulation energy for a discrete
Gaussian on the integer charges. Its comparison costs exponentially little
for arbitrary square-summable face coefficients. -/
noncomputable section
open Finset Real
open scoped ENNReal
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region} {w : Core} {w₀ β l t C : ℝ} {N : ℕ}

def discreteCore (g : Geometry) : Core := fun m => ENNReal.ofReal (sq (point g m))

lemma discrete_ok (g : Geometry) : admissibleCore (1/2) (discreteCore g) := by
  have h : coreOK g 1 (discreteCore g) := by
    refine ⟨zero_lt_one,by simp [discreteCore],fun m => ?_,fun m => by simp [discreteCore]⟩
    have hm : point g (-m) = -point g m := by simpa using point_sub g 0 m
    simp [discreteCore,hm,sq,dot]
  cases g
  · refine ⟨by norm_num,h.2.1,h.2.2.1,fun m => ?_⟩
    change ENNReal.ofReal _ ≤ ENNReal.ofReal (sq (lat m))
    exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg' (lat m)])
  · exact Square.core_second h

def siteVector (g : Geometry) (v : V) := if g = .tri then v else Square.invT v

lemma siteVector_dot (g : Geometry) (v : V) (m : T) :
    dot (siteVector g v) (lat m) = dot v (point g m) := by
  cases g
  · rfl
  · exact Square.second_dot _ _

lemma siteVector_bound (g : Geometry) (v : V) : sq (siteVector g v) ≤ 2 * sq v := by
  cases g
  · change sq v ≤ 2 * sq v
    linarith [sq_nonneg' v]
  · exact Square.invT_upper _

def siteFactor (β l : ℝ) (p : FixedDraw g Λ) :=
  ∏ f ∈ panels g Λ, atom (discreteCore g) (β*l/4) (chargeAt p f)

lemma siteFactor_eq (β l : ℝ) (p : FixedDraw g Λ) :
    siteFactor β l p = exp (-(β*l/4) * curlForm g Λ (array p)) := by
  have he : curlForm g Λ (array p) =
      ∑ f ∈ panels g Λ, sq (point g (chargeAt p f)) := by
    rw [panels,sum_product,curl_array]
    rfl
  rw [siteFactor,he,mul_sum,exp_sum]
  exact prod_congr rfl fun f _ => by
    simp [atom,discreteCore,ENNReal.toReal_ofReal (sq_nonneg' _)]

lemma factor_split (hw : coreOK g w₀ w) (hl : l ≤ w₀) (ht : 0 < t) (ht' : t ≤ w₀/2)
    (K : Kernel) (β : ℝ) (p : FixedDraw g Λ) :
    density g (.fixed Λ) (.quadratic K) w β 0 0 0 p =
      (density g (.fixed Λ) (referenceLaw g) (reduced g w l t) (β*t) 0 0 0 p *
        siteFactor β l p) * exp (-β * remainder g Λ K (l/2) t (array p) / 2) := by
  rw [density_factor hw hl ht ht',siteFactor_eq,mul_assoc,← exp_add]
  congr 2
  simp only [remainder,sub_apply,add_apply,smul_apply,smul_eq_mul]
  ring

def siteWork (Y : ArrayAt g Λ) (p : FixedDraw g Λ) :=
  ∑ f ∈ panels g Λ, dot (circulation Y f) (point g (chargeAt p f))

lemma compare_sites {k : Fin N → Fin N → ℝ} {u : Fin N → ℝ} {M : ℝ}
    (p : Fin N → FixedDraw g Λ) (Y : ArrayAt g Λ) (h : Joint.Compare k u M)
    (hb : 0 < β) (hl : 0 < l) (ht : 8 * Joint.siteThreshold ≤ l * β)
    (he : β * exp (-(1/16)*l*β) ≤ 1/3) :
    Joint.Compare (fun i j => k i j * siteFactor β l (p i-p j))
      (fun i => u i - siteWork Y (p i)) (M + curlForm g Λ Y / β) := by
  have hh := Square.append_sites h (discrete_ok g) (show 0 < β*l/4 by positivity)
    (by linarith only [ht]) (panels g Λ) (fun i => chargeAt (p i))
    (fun f => siteVector g (circulation Y f))
  simp only [siteVector_dot] at hh
  simp only [siteFactor,chargeAt_sub,siteWork]
  apply hh.weaken
  have hs : ∑ f ∈ panels g Λ, sq (siteVector g (circulation Y f)) ≤ 2 * curlForm g Λ Y := by
    rw [← curlSum,mul_sum]
    exact sum_le_sum fun _ _ => siteVector_bound _ _
  apply add_le_add_right
  rw [show -(β*l/4*(1/2))/2 = -(1/16)*l*β by ring]
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  rw [le_div_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_right he (curlForm_nn Y)]

lemma quadratic_shift_nn {k : Fin N → Fin N → ℝ} {u : Fin N → ℝ} {r M : ℝ}
    (h : Joint.Compare k u r) (hb : 0 < β) (Q : QuadraticForm ℝ (ArrayAt g Λ))
    (hq : ∀ X, 0 ≤ Q X) (f : ArrayAt g Λ →ₗ[ℝ] ℝ) (hm : 0 ≤ M)
    (hf : ∀ X, f X ^ 2 ≤ M * Q X) (p : Fin N → ArrayAt g Λ) :
    Joint.Compare (fun i j => k i j * exp (-β * Q (p i - p j) / 2))
      (u + fun i => f (p i)) (r + M / (2*β)) := by
  rcases hm.eq_or_lt with hz | hp
  · have he : (fun i => f (p i)) = 0 := by
      funext i
      exact sq_eq_zero_iff.mp (le_antisymm (by simpa [← hz] using hf (p i)) (sq_nonneg _))
    rw [he,add_zero,← hz,zero_div,add_zero]
    exact h.quadratic hb Q hq p
  · exact h.quadratic_shift hb Q f hp hf p

end Orientation.Ext.Range

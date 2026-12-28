import Orientation.General.SquarePath
import Orientation.General.Wrapped

/-! Lower positional estimate, for every square reciprocal vector. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Square

lemma loss_bound (x y : T) (v : V) :
    pathLoss x y (faceMap v) ≤ 1024 * sq v * log (2 + distance .square x y) := by
  have hr : radius x y ≤ 2 * distance .square x y := by
    rw [radius,distance,← lat_sub,← sqrt_sq (show (0:ℝ) ≤ 2 by norm_num),← sqrt_mul (sq_nonneg _)]
    apply sqrt_le_sqrt
    rw [lattice_square]
    generalize x-y = z
    norm_num [sq,dot,point,phys]
    nlinarith [sq_nonneg ((z.1:ℝ)-z.2)]
  have hm : 0 ≤ distance .square x y := sqrt_nonneg _
  have hp : 0 ≤ radius x y := sqrt_nonneg _
  have hl : log (2+radius x y) ≤ 2 * log (2+distance .square x y) := by
    rw [two_mul,← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by nlinarith)
  have hf : sq (faceMap v) ≤ sq v := by
    have hz : faceMap 0 = 0 := by ext <;> simp [faceMap,cart]
    simpa [hz] using faceMap_diff v 0
  unfold pathLoss
  rw [show (1024:ℝ) * sq v * log (2 + distance .square x y) =
      512 * sq v * (2 * log (2 + distance .square x y)) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num)) hl
    (log_nonneg (by linarith)) (mul_nonneg (by norm_num) (sq_nonneg' _))

variable {ν : Dir → ℝ}

theorem position_lower (hν : ∀ i, 0 < ν i) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
    ∀ w₀ w, coreOK .square w₀ w → let l := min 1 w₀
    ∀ β : ℝ, C₀*l⁻¹*log (2/l) ≤ β →
    ∀ Λ : Region, ∀ v, dualVector .square v → ∀ x y,
      (2+distance .square x y)^(-C * sq v / β) ≤
        law Λ ν w β (position .square (.fixed Λ) v x y) := by
  obtain ⟨c,T,hc,hT,H⟩ := wrapped_compare
  obtain ⟨d,hd⟩ := buffer_exists hν
  have hd' : 0 < d := zero_lt_one.trans_le hd.1
  obtain ⟨C₀,h₀,hth⟩ := beta_threshold (c/(18*d)) (1/5400)
    (max (18*d*T) (2*Joint.siteThreshold)) (by positivity) (by norm_num)
  refine ⟨C₀,1024*(d+72),h₀,by positivity,?_⟩
  intro w₀ w hw l β ht Λ v hv x y
  obtain ⟨hb,hβ,he⟩ := hth l β (lt_min zero_lt_one hw.1) (min_le_left _ _) ht
  have hmin : l / 18 ≤ min 1 (w₀/18) :=
    le_min (by linarith [show l ≤ 1 from min_le_left _ _])
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hscale : l * β / (18*d) ≤ min 1 (w₀/18) * (β/d) := by
    rw [show l * β / (18*d) = l/18 * (β/d) by ring]
    exact mul_le_mul_of_nonneg_right hmin (by positivity)
  have htri : T ≤ min 1 (w₀/18) * (β/d) :=
    le_trans ((le_div_iff₀ (by positivity)).mpr (by
      linarith only [(le_max_left _ _).trans hβ])) hscale
  have hsite : Joint.siteThreshold ≤ β * (w₀/2) := by
    linarith only [(le_max_right _ _).trans hβ,
      mul_le_mul_of_nonneg_right (show l ≤ w₀ from min_le_right _ _) hb.le]
  have hex : 5400 * exp (-c * min 1 (w₀/18) * (β/d)) ≤ 1/β := by
    have hu : exp (-c * min 1 (w₀/18) * (β/d)) ≤ exp (-(c/(18*d))*l*β) := by
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hscale hc.le,
        show c * (l * β / (18*d)) = c/(18*d)*l*β by ring]
    rw [le_div_iff₀ hb]
    linarith only [he,mul_le_mul_of_nonneg_left hu hb.le]
  obtain ⟨p,hp⟩ := routes_exist x y
  obtain ⟨s,h,hsp,hs⟩ := path_split hp (faceMap v)
  have hcmp := H ν d hν hd w₀ w hw β hb htri hsite Λ s h _ (path_budget hv hsp hs)
  have hn := normalized Λ hν hw hb
  have hu := (fixed_data .square Λ).comparison (ρ := ρ Λ ν w β) (u := along p v)
    (density_measurable _ _ _ _ _ _ _ _) (hn.integrable 0 0)
    (density_invariant _ _ _ _) (density_even hw)
    (along_measurable Λ p v) (along_gauge _ _) (by
      intro z u
      simp only [along_split hsp,triSample_sub,Joint.obs_sub])
    (hn.mass_pos 0 0) (fun n z => by
      simpa only [Function.comp_def,along_split hsp] using hcmp n z)
  have hr : 0 ≤ distance .square x y := sqrt_nonneg _
  rw [rpow_def_of_pos (by positivity : 0 < 2 + distance .square x y)]
  refine le_trans ?_ (hu.trans_eq ?_)
  · have h₁ := mul_le_mul_of_nonneg_right hex (mul_nonneg (by norm_num : (0:ℝ) ≤ 72)
      (pathLoss_nonneg x y (faceMap v)))
    have h₂ := mul_le_mul_of_nonneg_left (hs (edges Λ)) (show 0 ≤ d/β by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (loss_bound x y v) (show 0 ≤ (d+72)/β by positivity)
    rw [exp_le_exp,show 1/(β/d) = d/β by field_simp,extensionCost]
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃]
  · change avg ν w β (fun z : FixedDraw Λ => cos (along p v z)) =
      avg ν w β (fun z : FixedDraw Λ => position .square (.fixed Λ) v x y (state z))
    simp_rw [position_along hp hv]

end Orientation.Ext.Square

import Orientation.General.Limit.Bounds
import Orientation.General.Distortion.Results

/-! Finite sets and a common set of constants for passage to the limit. -/
noncomputable section
open Real Finset MeasureTheory
namespace Orientation.Ext.Range
variable {g : Geometry} {K : Kernel} {Λ : Region} {w : Core} {β ε η : ℝ}

lemma ChargeMoment.mono (h : ChargeMoment g Λ K w β ε) (he : ε ≤ η) :
    ChargeMoment g Λ K w β η := by
  cases g
  · intro f M hm
    have hM : 0 ≤ M := by simpa using Square.budget_nonneg (hm 1)
    obtain ⟨hi,hu⟩ := (show TriMoment _ _ _ _ _ from h) f M hm
    exact ⟨hi,hu.trans (mul_le_mul_of_nonneg_right he hM)⟩
  · intro f u M hm
    have hM : 0 ≤ M := by simpa using Square.budget_nonneg (hm 1)
    have hs : 0 ≤ Square.siteCost Λ u := sum_nonneg fun _ _ => sq_nonneg' _
    obtain ⟨hi,hu⟩ := (show SquareMoment _ _ _ _ _ from h) f u M hm
    exact ⟨hi,hu.trans (mul_le_mul_of_nonneg_right he (add_nonneg hM hs))⟩

lemma star_property (g : Geometry) (Λ : Region) (x : T) :
    ∀ e ∈ unitStar g (.fixed Λ) x, observes g (.fixed Λ) e ∧ sq (R g e) = 1 := by
  rintro ⟨y,i⟩ he
  have h : i ∈ (if g = .tri then ({0,1,2} : Finset Dir) else {0,1}) := by
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp he
    rcases mem_insert.mp hh with h|h
    · exact (show j = i from (congrArg Prod.snd h).symm) ▸ hj
    · exact (show j = i from (congrArg Prod.snd (mem_singleton.mp h)).symm) ▸ hj
  cases g <;> fin_cases i <;> norm_num [dirs] at h
  all_goals norm_num [dirs,observes,R,vector,point,step,phys,cart,sq,dot,J,a,b]
    <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma orient_bound {D : ℝ} (hd : 0 < D) (hb : 0 < β)
    (hn : Normalized g (.fixed Λ) (.quadratic K) w β) (h : EdgeMoment g Λ K w β D) :
    OrientationBound g (.fixed Λ) (law g Λ K w β) (72*D) β := by
  apply orientation_of_moments hn hb hd.le
  intro x _
  refine ⟨Limit.rot_int hn x,?_⟩
  let A := unitStar g (.fixed Λ) x
  have hm := h.bound A (fun e he => (star_property g Λ x e he).1) (R g)
  have hz : (∑ e ∈ A, sq (R g e)) = (A.card : ℝ) := by
    rw [sum_congr rfl (fun e he => (star_property g Λ x e he).2),sum_const,nsmul_eq_mul,mul_one]
  rw [hz] at hm
  let u := fun s => (∑ e ∈ A, dot (R g e) (distortion g (.fixed Λ) s e)) ^ 2
  have he : (fun s => omega g (.fixed Λ) x s ^ 2) = fun s => u s / (A.card:ℝ)^2 :=
    funext fun _ => div_pow _ _ _
  rw [he]
  by_cases h₀ : A.card = 0
  · simpa [h₀,sample] using div_nonneg hd.le hb.le
  have ha : (1:ℝ) ≤ A.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀
  have ha' : 0 < (A.card:ℝ) := zero_lt_one.trans_le ha
  have hh : sample g (.fixed Λ) (.quadratic K) w β 0 (fun s => u s / (A.card:ℝ)^2) =
      sample g (.fixed Λ) (.quadratic K) w β 0 u / (A.card:ℝ)^2 := by
    unfold sample
    simp_rw [← mul_div_assoc,integral_div]
    ring
  rw [hh,div_le_iff₀ (by positivity)]
  exact hm.trans (mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg hd.le hb.le))

theorem finite (hk : stable g K) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ w₀ w, coreOK g w₀ w → let l := min 1 w₀
    ∀ β : ℝ, C₀*l⁻¹*log (2/l) ≤ β → let ε := C * exp (-c*l*β)
    432 ≤ C ∧ C < β ∧ Limit.Input g K w β C c ε (prefactor g K) ∧
      ∀ Λ : Region, Λ.Nonempty → Response g (.fixed Λ) (.quadratic K) w β C ε := by
  obtain ⟨T₁,D,hT₁,hD,hB⟩ := distortion_bounds hk
  obtain ⟨A,a,T,hA,ha,hT,hQ⟩ := moments hk
  obtain ⟨M,hM,hS⟩ := stress_bound hk
  let C := 1400 + 1300*M + 72*D + A
  let c := min a (upperRate g K)
  have hC : 1400 ≤ C := by unfold C; linarith
  have hC' : 0 < C := by linarith
  obtain ⟨T₂,hT₂,hb⟩ := beta_threshold a 1 (T+C) ha zero_lt_one
  refine ⟨max T₁ T₂,C,c,lt_max_of_lt_left hT₁,hC',lt_min ha (upperRate_pos _ _),?_⟩
  intro w₀ w hw l β ht ε
  have hl : 0 < l := lt_min zero_lt_one hw.1
  have hl' : l ≤ 1 := min_le_left _ _
  have hm : 0 ≤ log (2/l) := log_nonneg ((le_div_iff₀ hl).mpr (by linarith))
  have cut (t : ℝ) (h : t ≤ max T₁ T₂) : t*l⁻¹*log (2/l) ≤ β :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) hm).trans ht
  obtain ⟨hp,hu,_⟩ := hb l β hl hl' (cut _ (le_max_right _ _))
  have hbig : C < β := by linarith [mul_le_mul_of_nonneg_right hl' hp.le]
  have ht' : T ≤ min 1 w₀ * β := by change T ≤ l*β; linarith
  have he : 0 ≤ ε := by unfold ε; positivity
  have hq (Λ : Region) : ChargeMoment g Λ K w β ε := by
    apply (hQ _ _ hw _ hp ht' Λ).mono
    apply mul_le_mul (by unfold C; linarith) _ (exp_nonneg _) hC'.le
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) hl.le) hp.le)
  refine ⟨by linarith,hbig,⟨hp,hC',he,?_,hq⟩,?_⟩
  · intro Λ hΛ
    have hn := normalized Λ hk hw hp
    obtain ⟨hE,_,hL⟩ := hB _ _ hw β (cut _ (le_max_left _ _)) Λ
    have hDC : D ≤ C := by unfold C; linarith
    refine ⟨hn,(hE.mono hp.le hDC).bound,?_,(hq Λ).boundary he,?_,?_⟩
    · intro x y hx hy
      obtain ⟨he₁,he₂,he₃⟩ := orient_bound hD hp hn hE x y hx hy
      have hd := div_le_div_of_nonneg_right (show 72*D ≤ C by unfold C; linarith) hp.le
      exact ⟨he₁.trans hd,(sub_le_sub_left hd _).trans he₂,(sub_le_sub_left hd _).trans he₃⟩
    · intro I hi k hk' ξ
      obtain ⟨h₁,h₂,h₃⟩ := (hq Λ).spectrum he hΛ I hi k hk' ξ
      refine ⟨h₁,h₂,h₃.trans ?_⟩
      simp only [correction,add_zero]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC he) (sq_nonneg' k)) (sum_nonneg fun _ _ => sq_nonneg _)
    intro v hv hnv x y _ _ _ r hr
    refine ⟨le_trans (rpow_le_rpow_of_exponent_le (by linarith) ?_) (hL v hv x y),?_⟩
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (neg_le_neg hDC) (sq_nonneg' v)) hp.le
    intro δ hδ hc'
    apply (position_upper hk hn (by linarith) hv hnv hr hδ hc').trans
    apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
    exact rpow_le_rpow_of_exponent_le (by linarith) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg' v)) hp.le)
  · intro Λ hΛ F
    obtain ⟨hf,h₀,h₁⟩ := (hq Λ).response he (normalized Λ hk hw hp) hΛ hp hM hS F
    exact ⟨hf,h₀,h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 1300*M ≤ C by unfold C; linarith) hp.le) he)
      (sym_nonneg _))⟩

end Orientation.Ext.Range

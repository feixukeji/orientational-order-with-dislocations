import Orientation.General.Distortion.Sites
import Orientation.Temperature

/-! Charge-only comparisons at the reduced temperature and a bounded
spring functional together give a comparison at full inverse temperature.
The old face test, including any reciprocal shifts, is left unchanged. -/
noncomputable section
open Finset Real MeasureTheory
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region} {K : Kernel} {w : Core}
  {w₀ β C D α T M : ℝ} {u : FixedDraw g Λ → ℝ}

def Resolved (α D T : ℝ) (u : FixedDraw g Λ → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∃ (v : FixedDraw g Λ → ℝ) (L : ArrayAt g Λ →ₗ[ℝ] ℝ),
    (∀ X, L X ^ 2 ≤ M * springForm g Λ X) ∧
    (∀ p, u p = v p + L (array p)) ∧
    ∀ w' : Core, coreOK g 1 w' → ∀ b : ℝ, 0 < b → T ≤ b →
    ∀ N : ℕ, ∀ p : Fin N → FixedDraw g Λ,
      Joint.Compare (fun i j => density g (.fixed Λ) (referenceLaw g) w' b 0 0 0 (p i-p j))
        (v ∘ p) (D * exp (-α*b) * M)

structure Cold (C α D T w₀ β : ℝ) : Prop where
  pos : 0 < β
  reduced : T ≤ β * (rate C * min 1 w₀)
  decay : D * exp (-α * (β * (rate C * min 1 w₀))) ≤ 1 / β
  sites : 8 * Joint.siteThreshold ≤ min 1 w₀ * β
  small : β * exp (-(1/16) * min 1 w₀ * β) ≤ 1/3

lemma cold_threshold (hc : 0 < C) (ha : 0 < α) (hd : 0 < D) (T : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ w₀ β : ℝ, 0 < w₀ →
      C₀ * (min 1 w₀)⁻¹ * log (2 / min 1 w₀) ≤ β → Cold C α D T w₀ β := by
  have hr := rate_pos hc
  obtain ⟨C₀,h₀,H⟩ := beta_threshold (min (α*rate C) (1/16)) (min (1/D) (1/3))
    (max (T/rate C) (8*Joint.siteThreshold)) (by positivity) (by positivity)
  refine ⟨C₀,h₀,?_⟩
  intro w₀ β hw ht
  let l := min 1 w₀
  have hl : 0 < l := lt_min zero_lt_one hw
  obtain ⟨hb,hT,he⟩ := H l β hl (min_le_left _ _) ht
  have hu (a : ℝ) (h : min (α*rate C) (1/16) ≤ a) :
      β * exp (-a*l*β) ≤ min (1/D) (1/3) := by
    apply le_trans _ he
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg h) hl.le) hb.le)) hb.le
  refine ⟨hb,?_,?_,(le_max_right _ _).trans hT,(hu _ (min_le_right _ _)).trans (min_le_right _ _)⟩
  · have h := (div_le_iff₀ hr).mp ((le_max_left _ _).trans hT)
    change T ≤ β * (rate C * l)
    linarith only [h]
  · have h := (le_div_iff₀ hd).mp ((hu _ (min_le_left _ _)).trans (min_le_left _ _))
    rw [le_div_iff₀ hb,show -α * (β * (rate C * min 1 w₀)) = -(α*rate C)*l*β by unfold l; ring]
    linarith only [h]

lemma Resolved.compare (h : Resolved α D T u M) (hk : stable g K) (hs : SymbolBound g K C)
    (hc : 0 < C) (hw : coreOK g w₀ w) (ht : Cold C α D T w₀ β)
    (N : ℕ) (p : Fin N → FixedDraw g Λ) :
    Joint.Compare (fun i j => density g (.fixed Λ) (.quadratic K) w β 0 0 0 (p i-p j))
      (u ∘ p) ((1+2*C) * M / β) := by
  obtain ⟨hm,v,L,hL,hu,href⟩ := h
  let l := min 1 w₀
  let t := rate C * l
  have hl : 0 < l := lt_min zero_lt_one hw.1
  have hr : l ≤ w₀ := min_le_right _ _
  have hb := ht.pos
  obtain ⟨hp,hw',hr',he⟩ := scales hc hw.1
  have h₀ := href _ (reduced_ok hw hr hp hw') _ (mul_pos hb hp) ht.reduced N p
  obtain ⟨Y,f,hY,hf,hy⟩ := split_linear hk hs hc hm L hL
  have h₁ := compare_sites p Y h₀ hb hl ht.sites ht.small
  let Q := remainder g Λ K (l/2) t
  have hq (X : ArrayAt g Λ) : elasticForm g Λ K X / 2 ≤ Q X :=
    remainder_lower hk hs hp.le hr' he X
  have hnn (X : ArrayAt g Λ) : 0 ≤ Q X :=
    (div_nonneg (elasticForm_nn hk X) (by norm_num)).trans (hq X)
  have hshift (X : ArrayAt g Λ) : f X ^ 2 ≤ 2 * (C*M) * Q X := by
    linarith only [hf X,mul_le_mul_of_nonneg_left (hq X) (mul_nonneg hc.le hm)]
  have h₂ := quadratic_shift_nn h₁ hb Q hnn f (by positivity : 0 ≤ 2*(C*M))
    hshift (fun i => array (p i))
  have heq : u ∘ p = (fun i => (v ∘ p) i - siteWork Y (p i)) + (fun i => f (array (p i))) := by
    funext i
    simp only [Function.comp_apply,hu,hy,siteWork,Pi.add_apply]
    ring
  simp_rw [factor_split hw hr hp hw',array_sub]
  rw [heq]
  apply h₂.weaken
  have h₃ := mul_le_mul_of_nonneg_right ht.decay hm
  have h₄ := div_le_div_of_nonneg_right hY hb.le
  apply (add_le_add_left (add_le_add h₃ h₄) _).trans_eq
  field_simp
  ring

abbrev rangeSource (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :=
  density g (.fixed Λ) (.quadratic K) w β 0 0 0

abbrev rangeLaw (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :=
  sample g (.fixed Λ) (.quadratic K) w β 0

def rangeAvg (K : Kernel) (w : Core) (β : ℝ) (f : FixedDraw g Λ → ℝ) :=
  (∫ p, rangeSource g Λ K w β p * f p ∂measure g (.fixed Λ)) /
    mass g (.fixed Λ) (.quadratic K) w β 0 0 0

structure Observable (u : FixedDraw g Λ → ℝ) : Prop where
  meas : Measurable u
  inv : Invariant (gauge g Λ).range u
  sub : ∀ p q, u (p-q) = u p - u q

lemma Observable.scale (h : Observable u) (r : ℝ) : Observable (fun p => r * u p) :=
  ⟨measurable_const.mul h.meas,fun m hm p => congrArg (r * ·) (h.inv m hm p),
    fun p q => by rw [h.sub,mul_sub]⟩

theorem Resolved.cosine (h : Resolved α D T u M) (hk : stable g K) (hs : SymbolBound g K C)
    (hc : 0 < C) (hw : coreOK g w₀ w) (ht : Cold C α D T w₀ β) (hu : Observable u) :
    exp (-((1+2*C) * M / β)) ≤ rangeAvg K w β (fun p => cos (u p)) := by
  have hn := normalized Λ hk hw ht.pos
  exact (fixed_data g Λ).comparison (ρ := rangeSource g Λ K w β)
    (density_measurable _ _ _ _ _ _ _ _) (hn.integrable 0 0)
    (invariant _ _ _) (even hw _ _) hu.meas hu.inv hu.sub (hn.mass_pos 0 0)
    (h.compare hk hs hc hw ht)

theorem resolved_moment (hk : stable g K) (hs : SymbolBound g K C)
    (hc : 0 < C) (hw : coreOK g w₀ w) (ht : Cold C α D T w₀ β) (hu : Observable u)
    (hm : 0 ≤ M) (h : ∀ r : ℝ, Resolved α D T (fun p => r * u p) (r^2 * M)) :
    Integrable (fun p => rangeSource g Λ K w β p * u p ^ 2) (measure g (.fixed Λ)) ∧
      rangeAvg K w β (fun p => u p ^ 2) ≤ 2 * ((1+2*C) * M / β) := by
  have hn := normalized Λ hk hw ht.pos
  have hb := ht.pos
  apply Ext.variance_of_cosine (μ := measure g (.fixed Λ)) (ρ := rangeSource g Λ K w β)
    (u := u) (M := (1+2*C) * M / β) (density_measurable _ _ _ _ _ _ _ _)
    (hn.integrable 0 0) (density_nn _ _ _ _ _ _ _ _) (hn.mass_pos 0 0) hu.meas (by positivity)
  intro r
  apply le_trans _ ((h r).cosine hk hs hc hw ht (hu.scale r))
  exact le_of_eq (congrArg exp (by ring))

end Orientation.Ext.Range

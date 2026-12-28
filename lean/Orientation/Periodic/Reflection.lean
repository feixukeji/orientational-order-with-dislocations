import Orientation.Periodic.Integral

/-! Negation exchanges two fundamental domains. Thus the mean affine
work vanishes even for a half-open, non-centred winding interval. -/
noncomputable section
open MeasureTheory Real
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {ν : Dir → ℝ} {w : Core} {w₀ β : ℝ}

private lemma ambient_neg (g : Geometry) (n : ℕ) :
    MeasurePreserving Neg.neg (ambient g n) (ambient g n) := by
  have hv : MeasurePreserving Neg.neg (volume : Measure V) volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  let _ : (volume : Measure V).IsNegInvariant := ⟨hv.map_eq⟩
  exact (Measure.measurePreserving_neg (Measure.count : Measure (Slips g (.periodic n)))).prod
    (Measure.measurePreserving_neg (volume : Measure (Displacements n)))

private lemma neg_fundamental (g : Geometry) (hn : 0 < n) :
    IsAddFundamentalDomain (gauge g n) (Neg.neg ⁻¹' domain g n) (ambient g n) := by
  have hm : MeasurableSet (domain g n) :=
    (MeasurableSet.univ.prod (cell_measurable _)).inter (window_measurable g _)
  apply IsAddFundamentalDomain.mk' ((hm.preimage (ambient_neg g n).measurable).nullMeasurableSet)
  intro p
  obtain ⟨q,⟨hq,hw,he⟩,hu⟩ := window_unique hn (-p)
  refine ⟨⟨-(q- -p),(gauge g n).neg_mem ((orbit_iff hn _ _).mpr he)⟩,?_,?_⟩
  · change -(-(q- -p)+p) ∈ domain g n
    rw [show -(-(q- -p)+p) = q by abel]
    exact ⟨⟨trivial,hq⟩,hw⟩
  · rintro ⟨v,hv⟩ h
    change -(v+p) ∈ domain g n at h
    have hh : Equivalent (-p) (-(v+p)) := by
      rw [neg_add]
      exact proj_gauge hn ((gauge g n).neg_mem hv) _
    have heq := hu (-(v+p)) ⟨h.1.2,h.2,hh⟩
    apply Subtype.ext
    change v = -(q- -p)
    rw [← heq]
    abel

theorem reflection (hn : 0 < n) (f : Sample g n → ℝ) (hf : Invariant (gauge g n) f) :
    (∫ p, f (-p) ∂measure g (.periodic n)) = ∫ p, f p ∂measure g (.periodic n) := by
  let _ := gauge_countable g hn
  let _ : MeasurableNeg (Sample g n) := ⟨(ambient_neg g n).measurable⟩
  have hi (m : gauge g n) (p : Sample g n) : f (m +ᵥ p) = f p := hf _ m.property p
  have h := (ambient_neg g n).setIntegral_preimage_emb measurableEmbedding_neg
    (fun p => f (-p)) (domain g n)
  simp only [neg_neg] at h
  rw [restrict_domain]
  exact h.symm.trans ((neg_fundamental g hn).setIntegral_eq (fundamental g hn) hi)

theorem odd_mean (hn : 0 < n) (hw : coreOK g w₀ w) {u : Sample g n → ℝ}
    (hu : Invariant (gauge g n) u) (ho : ∀ p, u (-p) = -u p) :
    avg g n ν w β u = 0 := by
  have hi : Invariant (gauge g n) (fun p => ρ g n ν w β p * u p) := by
    intro v hv p
    dsimp only
    rw [hu v hv,show ρ g n ν w β (v+p) = ρ g n ν w β p from
      density_invariant hn g ν w β 0 0 v hv p]
  have he := reflection hn _ hi
  simp only [density_even hw,ho,mul_neg,integral_neg] at he
  unfold avg
  rw [show (∫ p, ρ g n ν w β p * u p ∂measure g (.periodic n)) = 0 by linarith,zero_div]

abbrev drawWork (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (F : Strain) (p : Sample g n) :=
  work g (.periodic n) (springs g ν) F (proj g n p)

lemma work_invariant (g : Geometry) (hn : 0 < n) (ν : Dir → ℝ) (F : Strain) :
    Invariant (gauge g n) (drawWork g n ν F) := by
  intro v hv p
  simp only [drawWork,springs,work]
  apply Finset.sum_congr rfl
  intro e he
  rw [show proj g n (v+p) e = proj g n p e from
    (proj_gauge hn hv p _ _ (Finset.mem_product.mp he).2).symm]

lemma work_sub (ν : Dir → ℝ) (F : Strain) (p q : Sample g n) :
    drawWork g n ν F (p-q) = drawWork g n ν F p - drawWork g n ν F q := by
  simp only [drawWork,springs,work,proj_sub,Pi.sub_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp [projection,dot]
  ring

theorem mean_work_zero (hn : 0 < n) (hw : coreOK g w₀ w) (ν : Dir → ℝ) (β : ℝ)
    (F : Strain) :
    sample g (.periodic n) (springs g ν) w β 0 (strainWork g (.periodic n) (springs g ν) F) = 0 := by
  apply odd_mean hn hw (ν := ν) (β := β) (work_invariant g hn ν F)
  intro p
  have h0 := work_sub ν F p p
  rw [sub_self,sub_self] at h0
  simpa only [zero_sub,h0] using work_sub ν F 0 p

theorem hessian_second_moment (hn : 4 ≤ n) (hν : springOK g ν) (hw : coreOK g w₀ w)
    (hb : 0 < β) (F : Strain) :
    let D := Domain.periodic n
    let L := springs g ν
    let f := freeEnergy g D L w β F
    let gap := bareTotal g D L F / (n:ℝ)^2 - deriv (deriv f) 0
    let E := sample g D L w β 0
    let W := strainWork g D L F
    ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap = β / (n:ℝ)^2 * E (fun s => W s ^ 2) := by
  simpa only [mean_work_zero (by omega : 0 < n) hw ν β F,zero_pow (by decide : 2 ≠ 0),sub_zero]
    using hessian hn hν hw hb F

/-- A finite matrix comparison for constant stress suffices for the uniform
response bound. The budget here is half the desired second moment. -/
theorem response_of_comparison (hn : 4 ≤ n) (hν : springOK g ν) (hw : coreOK g w₀ w)
    (hb : 0 < β) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hc : ∀ F t, ∀ N : ℕ, ∀ x : Fin N → Sample g n,
      Joint.Compare (fun i j => ρ g n ν w β (x i-x j))
        (fun i => t * drawWork g n ν F (x i))
        (C * (n:ℝ)^2 * ε * symSq F / 2 * t^2)) :
    Response g (.periodic n) (springs g ν) w β C ε := by
  have hn' : 0 < n := by omega
  apply Ext.response_of_work (normalized hn hν hw hb) hb (pow_pos hn' _)
  intro F
  have hm : Measurable (drawWork g n ν F) := by
    apply measurable_from_prod_countable_right
    intro m
    exact (work_cont g (.periodic n) (springs g ν) F
      (X := fun z => proj g n (m,z)) (distortion_cont g (.periodic n) 0 m)).measurable
  have hs := Orientation.sym_nonneg F
  have h := (second_moment hn' hν hw hb hm (work_invariant g hn' ν F)
    (work_sub ν F) (r := C * (n:ℝ)^2 * ε * symSq F / 2) (by positivity) (hc F)).2
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  simp only [size,Nat.cast_pow]
  exact h

end Orientation.Ext.Periodic

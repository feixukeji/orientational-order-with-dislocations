import Orientation.Periodic.Response.Tails

/-! Response from modular phases under the original Gibbs law. The only
probabilistic input is the cosine estimate for three fixed dual stresses;
the compensating exponential tilts integrate to one by translation. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {ν : Dir → ℝ} {w : Core} {w₀ β ε : ℝ}

def stressPhase (g : Geometry) (n : ℕ) (G : Dir → V) (p : Sample g n) :=
  constantTest g n G (proj g n p)

def stressCost (g : Geometry) (G : Dir → V) := 1 + ∑ i ∈ dirs g, sq (G i)

def CosineBound (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (w : Core) (β ε : ℝ) : Prop :=
  ∀ G : Dir → V, DualStress g ν G →
    1 - avg g n ν w β (fun p => cos (stressPhase g n G p)) ≤ ε * stressCost g G

def BasisCosines (hν : springOK g ν) (n : ℕ) (w : Core) (β ε : ℝ) : Prop :=
  ∀ j : Fin 3, 1 - avg g n ν w β (fun p => cos (stressPhase g n (dualStress hν j) p)) ≤ ε

def basisCost (hν : springOK g ν) := ∑ j, stressCost g (dualStress hν j)

lemma stressCost_pos (g : Geometry) (G : Dir → V) : 0 < stressCost g G :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => sq_nonneg' _)

lemma basisCost_pos (hν : springOK g ν) : 0 < basisCost hν :=
  sum_pos (fun _ _ => stressCost_pos _ _) univ_nonempty

lemma CosineBound.basis (hc : CosineBound g n ν w β ε) (hν : springOK g ν) (he : 0 ≤ ε) :
    BasisCosines hν n w β (ε * basisCost hν) := by
  intro j
  apply (hc _ (dualStress_ok hν j)).trans
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => stressCost g (dualStress hν i))
    (fun _ _ => (stressCost_pos _ _).le) (mem_univ j)) he

lemma stressPhase_measurable (g : Geometry) (n : ℕ) (G : Dir → V) :
    Measurable (stressPhase g n G) := by
  unfold stressPhase constantTest
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun e _ => ?_)
  have h := measurable_proj g n e
  exact (measurable_const.mul h.fst).add (measurable_const.mul h.snd)

private lemma cosine_int (h : Normalized g (.periodic n) (springs g ν) w β) (G : Dir → V) :
    Integrable (fun p => ρ g n ν w β p * cos (stressPhase g n G p))
      (measure g (.periodic n)) := by
  refine (h.integrable 0 0).norm.mono'
    ((density_measurable _ _ _ _ _ _ _ _).mul (stressPhase_measurable g n G).cos).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

private lemma loss_integral (hν : springOK g ν)
    (h : Normalized g (.periodic n) (springs g ν) w β) (hc : BasisCosines hν n w β ε) :
    let f := fun p : Sample g n => ρ g n ν w β p * phaseLoss (responsePoint hν p)
    Integrable f (measure g (.periodic n)) ∧
      (∫ p, f p ∂measure g (.periodic n)) ≤ 3*ε * mass g (.periodic n) (springs g ν) w β 0 0 0 := by
  let Z := mass g (.periodic n) (springs g ν) w β 0 0 0
  let μ := measure g (.periodic n)
  let d := ρ g n ν w β
  let C := fun j p => d p * cos (stressPhase g n (dualStress hν j) p)
  have hi (j) : Integrable (C j) μ := cosine_int h _
  have hd : Integrable d μ := h.integrable 0 0
  have he (p) : d p * phaseLoss (responsePoint hν p) = ∑ j, (d p - C j p) := by
    simp only [phaseLoss,mul_sum,C,stressPhase,dual_test,mul_sub,mul_one]
  have hh (j) : (∫ p, d p - C j p ∂μ) ≤ ε*Z := by
    rw [integral_sub hd (hi j)]
    have hz : 0 < Z := h.mass_pos _ _
    have hj : 1 - (∫ p, C j p ∂μ) / Z ≤ ε := hc j
    have hu := (le_div_iff₀ hz).mp (show 1-ε ≤ (∫ p, C j p ∂μ) / Z by linarith)
    change Z - _ ≤ _
    linarith
  change Integrable (fun p => d p * _) μ ∧ (∫ p, d p * _ ∂μ) ≤ 3*ε*Z
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hd.sub (hi i)),?_⟩
  rw [integral_finsetSum]
  case hf => exact fun i _ => hd.sub (hi i)
  apply (sum_le_sum (s := univ) fun j _ => hh j).trans_eq
  simp [mul_assoc]

private lemma tilt_integral (hν : springOK g ν) (hn : 0 < n)
    (h : Normalized g (.periodic n) (springs g ν) w β) (S : Finset Indices) :
    let f := fun p : Sample g n => ρ g n ν w β p *
      ∑ m ∈ S, exp (β * gain g ν m (responsePoint hν p))
    Integrable f (measure g (.periodic n)) ∧ (∫ p, f p ∂measure g (.periodic n)) =
      S.card * mass g (.periodic n) (springs g ν) w β 0 0 0 := by
  dsimp only
  simp_rw [mul_sum]
  refine ⟨integrable_finsetSum _ (fun m _ => (winding_mgf hν hn h m).1),?_⟩
  rw [integral_finsetSum _ (fun m _ => (winding_mgf hν hn h m).1)]
  simp only [(winding_mgf hν hn h _).2,sum_const,nsmul_eq_mul]

private lemma integrate_work (hν : springOK g ν) (hn : 0 < n)
    (h : Normalized g (.periodic n) (springs g ν) w β) (hc : BasisCosines hν n w β ε)
    {A c : ℝ} (ha : 0 < A) (S : Finset Indices)
    (ht : ∀ x, gram g ν x x ≤ A *
      (phaseLoss x + exp (-c*β) * ∑ m ∈ S, exp (β * gain g ν m x))) (F : Strain) :
    avg g n ν w β (fun p => drawWork g n ν F p ^ 2) ≤
      ((n:ℝ)^2 * (bareBound g ν * symSq F) * A) * (3*ε + exp (-c*β) * S.card) := by
  let B := (n:ℝ)^2 * (bareBound g ν * symSq F) * A
  have hb := bareBound_pos hν
  have hs := sym_nonneg F
  have hB : 0 ≤ B := by unfold B; positivity
  let μ := measure g (.periodic n)
  let Z := mass g (.periodic n) (springs g ν) w β 0 0 0
  let d := ρ g n ν w β
  let L := fun p => d p * phaseLoss (responsePoint hν p)
  let T := fun p => d p * ∑ m ∈ S, exp (β * gain g ν m (responsePoint hν p))
  obtain ⟨hi,hl⟩ := loss_integral hν h hc
  obtain ⟨hj,hj'⟩ := tilt_integral hν hn h S
  have hh (p : Sample g n) : d p * drawWork g n ν F p ^ 2 ≤ B * (L p + exp (-c*β) * T p) := by
    have hd : 0 ≤ d p := density_nn _ _ _ _ _ _ _ _ _
    apply (mul_le_mul_of_nonneg_left (response_work hν hn F p) hd).trans
    have hh := mul_le_mul_of_nonneg_left (ht (responsePoint hν p))
      (show 0 ≤ d p * (n:ℝ)^2 * (bareBound g ν * symSq F) by positivity)
    unfold B L T
    linarith only [hh]
  rw [avg,div_le_iff₀ (h.mass_pos _ _)]
  have hi' : Integrable (fun p => B * (L p + exp (-c*β) * T p)) μ :=
    (hi.add (hj.const_mul _)).const_mul _
  apply (integral_mono_of_nonneg (.of_forall fun _ =>
    mul_nonneg (density_nn _ _ _ _ _ _ _ _ _) (sq_nonneg _)) hi' (.of_forall hh)).trans
  rw [integral_const_mul,integral_add hi (hj.const_mul _),integral_const_mul]
  change B * ((∫ p, L p ∂μ) + exp _ * (∫ p, T p ∂μ)) ≤ B * _ * Z
  have hu : (∫ p, L p ∂μ) ≤ 3*ε * Z := hl
  have hv : (∫ p, T p ∂μ) = S.card * Z := hj'
  rw [hv,mul_assoc B]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu]) hB

/-- Three fixed stresses suffice. Constants are chosen before the size,
the core, the inverse temperature, and the cosine error. -/
theorem response_of_basis (hν : springOK g ν) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {n : ℕ}, 4 ≤ n → ∀ {w₀ : ℝ} {w : Core}, coreOK g w₀ w →
      ∀ {β ε : ℝ}, 1 ≤ β → 0 ≤ ε → BasisCosines hν n w β ε →
      Response g (.periodic n) (springs g ν) w β C (ε + exp (-c*β)) := by
  obtain ⟨A,c,ha,hc,S,ht⟩ := finite_tilt_bound hν
  have hB := bareBound_pos hν
  refine ⟨bareBound g ν * A * (3+S.card),c,by positivity,hc,?_⟩
  intro n hn w₀ w hw β ε hb he h
  have hp : 0 < β := by linarith
  have hn' : 0 < n := by omega
  have hnorm := normalized hn hν hw hp
  apply Ext.response_of_work hnorm hp (pow_pos hn' _)
  intro F
  apply (integrate_work hν hn' hnorm h ha S (ht β hb) F).trans
  simp only [size,Nat.cast_pow]
  have hs := sym_nonneg F
  have hh : 3*ε + exp (-c*β)*S.card ≤ (3+(S.card:ℝ)) * (ε + exp (-c*β)) := by
    nlinarith [exp_pos (-c*β),mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) he]
  exact (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ (n:ℝ)^2 * (bareBound g ν * symSq F) * A)).trans_eq (by ring)

theorem response_of_cosine (hν : springOK g ν) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {n : ℕ}, 4 ≤ n → ∀ {w₀ : ℝ} {w : Core}, coreOK g w₀ w →
      ∀ {β ε : ℝ}, 1 ≤ β → 0 ≤ ε → CosineBound g n ν w β ε →
      Response g (.periodic n) (springs g ν) w β C (ε + exp (-c*β)) := by
  obtain ⟨A,c,ha,hc,ht⟩ := response_of_basis hν
  have hs := basisCost_pos hν
  refine ⟨A*(1+basisCost hν),c,by positivity,hc,?_⟩
  intro n hn w₀ w hw β ε hb he h F
  obtain ⟨hd,hp,hu⟩ := ht hn hw hb (by positivity : 0 ≤ ε*basisCost hν) (h.basis hν he) F
  refine ⟨hd,hp,hu.trans ?_⟩
  have := sym_nonneg F
  have hβ : 0 < β := by linarith
  have hh : ε*basisCost hν + exp (-c*β) ≤ (1+basisCost hν) * (ε + exp (-c*β)) := by
    nlinarith [mul_pos hs (exp_pos (-c*β))]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A*β*symSq F)]

end Orientation.Ext.Periodic

import Orientation.Infinite.BlendLimit

/-! Fourier coefficients and matrix inequalities survive tail averages.
Entrywise convergence on a common set allows every polarization there. -/
noncomputable section
open MeasureTheory Filter Topology Real
namespace Orientation.Infinite

variable {F G : ℕ → Spectral} {R : Spectral} {M : ℝ} {n : ℕ}

lemma Blend.int (h : Blend F n R) (hc : ∀ n i j, Continuous fun θ => F n θ i j)
    (hb : ∀ n θ i j, ‖F n θ i j‖ ≤ M) (x : T) (i j : Channel) :
    Integrable (fun θ => star (chi θ x) * R θ i j) (volume.restrict bz) := by
  have hm := (chi_cont x).star.mul (h.cont hc i j)
  exact .of_bound hm.measurable.aestronglyMeasurable M
    (.of_forall fun θ => by simpa using h.bound hb θ i j)

lemma Blend.coeff_close (h : Blend F n R) (hc : ∀ n i j, Continuous fun θ => F n θ i j)
    (hb : ∀ n θ i j, ‖F n θ i j‖ ≤ M) (x : T) (i j : Channel)
    {c : ℂ} {δ : ℝ} (hd : ∀ m ≥ n, dist (coeff x (fun θ => F m θ i j)) c < δ) :
    dist (coeff x (fun θ => R θ i j)) c < δ := by
  induction h with
  | base m hm => exact hd m hm
  | @half R S hR hS a b =>
    let u := coeff x (fun θ => R θ i j)
    let v := coeff x (fun θ => S θ i j)
    have he : coeff x (fun θ => halfSpec R S θ i j) = (u+v)/2 := by
      simp only [u,v,coeff,halfSpec,Matrix.of_apply,← mul_div_assoc,mul_add]
      rw [integral_div,integral_add (hR.int hc hb x i j) (hS.int hc hb x i j)]
      ring
    change dist u c < δ at a
    change dist v c < δ at b
    rw [he,dist_eq_norm,show (u+v)/2-c = ((u-c)+(v-c))/2 by ring,norm_div,Complex.norm_ofNat]
    rw [dist_eq_norm] at a b
    linarith [norm_add_le (u-c) (v-c)]

lemma coeff_pass (hc : ∀ n i j, Continuous fun θ => F n θ i j)
    (hb : ∀ n θ i j, ‖F n θ i j‖ ≤ M) (hG : ∀ n, Blend F n (G n))
    (h : ∀ᵐ θ ∂(volume : Measure V), ConvergesAt G R θ)
    (x : T) (i j : Channel) {z : ℂ}
    (hz : Tendsto (fun n => coeff x (fun θ => F n θ i j)) atTop (𝓝 z)) :
    IntegrableOn (fun θ => R θ i j) bz ∧ z = coeff x (fun θ => R θ i j) := by
  have ha : ∀ᵐ θ ∂(volume.restrict bz), Tendsto (fun n => G n θ i j) atTop (𝓝 (R θ i j)) :=
    (ae_restrict_of_ae h).mono fun θ hθ => hθ i j
  constructor
  · exact Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((hG n).cont hc i j).measurable.aestronglyMeasurable) ha) M
      (ha.mono fun θ ht => le_of_tendsto ht.norm (.of_forall fun n => (hG n).bound hb θ i j))
  have h₁ : Tendsto (fun n => coeff x (fun θ => G n θ i j)) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨m,hm⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hz δ hδ)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (hG n).coeff_close hc hb x i j (fun k hk => hm _ (hn.trans hk))
  apply tendsto_nhds_unique h₁
  unfold coeff
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => ((hG n).int hc hb x i j).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => .of_forall fun θ => by simpa using (hG n).bound hb θ i j
  · exact ha.mono fun θ ht => ht.const_mul _

def form (F : Spectral) (k : V) (ξ : Pol) :=
  ∑ i, ∑ j, star (ξ i) * netSpectrum F k i j * ξ j

lemma form_half (R S : Spectral) (k : V) (ξ : Pol) :
    form (halfSpec R S) k ξ = (form R k ξ + form S k ξ)/2 := by
  simp only [form,netSpectrum,Matrix.of_apply,halfSpec,← mul_div_assoc,div_mul_eq_mul_div,
    mul_add,add_mul,Finset.sum_add_distrib,← Finset.sum_div]

lemma Blend.matrix (h : Blend F n R) {k : V} {r : ℝ}
    (hF : ∀ m ≥ n, MatrixBound (netSpectrum (F m) k) r) :
    MatrixBound (netSpectrum R k) r := by
  induction h with
  | base m hm => exact hF m hm
  | @half R S _ _ a b =>
    intro ξ
    change (form _ _ _).im = 0 ∧ 0 ≤ (form _ _ _).re ∧ (form _ _ _).re ≤ _
    have ha := a ξ
    have hb := b ξ
    change (form R k ξ).im = 0 ∧ 0 ≤ (form R k ξ).re ∧ (form R k ξ).re ≤ _ at ha
    change (form S k ξ).im = 0 ∧ 0 ≤ (form S k ξ).re ∧ (form S k ξ).re ≤ _ at hb
    rw [form_half]
    simp only [Complex.div_ofNat_re,Complex.div_ofNat_im,
      Complex.add_re,Complex.add_im]
    constructor
    · linarith
    constructor <;> linarith

lemma form_tendsto {k : V} (h : ConvergesAt G R (freq k)) (ξ : Pol) :
    Tendsto (fun n => form (G n) k ξ) atTop (𝓝 (form R k ξ)) := by
  simp only [form,netSpectrum,Matrix.of_apply]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  apply Tendsto.mul_const
  apply Tendsto.const_mul
  exact tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun m _ =>
    (h _ _).const_mul _

lemma matrix_pass (hG : ∀ n, Blend F n (G n)) {k : V} (h : ConvergesAt G R (freq k))
    {r : ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 r))
    (hm : ∀ n, MatrixBound (netSpectrum (F n) k) (b n)) :
    MatrixBound (netSpectrum R k) r := by
  intro ξ
  let S := ∑ i, ‖ξ i‖^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have H (t : ℝ) (ht : r < t) :
      ∀ᶠ n in atTop, (form (G n) k ξ).im = 0 ∧ 0 ≤ (form (G n) k ξ).re ∧
        (form (G n) k ξ).re ≤ t*S := by
    obtain ⟨m,h₀⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds ht))
    filter_upwards [eventually_ge_atTop m] with n hn
    apply (hG n).matrix (r := t) (k := k) _ ξ
    intro j hj ζ
    have hh := hm j ζ
    exact ⟨hh.1,hh.2.1,hh.2.2.trans (mul_le_mul_of_nonneg_right
      (h₀ j (hn.trans hj)).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  have he := H (r+1) (by linarith)
  have ht := form_tendsto h ξ
  have hr := (Complex.continuous_re.tendsto _).comp ht
  refine ⟨tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp ht).congr'
    (he.mono fun _ h => h.1)) tendsto_const_nhds,ge_of_tendsto hr (he.mono fun _ h => h.2.1),?_⟩
  exact ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi r) tendsto_id).mul_const S)
    (eventually_mem_nhdsWithin.mono fun t h => le_of_tendsto hr ((H t h).mono fun _ a => a.2.2))


theorem spectrum_of_raw (μ : Measure State) {L ε : ℝ}
    (hB : ∃ M, ∀ n θ i j, ‖raw μ (n+1) θ i j‖ ≤ M)
    (hS : ∀ k, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (L*ε*sq k)) ∧
      ∀ n, MatrixBound (netSpectrum (raw μ (n+1)) k) (b n)) :
    InfiniteSpectrum μ L ε := by
  let A := fun n => raw μ (n+1)
  have hc : ∀ n i j, Continuous fun θ => A n θ i j := fun n => raw_cont μ (n+1)
  obtain ⟨M,hM⟩ := hB
  obtain ⟨G,R,hG,hθ,hk,hp⟩ := blend_limit A hc hM (fun n => raw_period μ (n+1))
  have hi (x : T) (i j : Channel) := coeff_pass hc hM hG hθ x i j
    ((raw_coeff_lim μ x i j).comp (tendsto_add_atTop_nat 1))
  refine ⟨R,fun i j => (hi 0 i j).1,hp,?_,?_⟩
  · intro x i j
    simpa only [coeff,chi,phase_neg,← Complex.ofReal_mul,integral_complex_ofReal,cov] using (hi x i j).2
  · filter_upwards [hk] with k h
    obtain ⟨b,hb,hm⟩ := hS k
    exact matrix_pass hG h hb hm

end Orientation.Infinite

import Orientation.Square.Fourier.Selection

/-! Simultaneous passage to the limit for the four physical contractions. -/
noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
open Orientation.Infinite (chi chi_cont phase_neg)
namespace Orientation.Ext.Square.Fourier

variable {F G : ℕ → Spectrum} {R : Spectrum} {M : ℝ} {n : ℕ}

lemma Blend.int (h : Blend F n R) (hc : ∀ n i j, Continuous fun θ => F n θ i j)
    (hb : ∀ n θ i j, ‖F n θ i j‖ ≤ M) (x : T) (i j : Component) :
    Integrable (fun θ => star (chi θ x) * R θ i j) (volume.restrict bz) := by
  have hm := (chi_cont x).star.mul (h.cont hc i j)
  exact .of_bound hm.measurable.aestronglyMeasurable M
    (.of_forall fun θ => by simpa using h.bound hb θ i j)

lemma Blend.coeff_close (h : Blend F n R) (hc : ∀ n i j, Continuous fun θ => F n θ i j)
    (hb : ∀ n θ i j, ‖F n θ i j‖ ≤ M) (x : T) (i j : Component)
    {c : ℂ} {δ : ℝ} (hd : ∀ m ≥ n, dist (Orientation.Infinite.coeff x (fun θ => F m θ i j)) c < δ) :
    dist (Orientation.Infinite.coeff x (fun θ => R θ i j)) c < δ := by
  induction h with
  | base m hm => exact hd m hm
  | @half R S hR hS a b =>
    let u := Orientation.Infinite.coeff x (fun θ => R θ i j)
    let v := Orientation.Infinite.coeff x (fun θ => S θ i j)
    have he : Orientation.Infinite.coeff x (fun θ => halfSpec R S θ i j) = (u+v)/2 := by
      simp only [u,v,Orientation.Infinite.coeff,halfSpec,Matrix.of_apply,← mul_div_assoc,mul_add]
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
    (x : T) (i j : Component) {z : ℂ}
    (hz : Tendsto (fun n => Orientation.Infinite.coeff x (fun θ => F n θ i j)) atTop (𝓝 z)) :
    IntegrableOn (fun θ => R θ i j) bz ∧ z = Orientation.Infinite.coeff x (fun θ => R θ i j) := by
  have ha : ∀ᵐ θ ∂(volume.restrict bz), Tendsto (fun n => G n θ i j) atTop (𝓝 (R θ i j)) :=
    (ae_restrict_of_ae h).mono fun θ hθ => hθ i j
  constructor
  · exact Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((hG n).cont hc i j).measurable.aestronglyMeasurable) ha) M
      (ha.mono fun θ ht => le_of_tendsto ht.norm (.of_forall fun n => (hG n).bound hb θ i j))
  have h₁ : Tendsto (fun n => Orientation.Infinite.coeff x (fun θ => G n θ i j)) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨m,hm⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hz δ hδ)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (hG n).coeff_close hc hb x i j (fun k hk => hm _ (hn.trans hk))
  apply tendsto_nhds_unique h₁
  unfold Orientation.Infinite.coeff
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => ((hG n).int hc hb x i j).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => .of_forall fun θ => by simpa using (hG n).bound hb θ i j
  · exact ha.mono fun θ ht => ht.const_mul _

def form (I : Finset Slot) (F : Spectrum) (k : V) (ξ : Pol) :=
  ∑ i, ∑ j, star (ξ i) * net .square I F k i j * ξ j

variable {I : Finset Slot}

lemma form_half (R S : Spectrum) (k : V) (ξ : Pol) :
    form I (halfSpec R S) k ξ = (form I R k ξ + form I S k ξ)/2 := by
  simp only [form,net,Matrix.of_apply,halfSpec,← mul_div_assoc,div_mul_eq_mul_div,
    mul_add,add_mul,Finset.sum_add_distrib,← Finset.sum_div]

lemma Blend.matrix (h : Blend F n R) {k : V} {r : ℝ}
    (hF : ∀ m ≥ n, MatrixBound (net .square I (F m) k) r) :
    MatrixBound (net .square I R k) r := by
  induction h with
  | base m hm => exact hF m hm
  | @half R S _ _ a b =>
    intro ξ
    change (form I _ _ _).im = 0 ∧ 0 ≤ (form I _ _ _).re ∧ (form I _ _ _).re ≤ _
    have ha := a ξ
    have hb := b ξ
    change (form I R k ξ).im = 0 ∧ 0 ≤ (form I R k ξ).re ∧ (form I R k ξ).re ≤ _ at ha
    change (form I S k ξ).im = 0 ∧ 0 ≤ (form I S k ξ).re ∧ (form I S k ξ).re ≤ _ at hb
    rw [form_half]
    simp only [Complex.div_ofNat_re,Complex.div_ofNat_im,
      Complex.add_re,Complex.add_im]
    constructor
    · linarith
    constructor <;> linarith

lemma frequency_eq (k : V) : frequency .square k = k := by
  ext <;> simp [frequency,dot,point,phys,a,b]

lemma form_tendsto {k : V} (h : ConvergesAt G R k) (ξ : Pol) :
    Tendsto (fun n => form I (G n) k ξ) atTop (𝓝 (form I R k ξ)) := by
  simp only [form,net,Matrix.of_apply,frequency_eq]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  apply Tendsto.mul_const
  apply Tendsto.const_mul
  exact tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun m _ =>
    (h _ _).const_mul _

lemma matrix_pass (hG : ∀ n, Blend F n (G n)) {k : V} (h : ConvergesAt G R k)
    {r : ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 r))
    (hm : ∀ n, MatrixBound (net .square I (F n) k) (b n)) :
    MatrixBound (net .square I R k) r := by
  intro ξ
  let S := ∑ i, ‖ξ i‖^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have H (t : ℝ) (ht : r < t) :
      ∀ᶠ n in atTop, (form I (G n) k ξ).im = 0 ∧ 0 ≤ (form I (G n) k ξ).re ∧
        (form I (G n) k ξ).re ≤ t*S := by
    obtain ⟨m,h₀⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds ht))
    filter_upwards [eventually_ge_atTop m] with n hn
    apply (hG n).matrix (I := I) (r := t) (k := k) _ ξ
    intro j hj ζ
    have hh := hm j ζ
    exact ⟨hh.1,hh.2.1,hh.2.2.trans (mul_le_mul_of_nonneg_right
      (h₀ j (hn.trans hj)).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  have he := H (r+1) (by linarith)
  have ht := form_tendsto (I := I) h ξ
  have hr := (Complex.continuous_re.tendsto _).comp ht
  refine ⟨tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp ht).congr'
    (he.mono fun _ h => h.1)) tendsto_const_nhds,ge_of_tendsto hr (he.mono fun _ h => h.2.1),?_⟩
  exact ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi r) tendsto_id).mul_const S)
    (eventually_mem_nhdsWithin.mono fun t h => le_of_tendsto hr ((H t h).mono fun _ a => a.2.2))

theorem spectrum_of_poly (μ : Measure Config) {L ε : ℝ}
    (hB : ∃ M, ∀ n θ i j, ‖poly μ (n+1) θ i j‖ ≤ M)
    (hS : ∀ k, ∀ I ∈ spectra .square, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (L*ε*sq k)) ∧
      ∀ n, MatrixBound (net .square I (poly μ (n+1)) k) (b n)) :
    Ext.InfiniteSpectrum .square μ L ε := by
  let A := fun n => poly μ (n+1)
  have hc : ∀ n i j, Continuous fun θ => A n θ i j := fun n => poly_cont μ (n+1)
  obtain ⟨M,hM⟩ := hB
  obtain ⟨G,R,hG,hθ,hp⟩ := blend_limit A hc hM (fun n => poly_period μ (n+1))
  have hi (x : T) (i j : Component) := coeff_pass hc hM hG hθ x i j
    ((poly_coeff_lim μ x i j).comp (tendsto_add_atTop_nat 1))
  refine ⟨R,fun i j => (hi 0 i j).1,hp,?_,?_⟩
  · intro x i j
    simpa only [Orientation.Infinite.coeff,chi,phase_neg,← Complex.ofReal_mul,integral_complex_ofReal,cov] using (hi x i j).2
  · filter_upwards [hθ] with k h
    intro I hI
    obtain ⟨b,hb,hm⟩ := hS k I hI
    exact matrix_pass hG h hb hm

end Orientation.Ext.Square.Fourier

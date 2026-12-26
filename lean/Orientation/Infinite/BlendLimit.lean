import Orientation.Infinite.Selection

/-! Almost everywhere convergence simultaneously in lattice and physical frequency variables. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Orientation.Infinite

abbrev Index := Channel × Channel
def asFun (F : Spectral) (x : V × Index) := F x.1 x.2.1 x.2.2

lemma asFun_cont {F : Spectral} (h : ∀ i j, Continuous fun θ => F θ i j) :
    Continuous (asFun F) := by
  exact continuous_prod_of_discrete_right.mpr fun i => h i.1 i.2

def ConvergesAt (G : ℕ → Spectral) (R : Spectral) (θ : V) :=
  ∀ i j, Tendsto (fun n => G n θ i j) atTop (𝓝 (R θ i j))

set_option maxHeartbeats 600000 in
lemma blend_subseq (ν : Measure V) [IsFiniteMeasure ν] (F : ℕ → Spectral)
    (hc : ∀ n i j, Continuous fun θ => F n θ i j)
    {M : ℝ} (hb : ∀ n θ i j, ‖F n θ i j‖ ≤ M) :
    ∃ G : ℕ → Spectral, (∀ n, Blend F n (G n)) ∧
      ∀ᵐ θ ∂ν, ∀ i j, CauchySeq (fun n => G n θ i j) := by
  let ρ := ν.prod (Measure.count : Measure Index)
  have : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  let S := fun n => {f : Lp ℂ 2 ρ | ∃ R, Blend F n R ∧ ⇑f =ᵐ[ρ] asFun R}
  have hs : Antitone S := by
    rintro m n h f ⟨R,hR,he⟩
    exact ⟨R,hR.weaken h,he⟩
  have hm (n) : ∀ f ∈ S n, ∀ g ∈ S n, (1/2:ℝ) • (f+g) ∈ S n := by
    rintro f ⟨R,hR,he⟩ g ⟨T,hT,ht⟩
    refine ⟨_,.half hR hT,?_⟩
    filter_upwards [Lp.coeFn_smul (1/2:ℝ) (f+g),Lp.coeFn_add f g,he,ht] with x h₁ h₂ h₃ h₄
    simp only [h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,h₄,asFun,halfSpec,Matrix.of_apply,
      Complex.real_smul]
    push_cast
    ring
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 0 (true,0) (true,0))
  have hu : ∃ C : ℝ, ∀ n, ∃ f ∈ S n, ‖f‖ ≤ C := by
    refine ⟨(measureUnivNNReal ρ : ℝ) ^ (2:ℝ≥0∞).toReal⁻¹ * M,fun n => ?_⟩
    have h : MemLp (asFun (F n)) 2 ρ :=
      .of_bound (asFun_cont (hc n)).measurable.aestronglyMeasurable M
        (.of_forall fun x => hb n x.1 x.2.1 x.2.2)
    refine ⟨h.toLp _,⟨_,.base n le_rfl,h.coeFn_toLp⟩,Lp.norm_le_of_ae_bound hM ?_⟩
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx]
    exact hb _ _ _ _
  obtain ⟨f,x,hf,hx⟩ := hilbert_selection S hs hm hu
  choose G hG he using hf
  obtain ⟨a,ha,ha'⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  refine ⟨G ∘ a,fun n => (hG _).weaken (ha.id_le n),?_⟩
  have hall : ∀ᵐ z ∂ρ, ∀ n, f n z = asFun (G n) z := ae_all_iff.mpr he
  filter_upwards [Measure.ae_ae_of_ae_prod (ha'.and hall)] with θ hθ
  intro i j
  obtain ⟨ht,heq⟩ := Measure.ae_count_iff.mp hθ (i,j)
  simp only [heq] at ht
  exact ht.cauchySeq

/-- A finite measure controlling both arguments avoids a change of variables
through the frequency map and preserves periodicity even on the exceptional set. -/
theorem blend_limit (F : ℕ → Spectral) (hc : ∀ n i j, Continuous fun θ => F n θ i j)
    {M : ℝ} (hb : ∀ n θ i j, ‖F n θ i j‖ ≤ M)
    (hp : ∀ n θ a b, F n (θ+(2*Real.pi*(a:ℤ),2*Real.pi*(b:ℤ))) = F n θ) :
    ∃ (G : ℕ → Spectral) (R : Spectral), (∀ n, Blend F n (G n)) ∧
      (∀ᵐ θ ∂(volume : Measure V), ConvergesAt G R θ) ∧
      (∀ᵐ k ∂(volume : Measure V), ConvergesAt G R (freq k)) ∧
      ∀ θ a b, R (θ+(2*Real.pi*(a:ℤ),2*Real.pi*(b:ℤ))) = R θ := by
  obtain ⟨ν,hν,h,_⟩ := exists_isFiniteMeasure_absolutelyContinuous (volume : Measure V)
  obtain ⟨G,hG,hcau⟩ := blend_subseq (ν+ν.map freq) F hc hb
  let R : Spectral := fun θ => Matrix.of fun i j => limUnder atTop (fun n => G n θ i j)
  have ht : ∀ᵐ θ ∂(ν+ν.map freq), ConvergesAt G R θ :=
    hcau.mono fun _ hθ i j => (hθ i j).tendsto_limUnder
  obtain ⟨h₁,h₂⟩ := ae_add_measure_iff.mp ht
  have hfreq : Measurable freq := by unfold freq dot; fun_prop
  refine ⟨G,R,hG,h₁.filter_mono h.ae_le,
    (ae_of_ae_map hfreq.aemeasurable h₂).filter_mono h.ae_le,?_⟩
  intro θ a b
  have he (n) := (hG n).period hp θ a b
  simp only [R,he]

end Orientation.Infinite

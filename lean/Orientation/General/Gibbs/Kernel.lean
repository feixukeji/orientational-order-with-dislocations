import Orientation.General.ZeroMode
import Orientation.General.FixedIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fixed-exterior finite-range resampling, including hard exclusions. -/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ENNReal
namespace Orientation.Ext.Range.Gibbs

variable {g : Geometry}

abbrev active (g : Geometry) (Λ : Region) := bonds g (.fixed Λ)
abbrev ref (g : Geometry) (Λ : Region) := measure g (.fixed Λ)
abbrev lawAt (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :=
  sample g (.fixed Λ) (.quadratic K) w β 0

instance : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)
instance (Λ : Region) : BorelSpace (FixedDraw g Λ) :=
  Prod.borelSpace (α := Slips g (.fixed Λ)) (β := Disp (mobile (.fixed Λ)))

/-- `install` with the identity representative on the cover. -/
def fill (g : Geometry) (Λ : Region) (s : Config) (p : FixedDraw g Λ) : Config :=
  (fun x => if h : x ∈ Λ then p.2 ⟨x,h⟩ else s.1 x,
   fun e => if h : e ∈ active g Λ then p.1 ⟨e,h⟩ else s.2 e)

lemma fill_eq (g : Geometry) (Λ : Region) : fill g Λ = install g (.fixed Λ) := rfl

abbrev weightAt (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :=
  boltzmann g (.fixed Λ) (.quadratic K) w β 0 0
abbrev dens (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :=
  density g (.fixed Λ) (.quadratic K) w β 0 0
abbrev massAt (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :=
  mass g (.fixed Λ) (.quadratic K) w β 0 0
abbrev kernel (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :=
  sample g (.fixed Λ) (.quadratic K) w β

lemma dens_eq (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) (s : Config) (p : FixedDraw g Λ) :
    dens g Λ K w β s p = weightAt g Λ K w β (fill g Λ s p) := rfl

lemma dens_nn (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) (s : Config) (p : FixedDraw g Λ) :
    0 ≤ dens g Λ K w β s p := density_nn _ _ _ _ _ _ _ _ _

lemma kernel_eq (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) (s : Config) (φ : Config → ℝ) :
    kernel g Λ K w β s φ =
    (∫ p, dens g Λ K w β s p * φ (fill g Λ s p) ∂ref g Λ) / massAt g Λ K w β s := rfl

lemma ae_cell (g : Geometry) (Λ : Region) : ∀ᵐ p ∂ref g Λ, p.2 ∈ cell Λ := by
  rw [ref,fixed_measure]
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable Λ))

lemma cont_raw (g : Geometry) (e : Bond) : Continuous (fun s => raw g s e) := by
  have hh (x : T) : Continuous (fun s : Config => phys g (s.1 x)) :=
    (phys_cont g).comp ((continuous_apply x).comp continuous_fst)
  exact ((hh _).sub (hh _)).sub ((continuous_of_discreteTopology (f := point g)).comp
    ((continuous_apply e).comp continuous_snd))

lemma cont_circuit (x : T) (i : Dir) : Continuous (fun s : Config => circuit s.2 x i) := by
  unfold circuit
  split_ifs <;> fun_prop

lemma cont_fill (g : Geometry) (Λ : Region) : Continuous (fun z : Config × FixedDraw g Λ => fill g Λ z.1 z.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro x
    split <;> fun_prop
  · apply continuous_pi
    intro e
    split <;> fun_prop

lemma fill_fill (Λ : Region) (s : Config) (p r : FixedDraw g Λ) :
    fill g Λ (fill g Λ s p) r = fill g Λ s r := by
  ext <;> simp [fill] <;> split <;> simp_all

lemma near_cores (g : Geometry) (Λ : Region) (w : Core) (s : Config) :
    ∀ᶠ y in 𝓝 s, ∀ p, coreCost g (.fixed Λ) w (fill g Λ y p) =
      coreCost g (.fixed Λ) w (fill g Λ s p) := by
  have h (e : Bond) : ∀ᶠ y in 𝓝 s, ∀ p, (fill g Λ y p).2 e = (fill g Λ s p).2 e := by
    have he : Continuous (fun y : Config => y.2 e) := (continuous_apply e).comp continuous_snd
    have h₀ : ∀ᶠ z in 𝓝 (s.2 e), z = s.2 e := by rw [nhds_discrete]; simp
    filter_upwards [(he.tendsto s).eventually h₀] with y hy
    intro p
    simp only [fill]
    split <;> first | rfl | exact hy
  have hh (x : T) : ∀ᶠ y in 𝓝 s, ∀ p i,
      circuit (fill g Λ y p).2 x i = circuit (fill g Λ s p).2 x i := by
    filter_upwards [h (x,0),h (x,1),h (x+a,2),h (x+a,1),h (x+b,0),h (x,3)]
      with y h₀ h₁ h₂ h₃ h₄ h₅
    simp only [circuit,h₀,h₁,h₂,h₃,h₄,h₅,implies_true]
  filter_upwards [(eventually_all_finset (cells (.fixed Λ))).mpr (fun x _ => hh x)] with y hy
  intro p
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => congrArg w (hy x hx p i)

lemma cont_dens (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :
    Continuous (fun z : Config × FixedDraw g Λ => dens g Λ K w β z.1 z.2) := by
  let D := Domain.fixed Λ
  let c := fun s => coreCost g D w s
  have hn (s : Config) : ∀ᶠ y in 𝓝 s, c y = c s := by
    have hh (x : T) (i : Dir) : ∀ᶠ y in 𝓝 s, circuit y.2 x i = circuit s.2 x i := by
      apply ((cont_circuit x i).tendsto s).eventually
        (p := fun v => v = circuit s.2 x i)
      rw [nhds_discrete]
      simp
    filter_upwards [(eventually_all_finset (cells D)).mpr (fun x _ =>
      (eventually_all_finset (triangles g)).mpr (fun i _ => hh x i))] with y hy
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i hi =>
      congrArg w (hy x hx i hi)
  have hw : Continuous (weightAt g Λ K w β) := by
    have he := elastic_cont g D (.quadratic K) (X := raw g) (cont_raw g)
    apply continuous_iff_continuousAt.mpr
    intro s
    let f := fun y => if c s = ⊤ then (0:ℝ) else
      exp (-β * (localElastic g D (.quadratic K) (raw g y) + (c s).toReal))
    have hf : Continuous f := by
      unfold f
      split
      · exact continuous_const
      · exact (continuous_const.mul (he.add continuous_const)).rexp
    apply hf.continuousAt.congr
    filter_upwards [hn s] with y hy
    simp [weightAt,boltzmann,fixed_distortion,f,c,D] at hy ⊢
    rw [hy]
  exact hw.comp (cont_fill g Λ)

variable {K : Kernel} {w₀ β R : ℝ} {w : Core} {φ : Config → ℝ} (Λ : Region)

lemma int_dens (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β) (s : Config) :
    Integrable (dens g Λ K w β s) (ref g Λ) := by
  simpa using fixed_moment (strictLocal Λ hk hw.1) hw hb s 0 0 0

lemma int_num (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (hg : Measurable φ) (hR : ∀ s, |φ s| ≤ R) (s : Config) :
    Integrable (fun p => dens g Λ K w β s p * φ (fill g Λ s p)) (ref g Λ) := by
  refine ((int_dens Λ hk hw hb s).mul_const R).mono' ?_ ?_
  · exact ((density_measurable _ _ _ _ _ _ _ _).mul
      (hg.comp ((cont_fill g Λ).comp (continuous_const.prodMk continuous_id)).measurable)).aestronglyMeasurable
  · filter_upwards with p
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (dens_nn g _ _ _ _ _ _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hR _) (dens_nn g _ _ _ _ _ _)

lemma meas_mass (K : Kernel) (w : Core) (β : ℝ) : Measurable (massAt g Λ K w β) :=
  (StronglyMeasurable.integral_prod_right' (ν := ref g Λ)
    (cont_dens g Λ K w β).stronglyMeasurable).measurable

lemma meas_kernel (K : Kernel) (w : Core) (β : ℝ) (hg : Measurable φ) :
    Measurable fun s => sample g (.fixed Λ) (.quadratic K) w β s φ :=
  (StronglyMeasurable.integral_prod_right' (ν := ref g Λ)
    (((cont_dens g Λ K w β).measurable.mul
    (hg.comp (cont_fill g Λ).measurable)).stronglyMeasurable)).measurable.div (meas_mass (g := g) Λ K w β)

lemma bound_kernel (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (hg : Measurable φ) (hR : ∀ s, |φ s| ≤ R) (s : Config) :
    |sample g (.fixed Λ) (.quadratic K) w β s φ| ≤ R := by
  have hp : 0 ≤ massAt g Λ K w β s := integral_nonneg (dens_nn g _ _ _ _ _)
  change |kernel g Λ K w β s φ| ≤ R
  rw [kernel_eq,abs_div,abs_of_nonneg hp]
  rcases hp.eq_or_lt with h|h
  · rw [← h,div_zero]; exact (abs_nonneg _).trans (hR s)
  rw [div_le_iff₀ h,show massAt g Λ K w β s = ∫ p, dens g Λ K w β s p ∂ref g Λ from rfl,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (int_num Λ hk hw hb hg hR s).norm ((int_dens Λ hk hw hb s).const_mul R) ?_)
  intro p
  dsimp only
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (dens_nn g _ _ _ _ _ _),Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (hR _) (dens_nn g _ _ _ _ _ _)

lemma int_kernel (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (hg : Measurable φ) (hR : ∀ s, |φ s| ≤ R) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (fun s => sample g (.fixed Λ) (.quadratic K) w β s φ) μ :=
  .of_bound (meas_kernel (g := g) Λ K w β hg).aestronglyMeasurable R
    (.of_forall (bound_kernel Λ hk hw hb hg hR))

end Orientation.Ext.Range.Gibbs

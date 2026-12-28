import Orientation.Free.Geometry.Normalization
import Orientation.General.Variance

/-! Quotient data for the free sample and transfer of finite matrix comparisons. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Free

variable {g : Geometry} {n : ℕ} {ν : Dir → ℝ} {w : Core} {w₀ β : ℝ}

def normSq (g : Geometry) (n : ℕ) (X : Field) :=
  ∑ e ∈ active g n, sq (X e)

lemma normSq_nonneg (g : Geometry) (n : ℕ) (X : Field) : 0 ≤ normSq g n X :=
  sum_nonneg fun _ _ => sq_nonneg' _

def weightNorm (g : Geometry) (n : ℕ) (p : Sample g n) := normSq g n (proj g n p)

lemma measurable_proj (g : Geometry) (n : ℕ) (e : Bond) :
    Measurable fun p => proj g n p e :=
  measurable_from_prod_countable_right fun m => (distortion_cont g (.free n) 0 m e).measurable

lemma measurable_weightNorm (g : Geometry) (n : ℕ) : Measurable (weightNorm g n) := by
  apply Finset.measurable_fun_sum
  intro e _
  have h := measurable_proj g n e
  exact (h.fst.mul h.fst).add (h.snd.mul h.snd)

lemma weightNorm_lower (g : Geometry) (n : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Sample g n, p.2 ∈ cell _ → p ∈ window g (.free n) →
      c * ‖p.1‖^2 - K ≤ weightNorm g n p := by
  apply window_lower (g := g) (n := n) (fun X _ => normSq g n X)
    _ _ (normSq_nonneg g n) _ 0
  · intro X t hX _
    refine continuous_finsetSum _ fun e _ => ?_
    exact ((hX e).fst.mul (hX e).fst).add ((hX e).snd.mul (hX e).snd)
  · intro X t r
    rw [normSq,normSq,mul_sum]
    exact sum_congr rfl fun _ _ => by simp [sq,dot]; ring
  · intro X _ hh e he
    have hz := le_antisymm hh (normSq_nonneg g n X)
    exact sq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg' _).mp hz e he)

lemma weightNorm_int (g : Geometry) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    Integrable (fun p => exp (-t * weightNorm g n p)) (measure g (.free n)) := by
  obtain ⟨c,K,hc,h⟩ := weightNorm_lower g n
  have hu (p : Sample g n) (hp : p.2 ∈ cell _) (hw : p ∈ window g (.free n)) :
      exp (-t * weightNorm g n p) ≤ exp (t*K - t*c * ‖p.1‖^2) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (h p hp hw) ht.le]
  simpa using integrable_tail (mul_pos ht hc) 0
    ((measurable_const.mul (measurable_weightNorm g n)).exp)
    (fun _ => exp_nonneg _) hu

lemma weightNorm_invariant (g : Geometry) (hn : 0 < n) :
    Invariant (gauge g n) (weightNorm g n) := by
  intro v hv p
  exact sum_congr rfl fun e he => congrArg sq (proj_gauge hn hv p e he).symm

theorem free_data (g : Geometry) (hn : 0 < n) :
    QuotientData (measure g (.free n)) (gauge g n) (weightNorm g n) where
  translate f h v := (translation hn f h v).1
  translate_int f h v := (translation hn f h v).2
  gauge := weightNorm_invariant g hn
  measurable := measurable_weightNorm g n
  nn _ := normSq_nonneg _ _ _
  pair := by
    intro p q
    simp only [weightNorm,normSq,proj_add,proj_neg,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp [sq,dot]; ring
  integrable := weightNorm_int g n
  pos t ht := positive_integral hn (fun _ => exp_nonneg _) (weightNorm_int g n t ht)
    (fun v hv p => by rw [weightNorm_invariant g hn v hv])
    (fun _ => exp_pos _)

abbrev ρ (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (w : Core) (β : ℝ) :=
  density g (.free n) (springs g ν) w β 0 0 0

lemma density_even (hw : coreOK g w₀ w) (p : Sample g n) :
    ρ g n ν w β (-p) = ρ g n ν w β p := by
  have hm (x : T) (i : Dir) : circuit (fill g n (-p)).2 x i =
      -circuit (fill g n p).2 x i := by
    rw [fill_neg]
    simp only [Prod.snd_neg,circuit,Pi.neg_apply]; split_ifs <;> abel
  have he : localElastic g (.free n) (springs g ν) (proj g n (-p)) =
      localElastic g (.free n) (springs g ν) (proj g n p) := by
    rw [proj_neg,← neg_one_smul ℝ (proj g n p),elastic_smul]
    norm_num
  change boltzmann _ _ _ _ _ _ _ (fill g n (-p)) = boltzmann _ _ _ _ _ _ _ (fill g n p)
  unfold proj at he
  simp only [boltzmann,he,coreCost,hm,hw.2.2.1,zero_mul]

def avg (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (w : Core) (β : ℝ) (f : Sample g n → ℝ) :=
  (∫ p, ρ g n ν w β p * f p ∂measure g (.free n)) /
    mass g (.free n) (springs g ν) w β 0 0 0

theorem comparison (hn : 0 < n) (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β)
    {u : Sample g n → ℝ} (hu : Measurable u) (hv : Invariant (gauge g n) u)
    (hd : ∀ p q, u (p-q) = u p - u q) {r : ℝ}
    (hc : ∀ N : ℕ, ∀ x : Fin N → Sample g n,
      Joint.Compare (fun i j => ρ g n ν w β (x i-x j)) (u ∘ x) r) :
    exp (-r) ≤ avg g n ν w β (fun p => cos (u p)) := by
  have h := normalized_pos hn hν hw hb
  exact (free_data g hn).comparison (ρ := ρ g n ν w β) (u := u)
    (density_measurable _ _ _ _ _ _ _ _) (h.integrable 0 0)
    (density_invariant hn _ _ _ _ _ _) (density_even hw)
    hu hv hd (h.mass_pos 0 0) hc

theorem second_moment (hn : 0 < n) (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β)
    {u : Sample g n → ℝ} (hu : Measurable u) (hv : Invariant (gauge g n) u)
    (hd : ∀ p q, u (p-q) = u p - u q) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ t : ℝ, ∀ N : ℕ, ∀ x : Fin N → Sample g n,
      Joint.Compare (fun i j => ρ g n ν w β (x i-x j)) (fun i => t*u (x i)) (r*t^2)) :
    Integrable (fun p => ρ g n ν w β p * u p ^ 2) (measure g (.free n)) ∧
      avg g n ν w β (fun p => u p ^ 2) ≤ 2*r := by
  have h := normalized_pos hn hν hw hb
  apply Ext.variance_of_cosine (μ := measure g (.free n)) (ρ := ρ g n ν w β) (u := u)
    (density_measurable _ _ _ _ _ _ _ _) (h.integrable 0 0)
    (density_nn _ _ _ _ _ _ _ _) (h.mass_pos 0 0) hu hr
  intro t
  rw [neg_mul]
  exact comparison hn hν hw hb (u := fun p => t * u p) (measurable_const.mul hu)
    (fun v h p => congrArg (t * ·) (hv v h p))
    (fun p q => by rw [hd,mul_sub]) (hc t)

end Orientation.Ext.Free

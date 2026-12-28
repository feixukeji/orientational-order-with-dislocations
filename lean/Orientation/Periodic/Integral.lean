import Orientation.Periodic.Gauge
import Orientation.General.Variance

/-! The periodic sample measure as quotient data, and the transfer of
finite matrix estimates to characteristic functions on this quotient. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {ν : Dir → ℝ} {w : Core} {w₀ β : ℝ}

def weightNorm (g : Geometry) (n : ℕ) (p : Sample g n) := normSq g n (proj g n p)

lemma measurable_proj (g : Geometry) (n : ℕ) (e : Bond) :
    Measurable fun p => proj g n p e :=
  measurable_from_prod_countable_right fun m => (distortion_cont g (.periodic n) 0 m e).measurable

lemma measurable_projected (g : Geometry) (n : ℕ) : Measurable (projected g n) :=
  Measurable.of_eval fun i => measurable_proj g n i

lemma measurable_weightNorm (g : Geometry) (n : ℕ) : Measurable (weightNorm g n) := by
  apply Finset.measurable_fun_sum
  intro e _
  have h := measurable_proj g n e
  exact (h.fst.mul h.fst).add (h.snd.mul h.snd)

lemma weightNorm_lower (g : Geometry) (n : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Sample g n, p.2 ∈ cell _ → p ∈ window g (.periodic n) →
      c * ‖p.1‖^2 - K ≤ weightNorm g n p := by
  apply window_lower (g := g) (n := n) (fun X _ => normSq g n X)
    _ _ (normSq_nonneg g n) _ 0
  · intro X t hX _
    refine continuous_finsetSum _ fun e _ => ?_
    exact ((hX e).fst.mul (hX e).fst).add ((hX e).snd.mul (hX e).snd)
  · intro X t r
    rw [normSq,normSq,mul_sum]
    exact sum_congr rfl fun _ _ => by simp [sq,dot]; ring
  · intro X _ _ hh e he
    have hz := le_antisymm hh (normSq_nonneg g n X)
    exact sq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg' _).mp hz e he)

lemma weightNorm_int (g : Geometry) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    Integrable (fun p => exp (-t * weightNorm g n p)) (measure g (.periodic n)) := by
  obtain ⟨c,K,hc,h⟩ := weightNorm_lower g n
  have hu (p : Sample g n) (hp : p.2 ∈ cell _) (hw : p ∈ window g (.periodic n)) :
      exp (-t * weightNorm g n p) ≤ exp (t*K - t*c * ‖p.1‖^2) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (h p hp hw) ht.le]
  simpa using integrable_tail (mul_pos ht hc) 0
    ((measurable_const.mul (measurable_weightNorm g n)).exp)
    (fun _ => exp_nonneg _) hu

theorem periodic_data (g : Geometry) (hn : 0 < n) :
    QuotientData (measure g (.periodic n)) (gauge g n) (weightNorm g n) where
  translate f h v := (translation hn f h v).1
  translate_int f h v := (translation hn f h v).2
  gauge := by
    intro v hv p
    exact sum_congr rfl fun e he =>
      congrArg sq ((proj_gauge hn hv p) _ _ (mem_product.mp he).2).symm
  measurable := measurable_weightNorm g n
  nn _ := normSq_nonneg _ _ _
  pair := by
    intro p q
    simp only [weightNorm,normSq,proj_add,proj_neg,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp [sq,dot]; ring
  integrable := weightNorm_int g n
  pos t ht := positive_integral hn (fun _ => exp_nonneg _) (weightNorm_int g n t ht)
    (fun _ => exp_pos _)

lemma Equivalent.circuit_eq {p q : Sample g n} (h : Equivalent p q)
    (x : T) (i : Dir) (hi : i ∈ triangles g) :
    circuit (fill g n p).2 x i = circuit (fill g n q).2 x i := by
  have hh : circuit (proj g n p) x i = circuit (proj g n q) x i := by
    cases g
    · fin_cases i <;> norm_num [triangles] at hi <;>
        norm_num [circuit,h _ _ (dir0 _),h _ _ (dir1 _),h _ _ (dir2 _)]
    · fin_cases i <;> norm_num [circuit,h _ _ (dir0 _),h _ _ (dir1 _),h _ _ (dir2 _),
        h _ 3 (by simp [dirs])]
  rw [proj,proj,projected_circuit,projected_circuit,neg_inj] at hh
  exact lattice_injective g hh

lemma Equivalent.core_eq {p q : Sample g n} (h : Equivalent p q) (w : Core) :
    coreCost g (.periodic n) w (fill g n p) = coreCost g (.periodic n) w (fill g n q) :=
  sum_congr rfl fun x _ => sum_congr rfl fun i hi => congrArg w (h.circuit_eq x i hi)

lemma density_invariant (hn : 0 < n) (g : Geometry) (ν : Dir → ℝ) (w : Core)
    (β : ℝ) (F : Strain) (t : ℝ) :
    Invariant (gauge g n) (density g (.periodic n) (springs g ν) w β F t 0) := by
  intro v hv p
  have he := proj_gauge hn hv p
  have hh (e : Bond) (h : e ∈ bonds g (.periodic n)) :
      proj g n p e = proj g n (v+p) e := he _ _ (mem_product.mp h).2
  have hel : localElastic g (.periodic n) (springs g ν) (proj g n p) =
      localElastic g (.periodic n) (springs g ν) (proj g n (v+p)) := by
    simp only [springs,localElastic]
    congr 1
    exact sum_congr rfl fun e h => by rw [hh e h]
  have hw : work g (.periodic n) (springs g ν) F (proj g n p) =
      work g (.periodic n) (springs g ν) F (proj g n (v+p)) := by
    simp only [springs,work]
    exact sum_congr rfl fun e h => by rw [hh e h]
  change boltzmann _ _ _ _ _ _ _ (fill g n (v+p)) = boltzmann _ _ _ _ _ _ _ (fill g n p)
  unfold proj at hel hw
  simp only [boltzmann,hel,hw,he.core_eq]

abbrev ρ (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (w : Core) (β : ℝ) :=
  density g (.periodic n) (springs g ν) w β 0 0 0

lemma density_even (hw : coreOK g w₀ w) (p : Sample g n) :
    ρ g n ν w β (-p) = ρ g n ν w β p := by
  have hm (x : T) (i : Dir) : circuit (fill g n (-p)).2 x i =
      -circuit (fill g n p).2 x i := by
    rw [fill_neg]
    simp only [Prod.snd_neg,circuit,Pi.neg_apply]; split_ifs <;> abel
  have he : localElastic g (.periodic n) (springs g ν) (proj g n (-p)) =
      localElastic g (.periodic n) (springs g ν) (proj g n p) := by
    rw [proj_neg,← neg_one_smul ℝ (proj g n p),elastic_smul]
    norm_num
  change boltzmann _ _ _ _ _ _ _ (fill g n (-p)) = boltzmann _ _ _ _ _ _ _ (fill g n p)
  unfold proj at he
  simp only [boltzmann,he,coreCost,hm,hw.2.2.1,zero_mul]

def avg (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (w : Core) (β : ℝ) (f : Sample g n → ℝ) :=
  (∫ p, ρ g n ν w β p * f p ∂measure g (.periodic n)) /
    mass g (.periodic n) (springs g ν) w β 0 0 0

theorem comparison (hn : 0 < n) (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β)
    {u : Sample g n → ℝ} (hu : Measurable u) (hv : Invariant (gauge g n) u)
    (hd : ∀ p q, u (p-q) = u p - u q) {r : ℝ}
    (hc : ∀ N : ℕ, ∀ x : Fin N → Sample g n,
      Joint.Compare (fun i j => ρ g n ν w β (x i-x j)) (u ∘ x) r) :
    exp (-r) ≤ avg g n ν w β (fun p => cos (u p)) := by
  have h := normalized_pos hn hν hw hb
  exact (periodic_data g hn).comparison (ρ := ρ g n ν w β) (u := u)
    (density_measurable _ _ _ _ _ _ _ _) (h.integrable 0 0)
    (density_invariant hn _ _ _ _ _ _) (density_even hw)
    hu hv hd (h.mass_pos 0 0) hc

theorem second_moment (hn : 0 < n) (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β)
    {u : Sample g n → ℝ} (hu : Measurable u) (hv : Invariant (gauge g n) u)
    (hd : ∀ p q, u (p-q) = u p - u q) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ t : ℝ, ∀ N : ℕ, ∀ x : Fin N → Sample g n,
      Joint.Compare (fun i j => ρ g n ν w β (x i-x j)) (fun i => t*u (x i)) (r*t^2)) :
    Integrable (fun p => ρ g n ν w β p * u p ^ 2) (measure g (.periodic n)) ∧
      avg g n ν w β (fun p => u p ^ 2) ≤ 2*r := by
  have h := normalized_pos hn hν hw hb
  apply Ext.variance_of_cosine (μ := measure g (.periodic n)) (ρ := ρ g n ν w β) (u := u)
    (density_measurable _ _ _ _ _ _ _ _) (h.integrable 0 0)
    (density_nn _ _ _ _ _ _ _ _) (h.mass_pos 0 0) hu hr
  intro t
  rw [neg_mul]
  exact comparison hn hν hw hb (u := fun p => t * u p) (measurable_const.mul hu)
    (fun v h p => congrArg (t * ·) (hv v h p))
    (fun p q => by rw [hd,mul_sub]) (hc t)

end Orientation.Ext.Periodic

import Orientation.General.Comparison
import Orientation.General.Variance

/-! A charge test is unchanged by the Gaussian comparison. Its exponential
rate uses the reduced inverse temperature, a fixed multiple of λβ. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region} {K : Kernel} {w : Core} {w₀ β C : ℝ}

lemma array_gauge (m : Moves Λ) (p : FixedDraw g Λ) :
    array (gauge g Λ m + p) = array p :=
  funext fun e => field_gauge m p _ ((bond_mem _).mp e.property).1

lemma circuit_gauge (m : Moves Λ) (p : FixedDraw g Λ) (x : T) (i : Dir) (hi : i ∈ triangles g) :
    circuit (installed g Λ (gauge g Λ m + p)).2 x i = circuit (installed g Λ p).2 x i := by
  have hh := array_circuit (gauge g Λ m + p) x i hi
  rw [array_gauge,array_circuit p x i hi,neg_inj] at hh
  apply Eq.symm
  have he (z : T) : point g z = 0 → z = 0 := by
    intro h
    have h' : ((z.1:ℝ),(z.2:ℝ)) = (0 : V) := by
      cases g
      · exact cart_eq_zero h
      · exact h
    simpa [Prod.ext_iff] using h'
  exact sub_eq_zero.mp (he _ (by rw [point_sub,hh,sub_self]))

lemma invariant (K : Kernel) (w : Core) (β : ℝ) :
    Invariant (gauge g Λ).range (density g (.fixed Λ) (.quadratic K) w β 0 0 0) := by
  rintro _ ⟨m,rfl⟩ p
  have he : coreCost g (.fixed Λ) w (installed g Λ (gauge g Λ m + p)) =
      coreCost g (.fixed Λ) w (installed g Λ p) :=
    sum_congr rfl fun x _ => sum_congr rfl fun i hi => congrArg w (circuit_gauge m p x i hi)
  change boltzmann _ _ _ _ _ _ _ (installed g Λ (gauge g Λ m + p)) =
    boltzmann _ _ _ _ _ _ _ (installed g Λ p)
  have hh (p : FixedDraw g Λ) : raw g (installed g Λ p) = field g Λ p := rfl
  simp only [boltzmann,fixed_distortion,hh,elastic_array,array_gauge,he,zero_mul]

lemma even (hw : coreOK g w₀ w) (K : Kernel) (β : ℝ) (p : FixedDraw g Λ) :
    density g (.fixed Λ) (.quadratic K) w β 0 0 0 (-p) =
      density g (.fixed Λ) (.quadratic K) w β 0 0 0 p := by
  have hm : (installed g Λ (-p)).2 = -(installed g Λ p).2 := by
    funext e
    simp only [installed,install,Pi.neg_apply]
    split <;> simp
  have hq (x : T) (i : Dir) : circuit (installed g Λ (-p)).2 x i =
      -circuit (installed g Λ p).2 x i := by
    simp only [hm,circuit,Pi.neg_apply]; split_ifs <;> abel
  have hel : localElastic g (.fixed Λ) (.quadratic K) (field g Λ (-p)) =
      localElastic g (.fixed Λ) (.quadratic K) (field g Λ p) := by
    rw [field_neg,← neg_one_smul ℝ (field g Λ p),elastic_smul]
    norm_num
  change boltzmann _ _ _ _ _ _ _ (installed g Λ (-p)) =
    boltzmann _ _ _ _ _ _ _ (installed g Λ p)
  have hh (p : FixedDraw g Λ) : raw g (installed g Λ p) = field g Λ p := rfl
  simp only [boltzmann,fixed_distortion,hh,hel,coreCost,hq,hw.2.2.1,zero_mul]

def rate (C : ℝ) := 1 / (2*(1+C))

lemma rate_pos (hc : 0 < C) : 0 < rate C := by unfold rate; positivity

lemma scales (hc : 0 < C) (hw : 0 < w₀) :
    let l := min 1 w₀
    let t := rate C * l
    0 < t ∧ t ≤ w₀/2 ∧ t*C ≤ l/2 ∧ t*C ≤ 1/2 := by
  intro l t
  have hl : 0 < l := lt_min zero_lt_one hw
  have he : t + t*C = l/2 := by
    unfold t rate
    field_simp
  have ht := mul_pos (rate_pos hc) hl
  change 0 < t at ht
  have h := mul_pos ht hc
  have h₁ : l ≤ w₀ := min_le_right _ _
  have h₂ : l ≤ 1 := min_le_left _ _
  exact ⟨ht,by linarith,by linarith,by linarith⟩

theorem kernel_test (hk : stable g K) (hs : SymbolBound g K C) (hc : 0 < C)
    (hw : coreOK g w₀ w) (hb : 0 < β) (u : FixedDraw g Λ → ℝ) (hu : Measurable u)
    (hg : Invariant (gauge g Λ).range u) (hd : ∀ p q, u (p-q) = u p - u q) (M : ℝ)
    (h : ∀ w' : Core, coreOK g 1 w' → ∀ N : ℕ, ∀ p : Fin N → FixedDraw g Λ,
      Joint.Compare (fun i j => density g (.fixed Λ) (referenceLaw g) w'
        (β*(rate C * min 1 w₀)) 0 0 0 (p i-p j)) (u ∘ p) M) :
    exp (-M) ≤ (∫ p, density g (.fixed Λ) (.quadratic K) w β 0 0 0 p * cos (u p)
      ∂measure g (.fixed Λ)) / mass g (.fixed Λ) (.quadratic K) w β 0 0 0 := by
  have hn := normalized Λ hk hw hb
  apply (fixed_data g Λ).comparison (density_measurable _ _ _ _ _ _ _ _) (hn.integrable 0 0)
    (invariant _ _ _) (even hw _ _) hu hg hd (hn.mass_pos _ _)
  intro N p
  obtain ⟨ht,hl,h₁,h₂⟩ := scales hc hw.1
  have hr : min 1 w₀/2 ≤ w₀ := by linarith [hw.1,min_le_right (1:ℝ) w₀]
  exact transfer p hk hs hw hb hr ht hl h₁ h₂ (h _ (reduced_ok hw hr ht hl) N p)

end Orientation.Ext.Range

import Orientation.General.SquareNormalization
import Orientation.General.FixedIntegral
import Orientation.General.Variance
import Orientation.Square.Compare

/-! The joint estimate on the actual displacement cell, with independent
slips on both diagonals. No conditions on the topology of the finite set. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Square
variable {Λ : Region} {ν : Dir → ℝ} {β w₀ C ε : ℝ} {w : Core}

abbrev law (Λ : Region) (ν : Dir → ℝ) (w : Core) (β : ℝ) :=
  sample .square (.fixed Λ) (.springs ν) w β 0
abbrev ρ (Λ : Region) (ν : Dir → ℝ) (w : Core) (β : ℝ) :=
  density .square (.fixed Λ) (.springs ν) w β 0 0 0
abbrev ref (Λ : Region) := measure .square (.fixed Λ)
def avg (ν : Dir → ℝ) (w : Core) (β : ℝ) (f : FixedDraw Λ → ℝ) :=
  (∫ p, ρ Λ ν w β p * f p ∂ref Λ) / mass .square (.fixed Λ) (.springs ν) w β 0 0 0

lemma raw_gauge (m : Moves Λ) (p : FixedDraw Λ) :
    raw .square (state (gauge .square Λ m + p)) = raw .square (state p) :=
  funext fun e => field_gauge m p e (by simp [dirs])

lemma circuit_gauge (m : Moves Λ) (p : FixedDraw Λ) (x : T) (i : Dir) :
    circuit (state (gauge .square Λ m + p)).2 x i = circuit (state p).2 x i := by
  have he : (state (gauge .square Λ m + p)).2 =
      inc (zeroExtend m) + (state p).2 :=
    funext fun e => gauge_slip m p e (by simp [dirs])
  have hs := Ext.circuit_sub (state (gauge .square Λ m + p)).2 (state p).2 x i
  rw [he,add_sub_cancel_right,Ext.circuit_inc] at hs
  exact sub_eq_zero.mp (he ▸ hs.symm)

lemma phase_invariant (s : Bond → ℝ) (h g : Face → V) :
    Invariant (gauge .square Λ).range (phase s h g) := by
  rintro v ⟨m,rfl⟩ p
  simp only [phase,extn,raw_gauge,first,second,circuit_gauge]

lemma phase_measurable (Λ : Region) (s : Bond → ℝ) (h g : Face → V) :
    Measurable (phase (Λ := Λ) s h g) := by
  apply measurable_from_prod_countable_right
  intro m
  have he (e : Bond) : Continuous fun z => extn (Λ := Λ) (m,z) e := by
    have hr := raw_cont .square (.fixed Λ) 0 m e
    exact ((continuous_const.mul hr.fst).add (continuous_const.mul hr.snd))
  let p : FixedDraw Λ := (m,0)
  exact (((continuous_finsetSum (active Λ) fun e _ => continuous_const.mul (he e)).sub
    (continuous_const (y := ∑ f ∈ faces Λ, dot (h f) (point .square (first p f))))).sub
      (continuous_const (y := ∑ f ∈ panel Λ, dot (g f) (point .square (second p f))))).measurable

lemma density_invariant (Λ : Region) (ν : Dir → ℝ) (w : Core) (β : ℝ) :
    Invariant (gauge .square Λ).range (ρ Λ ν w β) := by
  rintro v ⟨m,rfl⟩ p
  change boltzmann _ _ _ _ _ _ _ (state (gauge .square Λ m + p)) =
    boltzmann _ _ _ _ _ _ _ (state p)
  simp only [boltzmann,fixed_distortion,raw_gauge,coreCost,circuit_gauge]

lemma density_even (hw : coreOK .square w₀ w) (p : FixedDraw Λ) :
    ρ Λ ν w β (-p) = ρ Λ ν w β p := by
  have hz : state (0 : FixedDraw Λ) = 0 := by
    ext <;> simp [state,install]
  have hn : state (-p) = -state p := by simpa [hz] using state_sub 0 p
  have hm (x : T) (i : Dir) : circuit (state (-p)).2 x i = -circuit (state p).2 x i := by
    rw [hn]; simp only [Prod.snd_neg,circuit,Pi.neg_apply]; split_ifs <;> abel
  have hr : raw .square (state (-p)) = -raw .square (state p) := field_neg p
  have he : localElastic .square (.fixed Λ) (.springs ν) (raw .square (state (-p))) =
      localElastic .square (.fixed Λ) (.springs ν) (raw .square (state p)) := by
    rw [hr,← neg_one_smul ℝ (raw .square (state p)),elastic_smul]
    norm_num
  change boltzmann _ _ _ _ _ _ _ (state (-p)) = boltzmann _ _ _ _ _ _ _ (state p)
  simp only [boltzmann,fixed_distortion,he,coreCost,hm,hw.2.2.1,zero_mul]

def Characteristic (Λ : Region) (ν : Dir → ℝ) (w : Core) (β C ε : ℝ) : Prop :=
  ∀ (s : Bond → ℝ) (h g : Face → V) (H : ℝ), phaseBudget Λ (faceMap ∘ h) H →
    exp (-(C/β * stressCost Λ s + ε * (H + siteCost Λ g))) ≤
      avg ν w β (fun p : FixedDraw Λ => cos (phase s h g p))

theorem joint_characteristic (hν : ∀ i, 0 < ν i) :
    ∃ C c T : ℝ, 0 < C ∧ 0 < c ∧ 0 < T ∧
    ∀ w₀ w, coreOK .square w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, Characteristic Λ ν w β C (C * exp (-c * min 1 w₀ * β)) := by
  obtain ⟨C,c,T,hC,hc,hT,H⟩ := joint_compare hν
  refine ⟨C,c,T,hC,hc,hT,?_⟩
  intro w₀ w hw β hb ht Λ s h g M hM
  have hn := normalized Λ hν hw hb
  exact (fixed_data .square Λ).comparison (ρ := ρ Λ ν w β) (u := phase s h g)
    (density_measurable _ _ _ _ _ _ _ _) (hn.integrable 0 0)
    (density_invariant _ _ _ _) (density_even hw)
    (phase_measurable Λ s h g) (phase_invariant _ _ _) (phase_sub _ _ _)
    (hn.mass_pos 0 0) (H _ _ hw _ hb ht Λ s h g M hM)

theorem Characteristic.moment (hc : Characteristic Λ ν w β C ε)
    (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hb : 0 < β) (hC : 0 ≤ C) (he : 0 ≤ ε) (s : Bond → ℝ) (h g : Face → V) (H : ℝ)
    (hH : ∀ t : ℝ, phaseBudget Λ (faceMap ∘ (t • h)) (t^2 * H)) :
    Integrable (fun p => ρ Λ ν w β p * phase s h g p ^ 2) (ref Λ) ∧
    avg ν w β (fun p : FixedDraw Λ => phase s h g p ^ 2) ≤
      2 * (C/β * stressCost Λ s + ε * (H + siteCost Λ g)) := by
  have hp : 0 ≤ H := by simpa using budget_nonneg (hH 1)
  have hs : 0 ≤ stressCost Λ s := sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ siteCost Λ g := sum_nonneg fun _ _ => sq_nonneg' _
  apply Ext.variance_of_cosine (μ := ref Λ) (ρ := ρ Λ ν w β) (u := phase s h g)
    (density_measurable _ _ _ _ _ _ _ _) (hn.integrable 0 0)
    (density_nn _ _ _ _ _ _ _ _) (hn.mass_pos 0 0) (phase_measurable Λ s h g)
    (by positivity)
  intro t
  have hh := hc (t • s) (t • h) (t • g) _ (hH t)
  simp_rw [phase_scale,stressCost_scale,siteCost_scale] at hh
  apply le_trans _ hh
  exact le_of_eq (congrArg exp (by ring))

end Orientation.Ext.Square

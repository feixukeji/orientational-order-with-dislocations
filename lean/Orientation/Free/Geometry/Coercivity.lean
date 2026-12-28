import Orientation.Free.Geometry.Section
import Orientation.General.Coercivity

/-! Compactness in real slip coordinates. The extra spin square controls
the one-dimensional kernel and costs at most one on the window. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Free

abbrev SlipSpace (g : Geometry) (n : ℕ) := ↥(active g n) → V

variable {g : Geometry} {n : ℕ} {ν : Dir → ℝ} {w₀ : ℝ}

def realSlip (m : Slips g (.free n)) : SlipSpace g n := fun e => Periodic.embed (m e)

def slipField (m : SlipSpace g n) (e : Bond) :=
  if h : rep (.free n) e ∈ bonds g (.free n)
  then Periodic.physical g (m ⟨_,h⟩) else 0

lemma realSlip_norm (m : Slips g (.free n)) : ‖realSlip m‖ = ‖m‖ := by
  have hh (i) : ‖realSlip m i‖ = ‖m i‖ := by
    simp [realSlip,Periodic.embed,Prod.norm_def,Int.norm_eq_abs]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (hh i).le.trans (norm_le_pi_norm _ i)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => (hh i).ge.trans (norm_le_pi_norm _ i))

lemma slipField_eq (p : Sample g n) :
    slipField (realSlip p.1) = field g n (0,p.2) - field g n p := by
  funext e
  simp only [field,fill,raw,install,slipField,Pi.sub_apply]
  split
  · simp only [Pi.zero_apply,point_zero,sub_zero,sub_sub_cancel]
    rfl
  · simp

lemma slipField_cont (g : Geometry) (n : ℕ) (e : Bond) :
    Continuous (fun m : SlipSpace g n => slipField m e) := by
  unfold slipField
  split
  · exact (phys_cont g).comp (continuous_apply _)
  · exact continuous_const

lemma slipField_smul (m : SlipSpace g n) (r : ℝ) :
    slipField (r • m) = r • slipField m := by
  funext e
  simp only [slipField,Pi.smul_apply]
  split <;> simp

lemma slipField_on (m : SlipSpace g n) (e : ↥(bonds g (.free n))) :
    slipField m e = Periodic.physical g (m e) := by
  have hh : rep (.free n) e = e := rfl
  simp [slipField,hh,e.property]

lemma spin_smul (g : Geometry) (n : ℕ) (r : ℝ) (X : Field) :
    spin g (.free n) (r • X) = r * spin g (.free n) X := by
  have he (e) : dot ((r • X) e) (R g e) = r * dot (X e) (R g e) := by
    simp [dot]; ring
  simp only [spin,he,← mul_sum,mul_div_assoc]

lemma remove_smul (g : Geometry) (n : ℕ) (r : ℝ) (X : Field) :
    removeSpin g n (r • X) = r • removeSpin g n X := by
  funext e
  simp only [removeSpin,Pi.smul_apply,spin_smul,mul_smul,smul_sub]

lemma spin_cont {α : Type} [TopologicalSpace α] (g : Geometry) (n : ℕ)
    {X : α → Field} (hX : ∀ e, Continuous fun z => X z e) :
    Continuous fun z => spin g (.free n) (X z) := by
  apply Continuous.div_const
  exact continuous_finsetSum _ fun e _ =>
    ((hX e).fst.mul continuous_const).add ((hX e).snd.mul continuous_const)

def StrictSection (g : Geometry) (n : ℕ) (Q : Field → ℝ → ℝ) : Prop :=
  ∀ X, spin g (.free n) X = 0 → Q X 0 ≤ 0 →
    ∀ e ∈ bonds g (.free n), X e = 0

abbrev Params (g : Geometry) (n : ℕ) := (SlipSpace g n × ℝ) × Displacements n

theorem window_lower (Q : Field → ℝ → ℝ)
    (hcont : ∀ (X : Params g n → Field) (t : Params g n → ℝ),
      (∀ e, Continuous fun z => X z e) → Continuous t → Continuous (fun z => Q (X z) (t z)))
    (hscale : ∀ X t r, Q (r • X) (r*t) = r^2 * Q X t)
    (hnn : ∀ X, 0 ≤ Q X 0) (hstrict : StrictSection g n Q) (t : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Sample g n, p.2 ∈ cell _ → p ∈ window g (.free n) →
      c * ‖p.1‖^2 - K ≤ Q (proj g n p) t := by
  let W := fun z => field g n (0,z)
  let X (v : Params g n) := v.1.2 • W v.2 - slipField v.1.1
  let P (v : Params g n) := Q (removeSpin g n (X v)) (v.1.2*t) + spin g (.free n) (X v)^2
  have hp : Continuous P := by
    have hx (e : Bond) : Continuous fun z => X z e :=
      (continuous_fst.snd.smul ((raw_cont g (.free n) 0 0 e).comp continuous_snd)).sub
        ((slipField_cont g n e).comp continuous_fst.fst)
    have hs := spin_cont g n hx
    exact (hcont _ _ (fun e => (hx e).sub (hs.smul continuous_const))
      (continuous_fst.snd.mul continuous_const)).add (hs.pow 2)
  have hpos (m : SlipSpace g n) (hm : m ≠ 0) (z : Displacements n) : 0 < P ((m,0),z) := by
    let Y := X ((m,0),z)
    have hy : Y = -slipField m := by simp [Y,X]
    change 0 < Q (removeSpin g n Y) (0*t) + spin g (.free n) Y ^ 2
    rw [zero_mul]
    by_contra! h
    have hs : spin g (.free n) Y = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [h,hnn (removeSpin g n Y),sq_nonneg (spin g (.free n) Y)]
    have he : removeSpin g n Y = Y := by ext <;> simp [removeSpin,hs]
    rw [he,hs] at h
    have hh := hstrict Y hs (by linarith)
    apply hm
    funext e
    have he' := hh e e.property
    rw [hy,Pi.neg_apply,slipField_on,neg_eq_zero] at he'
    exact Periodic.phys_injective g (he'.trans (map_zero _).symm)
  have hh (v : SlipSpace g n × ℝ) z (r : ℝ) : P (r • v,z) = r^2 * P (v,z) := by
    have he : X (r • v,z) = r • X (v,z) := by
      simp [X,smul_sub,slipField_smul,mul_smul]
    simp only [P,he,show (r • v).2 = r*v.2 from rfl,remove_smul,spin_smul,
      mul_assoc,hscale,mul_pow,mul_add]
  obtain ⟨c,K,hc,hm⟩ := uniform_lower P hp hpos hh
  refine ⟨c,K+(1:ℝ)^2,hc,fun p hz hw => ?_⟩
  have hl := hm (realSlip p.1) p.2 (norm_cell hz)
  simp only [realSlip_norm,P,X,W,slipField_eq,one_smul,sub_sub_cancel,one_mul] at hl
  change spin g (.free n) (field g n p) ∈ Set.Ico 0 (1:ℝ) at hw
  change _ ≤ Q (removeSpin g n (field g n p)) t
  linarith only [hl,pow_le_pow_left₀ hw.1 hw.2.le 2]

lemma lower_nn (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (hw : 0 < w₀) (F : Strain)
    (X : Field) : 0 ≤ lowerEnergy g (.free n) (springs g ν) w₀ F X 0 := by
  simp only [lowerEnergy,springs,localElastic,zero_mul,zero_pow (by decide : 2 ≠ 0),
    zero_div,add_zero]
  exact add_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg hw.le (sq_nonneg' _))

theorem strict_lower (hn : 0 < n) (hν : springOK g ν) (hw : 0 < w₀) (F : Strain) :
    StrictSection g n (lowerEnergy g (.free n) (springs g ν) w₀ F) := by
  intro X hs h
  have hh := le_antisymm h (lower_nn g n ν hw F X)
  have he : 0 ≤ localElastic g (.free n) (springs g ν) X :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hq (x : T) (i : Dir) : 0 ≤ w₀ * sq (circuit X x i) := mul_nonneg hw.le (sq_nonneg' _)
  have hc (x : T) : 0 ≤ ∑ i ∈ triangles g, w₀ * sq (circuit X x i) :=
    sum_nonneg fun i _ => hq x i
  simp only [lowerEnergy,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hh
  obtain ⟨hel,hcurl⟩ := (add_eq_zero_iff_of_nonneg he (sum_nonneg fun x _ => hc x)).mp hh
  have hbox : Closed g n X := by
    intro x hx i hi
    have hx' := (sum_eq_zero_iff_of_nonneg fun x _ => hc x).mp hcurl x hx
    have hi' := (sum_eq_zero_iff_of_nonneg fun i _ => hq x i).mp hx' i hi
    exact sq_eq_zero.mp ((mul_eq_zero.mp hi').resolve_left hw.ne')
  apply rigid_section hn _ hbox hs
  intro e he
  let k := if g = .tri then (fun _ : Dir => (1 : ℝ)) else ν
  have hk : 0 < k e.2 := by
    cases g
    · simp [k]
    · exact hν rfl _
  change (∑ j ∈ active g n, projection g k j.2 (X j)^2) / 2 = 0 at hel
  have hh := (div_eq_zero_iff.mp hel).resolve_right (by norm_num)
  have hp := sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hh e he)
  have hpos : 0 < sq (vector g e.2) := by
    refine lt_of_le_of_ne (sq_nonneg' _) fun hz => ?_
    apply coord_rotation g e.2
    change J (vector g e.2) = 0
    rw [sq_eq_zero.mp hz.symm]; simp [J]
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hp).resolve_right (sqrt_pos.mpr hpos).ne')).resolve_left
    (sqrt_pos.mpr hk).ne'

theorem lower (hn : 0 < n) (hν : springOK g ν) (hw : 0 < w₀) (F : Strain) (t : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Sample g n, p.2 ∈ cell _ → p ∈ window g (.free n) →
      c * ‖p.1‖^2 - K ≤ lowerEnergy g (.free n) (springs g ν) w₀ F (proj g n p) t :=
  window_lower (lowerEnergy g (.free n) (springs g ν) w₀ F)
    (fun X t => lower_cont g (.free n) (springs g ν) w₀ F (X := X) (t := t))
    (lower_smul g (.free n) (springs g ν) w₀ F)
    (lower_nn g n ν hw F) (strict_lower hn hν hw F) t

end Orientation.Ext.Free

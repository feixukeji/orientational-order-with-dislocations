import Orientation.Square.Gibbs.Kernel
import Mathlib.MeasureTheory.Function.Floor

/-! The square rotation changes the raw field by a skew affine gradient.
Both diagonal slips are adjusted by the same integer vertex winding. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Square.Gibbs

def rotDisp (t : ℝ) (x : T) := t • J (point .square x)

def wind (t : ℝ) (s : Config) (x : T) : T :=
  (⌊(s.1 x + rotDisp t x).1⌋,⌊(s.1 x + rotDisp t x).2⌋)

lemma rotate_vertex (t : ℝ) (s : Config) (x : T) :
    (Ext.rotate .square t s).1 x =
      s.1 x + rotDisp t x - point .square (wind t s x) := rfl

lemma rotate_slip (t : ℝ) (s : Config) :
    (Ext.rotate .square t s).2 = s.2 - inc (wind t s) := by
  funext e
  simp [Ext.rotate,dirs]
  rfl

lemma raw_rotate (t : ℝ) (s : Config) (e : Bond) :
    raw .square (Ext.rotate .square t s) e = raw .square s e + t • R .square e := by
  have hp : phys .square = id := rfl
  simp only [raw,rotate_slip,inc,rotate_vertex,Pi.sub_apply,point_sub,rotDisp,
    point_add,hp,id_eq,R,vector]
  ext <;> simp [J] <;> ring

lemma project_rotate (ν : Dir → ℝ) (t : ℝ) (s : Config) (e : Bond) :
    projection .square ν e.2 (raw .square (Ext.rotate .square t s) e) =
      projection .square ν e.2 (raw .square s e) := by
  rw [raw_rotate,projection,projection]
  have he (v u : V) : dot v (u + t • J v) = dot v u := by simp [dot,J]; ring
  rw [R,he]

lemma circuit_rotate (t : ℝ) (s : Config) (x : T) (i : Dir) :
    circuit (Ext.rotate .square t s).2 x i = circuit s.2 x i := by
  rw [rotate_slip,circuit_sub,Ext.circuit_inc,sub_zero]

lemma allowed_rotate {w : Core} {s : Config} (hs : allowed .square w s) (t : ℝ) :
    allowed .square w (Ext.rotate .square t s) := by
  refine ⟨fun x => ?_,by simp [dirs],fun x i hi => by rw [circuit_rotate]; exact hs.2.2 x i hi⟩
  let v := s.1 x + rotDisp t x
  exact ⟨⟨Int.fract_nonneg v.1,Int.fract_lt_one v.1⟩,⟨Int.fract_nonneg v.2,Int.fract_lt_one v.2⟩⟩

lemma weight_rotate (Λ : Region) (ν : Dir → ℝ) (w : Core) (β t : ℝ) (s : Config) :
    weightAt Λ ν w β (Ext.rotate .square t s) = weightAt Λ ν w β s := by
  have hc : coreCost .square (.fixed Λ) w (Ext.rotate .square t s) =
      coreCost .square (.fixed Λ) w s := by
    simp only [coreCost,circuit_rotate]
  simp [weightAt,boltzmann,fixed_distortion,hc,localElastic,project_rotate]

lemma measurable_rotate (t : ℝ) : Measurable (Ext.rotate .square t) := by
  have hw (x : T) : Measurable (fun s : Config => wind t s x) := by
    unfold wind
    fun_prop
  have hcast : Measurable (point .square) := measurable_of_countable _
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    change Measurable fun s => s.1 x + rotDisp t x - point .square (wind t s x)
    exact (((measurable_pi_apply x).comp measurable_fst).add measurable_const).sub
      (hcast.comp (hw x))
  · apply Measurable.of_eval
    intro e
    change Measurable fun s => (Ext.rotate .square t s).2 e
    simp only [rotate_slip,Pi.sub_apply,inc]
    exact ((measurable_pi_apply e).comp measurable_snd).sub ((hw (e.1+step e.2)).sub (hw e.1))

private lemma unit_dir (Λ : Region) (x : T) (e : Bond)
    (he : e ∈ unitStar .square (.fixed Λ) x) : sq (R .square e) = 1 := by
  change e ∈ starAt {0,1} x at he
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
  simp only [mem_insert,mem_singleton] at hi he
  rcases he with rfl|rfl <;> rcases hi with rfl|rfl <;> norm_num [sq,R,J,dot]

lemma omega_rotate (Λ : Region) (x : T) (t : ℝ) (s : Config) :
    Ext.omega .square (.fixed Λ) x (Ext.rotate .square t s) =
      Ext.omega .square (.fixed Λ) x s + t := by
  let A := unitStar .square (.fixed Λ) x
  have hn : A.Nonempty := ⟨(x,0),by
    change (x,(0:Dir)) ∈ starAt {0,1} x
    exact mem_biUnion.mpr ⟨0,by simp,by simp⟩⟩
  have hp : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
  have he (e : Bond) (he : e ∈ A) :
      dot (R .square e) (raw .square (Ext.rotate .square t s) e) =
        dot (R .square e) (raw .square s e) + t := by
    rw [raw_rotate]
    have hu := unit_dir Λ x e he
    unfold sq dot at hu
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [congrArg (fun z => t*z) hu]
  simp only [Ext.omega,fixed_distortion]
  rw [sum_congr (s₁ := A) rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ hp]

lemma cont_orient (Λ : Region) (x : T) :
    Continuous (orient .square (.fixed Λ) x) := by
  unfold orient Ext.omega
  simp only [fixed_distortion]
  have he (e : Bond) : Continuous (fun s => dot (R .square e) (raw .square s e)) :=
    (continuous_const.mul (cont_raw e).fst).add (continuous_const.mul (cont_raw e).snd)
  exact Real.continuous_cos.comp (continuous_const.mul
    ((continuous_finsetSum _ (fun e _ => he e)).div_const _))

lemma orient_flip (Λ : Region) (x : T) (s : Config) :
    orient .square (.fixed Λ) x (Ext.rotate .square (π/4) s) =
      -orient .square (.fixed Λ) x s := by
  rw [orient,orient,omega_rotate,show symmetry .square = 4 from rfl,
    show 4 * (Ext.omega .square (.fixed Λ) x s + π/4) =
      4 * Ext.omega .square (.fixed Λ) x s + π by ring,cos_add_pi]

theorem breaks_rotation {μ : Measure Config}
    (h : 0 < ∫ s, orient .square (.fixed ∅) 0 s ∂μ) :
    μ.map (Ext.rotate .square (π/4)) ≠ μ := by
  intro hfix
  have hi := integral_map ((measurable_rotate (π/4)).aemeasurable (μ := μ))
    (cont_orient ∅ 0).measurable.aestronglyMeasurable
  simp_rw [orient_flip] at hi
  rw [hfix,integral_neg] at hi
  linarith

end Orientation.Ext.Square.Gibbs

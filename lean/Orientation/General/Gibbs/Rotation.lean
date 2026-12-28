import Orientation.General.Gibbs.Variation
import Orientation.Periodic.Primitive
import Orientation.Rotation

/-! Rotation on vertex representatives and physical fields. The skew
zero mode annihilates the full convolution. For a local energy, it is
the difference between two interior updates that is invariant. -/
noncomputable section
open MeasureTheory Real Finset
open Orientation.Ext.Periodic (physical dir0 dir1 dir2)
namespace Orientation.Ext.Range.Gibbs

variable {g : Geometry} {K : Kernel} {Λ : Region}

def rotDisp (g : Geometry) (t : ℝ) (x : T) : V :=
  let r := t • J (point g x)
  if g = .tri then latticeCoords r else r

def wind (g : Geometry) (t : ℝ) (s : Config) (x : T) : T :=
  (⌊(s.1 x + rotDisp g t x).1⌋,⌊(s.1 x + rotDisp g t x).2⌋)

lemma rotate_vertex (g : Geometry) (t : ℝ) (s : Config) (x : T) :
    (Ext.rotate g t s).1 x =
      s.1 x + rotDisp g t x - Periodic.embed (wind g t s x) := rfl

lemma phys_rotate (g : Geometry) (t : ℝ) (s : Config) (x : T) :
    phys g ((Ext.rotate g t s).1 x) =
      phys g (s.1 x) + t • J (point g x) - point g (wind g t s x) := by
  have he : physical g (rotDisp g t x) = t • J (point g x) := by
    cases g
    · exact cart_latticeCoords _
    · rfl
  rw [rotate_vertex]
  change physical g (_ - _) = _
  rw [map_sub,map_add,he]
  rfl

lemma rotate_slip (g : Geometry) (t : ℝ) (s : Config) (e : Bond) :
    (Ext.rotate g t s).2 e = if e.2 ∈ dirs g then s.2 e - inc (wind g t s) e else 0 := rfl

lemma rotate_dummy (g : Geometry) (t : ℝ) (s : Config) (e : Bond) (he : e.2 ∉ dirs g) :
    (Ext.rotate g t s).2 e = 0 := by simp [rotate_slip,he]

lemma raw_rotate (t : ℝ) (s : Config) (e : Bond) (he : e.2 ∈ dirs g) :
    raw g (Ext.rotate g t s) e = raw g s e + t • R g e := by
  have ha (u v : V) : J (u+v) = J u + J v := by ext <;> simp [J,add_comm]
  simp only [raw,rotate_slip,he,↓reduceIte,inc,phys_rotate,point_add,point_sub,
    ha,smul_add,R,vector]
  abel

lemma circuit_rotate (t : ℝ) (s : Config) (x : T) (i : Dir) (hi : i ∈ triangles g) :
    circuit (Ext.rotate g t s).2 x i = circuit s.2 x i := by
  have he : circuit (Ext.rotate g t s).2 x i = circuit (s.2-inc (wind g t s)) x i := by
    cases g <;> fin_cases i <;> norm_num [triangles] at hi <;>
      norm_num [circuit,rotate_slip,dirs]
  rw [he,circuit_sub,Ext.circuit_inc,sub_zero]

lemma allowed_rotate {w : Core} {s : Config} (hs : allowed g w s) (t : ℝ) :
    allowed g w (Ext.rotate g t s) := by
  refine ⟨fun x => ?_,rotate_dummy g t s,fun x i hi => ?_⟩
  · let v := s.1 x + rotDisp g t x
    exact ⟨⟨Int.fract_nonneg v.1,Int.fract_lt_one v.1⟩,⟨Int.fract_nonneg v.2,Int.fract_lt_one v.2⟩⟩
  · rw [circuit_rotate t s x i hi]; exact hs.2.2 x i hi

lemma core_rotate (g : Geometry) (Λ : Region) (w : Core) (t : ℝ) (s : Config) :
    coreCost g (.fixed Λ) w (Ext.rotate g t s) = coreCost g (.fixed Λ) w s :=
  sum_congr rfl fun x _ => sum_congr rfl fun i hi => congrArg w (circuit_rotate t s x i hi)

lemma measurable_rotate (g : Geometry) (t : ℝ) : Measurable (Ext.rotate g t) := by
  have hw (x : T) : Measurable (fun s : Config => wind g t s x) := by
    unfold wind
    fun_prop
  have hcast : Measurable Periodic.embed := measurable_of_countable _
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    change Measurable fun s => s.1 x + rotDisp g t x - Periodic.embed (wind g t s x)
    exact (((measurable_pi_apply x).comp measurable_fst).add measurable_const).sub
      (hcast.comp (hw x))
  · apply Measurable.of_eval
    intro e
    change Measurable fun s => (Ext.rotate g t s).2 e
    simp only [rotate_slip,inc]
    split
    · exact ((measurable_pi_apply e).comp measurable_snd).sub ((hw (e.1+step e.2)).sub (hw e.1))
    · exact measurable_const

lemma convolve_rotate (hk : stable g K) (t : ℝ) (s : Config) (e : Bond)
    (he : e.2 ∈ dirs g) :
    convolve g K (raw g (Ext.rotate g t s)) e = convolve g K (raw g s) e := by
  let F : Strain := Matrix.of fun i j => if i = j then 0 else if i = 0 then -t else t
  have hf : ∀ i j, F i j = - F j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [F]
  have ha (f : Bond) (hi : f.2 ∈ dirs g) :
      (raw g (Ext.rotate g t s) - raw g s) f = affine g F f.2 := by
    rw [Pi.sub_apply,raw_rotate _ _ _ hi,add_sub_cancel_left]
    ext <;> simp [R,J,affine,action,F]
  apply sub_eq_zero.mp
  rw [← convolve_sub,convolve_congr g K e (Y := fun f => affine g F f.2) ha]
  exact stress_skew hk F hf _ he

def elasticAt (g : Geometry) (Λ : Region) (K : Kernel) (s : Config) :=
  localElastic g (.fixed Λ) (.quadratic K) (raw g s)

theorem rotation_variation (hk : stable g K) (t : ℝ) {s y : Config}
    (he : SameExterior g Λ (raw g y) (raw g s)) :
    elasticAt g Λ K (Ext.rotate g t y) - elasticAt g Λ K (Ext.rotate g t s) =
      elasticAt g Λ K y - elasticAt g Λ K s := by
  have hr : SameExterior g Λ (raw g (Ext.rotate g t y)) (raw g (Ext.rotate g t s)) := by
    intro e hi hm
    rw [raw_rotate _ _ _ hi,raw_rotate _ _ _ hi,he e hi hm]
  unfold elasticAt
  rw [local_variation hk hr,local_variation hk he]
  refine sum_congr rfl fun e hm => ?_
  have hi := bond_dir hm
  rw [increment,increment,convolve_rotate hk t y e hi,convolve_rotate hk t s e hi,
    raw_rotate _ _ e hi,raw_rotate _ _ e hi,add_sub_add_right_eq_sub]

/-- This positive multiplier depends on the exterior but not on the draw.
It is the same for the numerator and denominator of the kernel. -/
def rotationFactor (g : Geometry) (Λ : Region) (K : Kernel) (β t : ℝ) (s : Config) :=
  exp (-β * (elasticAt g Λ K (Ext.rotate g t s) - elasticAt g Λ K s))

lemma weight_rotate (hk : stable g K) (w : Core) (β t : ℝ) (s : Config) (p : FixedDraw g Λ) :
    weightAt g Λ K w β (Ext.rotate g t (fill g Λ s p)) =
      rotationFactor g Λ K β t s * dens g Λ K w β s p := by
  have hh := rotation_variation hk t (outer_raw s p)
  unfold elasticAt at hh
  rw [dens_eq]
  simp only [rotationFactor,elasticAt,weightAt,boltzmann,fixed_distortion,core_rotate,
    zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
  split
  · rw [mul_zero]
  · rw [← exp_add]
    congr 1
    linarith only [congrArg (fun r => (-β)*r) hh]

private lemma unit_dir (Λ : Region) (x : T) (e : Bond)
    (he : e ∈ unitStar g (.fixed Λ) x) : e.2 ∈ dirs g ∧ sq (R g e) = 1 := by
  let I : Finset Dir := if g = .tri then {0,1,2} else {0,1}
  change e ∈ starAt I x at he
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
  have hu : i ∈ dirs g ∧ sq (J (vector g i)) = 1 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    cases g <;> fin_cases i <;> norm_num [I] at hi <;>
      norm_num [dirs,vector,point,phys,cart,a,b,sq,dot,J] <;> nlinarith
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl <;> exact hu

lemma omega_rotate (g : Geometry) (Λ : Region) (x : T) (t : ℝ) (s : Config) :
    Ext.omega g (.fixed Λ) x (Ext.rotate g t s) = Ext.omega g (.fixed Λ) x s + t := by
  let A := unitStar g (.fixed Λ) x
  have hn : A.Nonempty := ⟨(x,0),by
    cases g <;> simp [A,unitStar,starAt]⟩
  have hp : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
  have he (e : Bond) (he : e ∈ A) :
      dot (R g e) (raw g (Ext.rotate g t s) e) = dot (R g e) (raw g s e) + t := by
    obtain ⟨hi,hu⟩ := unit_dir (g := g) Λ x e he
    rw [raw_rotate t s e hi]
    unfold sq dot at hu
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [congrArg (fun z => t*z) hu]
  simp only [Ext.omega,fixed_distortion]
  rw [sum_congr (s₁ := A) rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ hp]

lemma cont_orient (g : Geometry) (Λ : Region) (x : T) :
    Continuous (orient g (.fixed Λ) x) := by
  unfold orient Ext.omega
  simp only [fixed_distortion]
  have he (e : Bond) : Continuous (fun s => dot (R g e) (raw g s e)) :=
    (continuous_const.mul (cont_raw g e).fst).add (continuous_const.mul (cont_raw g e).snd)
  exact Real.continuous_cos.comp (continuous_const.mul
    ((continuous_finsetSum _ (fun e _ => he e)).div_const _))

lemma orient_flip (g : Geometry) (Λ : Region) (x : T) (s : Config) :
    orient g (.fixed Λ) x (Ext.rotate g (π/symmetry g) s) =
      -orient g (.fixed Λ) x s := by
  have hs : symmetry g ≠ 0 := by cases g <;> norm_num [symmetry]
  rw [orient,orient,omega_rotate,mul_add,mul_div_cancel₀ _ hs,cos_add_pi]

theorem breaks_rotation {μ : Measure Config}
    (h : 0 < ∫ s, orient g (.fixed ∅) 0 s ∂μ) :
    μ.map (Ext.rotate g (π/symmetry g)) ≠ μ := by
  intro hfix
  have hi := integral_map ((measurable_rotate g (π/symmetry g)).aemeasurable (μ := μ))
    (cont_orient g ∅ 0).measurable.aestronglyMeasurable
  simp_rw [orient_flip] at hi
  rw [hfix,integral_neg] at hi
  linarith

end Orientation.Ext.Range.Gibbs

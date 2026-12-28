import Orientation.StatementExtensions
import Orientation.Geometry
import Orientation.Tails

/-! Regularity of the finite-dimensional weights, including the hard constraints. -/
noncomputable section
open MeasureTheory Real
namespace Orientation.Ext

variable {g : Geometry} {D : Domain} {L : Law} {w : Core} {β : ℝ}

theorem density_nn (g : Geometry) (D : Domain) (L : Law) (w : Core)
    (β : ℝ) (F : Strain) (t : ℝ) (s : Config) (p : Draw g D) :
    0 ≤ density g D L w β F t s p := by
  simp only [density,boltzmann]
  split <;> positivity

lemma phys_cont (g : Geometry) : Continuous (phys g) := by
  cases g
  · change Continuous (fun z : V => (z.1 + z.2 / 2, √3 * z.2 / 2))
    fun_prop
  · exact continuous_id

lemma raw_cont (g : Geometry) (D : Domain) (s : Config) (m : Slips g D) (e : Bond) :
    Continuous fun z => raw g (install g D s (m,z)) e := by
  have hu (x : T) : Continuous fun z : Disp (mobile D) =>
      phys g ((install g D s (m,z)).1 x) := by
    apply (phys_cont g).comp (f := fun z => (install g D s (m,z)).1 x)
    unfold install
    dsimp
    split <;> fun_prop
  exact ((hu _).sub (hu _)).sub (continuous_const
    (y := point g ((install g D s (m,0)).2 e)))

lemma angle_cont (g : Geometry) (D : Domain) (s : Config) (m : Slips g D) :
    Continuous fun z => angle g D (install g D s (m,z)) := by
  suffices Continuous (fun z => spin g D (raw g (install g D s (m,z)))) by
    cases D
    · exact continuous_const
    · exact this
    · exact this
  apply Continuous.div_const
  refine continuous_finsetSum _ fun e _ => ?_
  exact (((raw_cont g D s m e).fst.mul continuous_const).add
    ((raw_cont g D s m e).snd.mul continuous_const))

lemma window_measurable (g : Geometry) (D : Domain) : MeasurableSet (window g D) := by
  have hm : Measurable fun p => angle g D (install g D 0 p) :=
    measurable_from_prod_countable_right fun m => (angle_cont g D 0 m).measurable
  let r := match D with | .periodic n => period g n | _ => (1 : ℝ)
  have hh := hm (show MeasurableSet (Set.Ico (0 : ℝ) r) from measurableSet_Ico)
  cases D <;> exact hh

lemma distortion_cont (g : Geometry) (D : Domain) (s : Config) (m : Slips g D) (e : Bond) :
    Continuous fun z => distortion g D (install g D s (m,z)) e :=
  (raw_cont g D s m e).sub ((angle_cont g D s m).smul continuous_const)

lemma work_cont {α : Type} [TopologicalSpace α] (g : Geometry) (D : Domain) (L : Law)
    (F : Strain) {X : α → Field} (hX : ∀ e, Continuous fun z => X z e) :
    Continuous fun z => work g D L F (X z) := by
  cases L <;> simp only [work,projection,dot] <;> fun_prop

lemma elastic_cont {α : Type} [TopologicalSpace α] (g : Geometry) (D : Domain) (L : Law)
    {X : α → Field} (hX : ∀ e, Continuous fun z => X z e) :
    Continuous fun z => localElastic g D L (X z) := by
  cases L with
  | springs ν => simp only [localElastic,projection,dot]; fun_prop
  | quadratic K =>
    let Y (z : α) (e : Bond) := if e ∈ bonds g D then (1/2 : ℝ) • X z e else X z e
    have hY (e : Bond) : Continuous (fun z => Y z e) := by
      unfold Y
      split <;> fun_prop
    have hK (e : Bond) : Continuous (fun z => convolve g K (Y z) e) := by
      unfold convolve action
      fun_prop
    exact continuous_finsetSum _ fun e _ =>
      (((hX e).fst.mul (hK e).fst).add ((hX e).snd.mul (hK e).snd))

lemma density_cont (g : Geometry) (D : Domain) (L : Law) (w : Core)
    (β : ℝ) (F : Strain) (t : ℝ) (s : Config) (m : Slips g D) :
    Continuous fun z => density g D L w β F t s (m,z) := by
  let X := fun z => distortion g D (install g D s (m,z))
  let c := coreCost g D w (install g D s (m,0))
  change Continuous fun z => if c = ⊤ then (0 : ℝ) else
    exp (-β * (localElastic g D L (X z) + t * work g D L F (X z) +
      t^2 * bareTotal g D L F / 2 + c.toReal))
  split
  · exact continuous_const
  · have he := elastic_cont g D L (X := X) (distortion_cont g D s m)
    have hw := work_cont g D L F (X := X) (distortion_cont g D s m)
    exact (continuous_const.mul (((he.add (continuous_const.mul hw)).add
      continuous_const).add continuous_const)).rexp

lemma density_measurable (g : Geometry) (D : Domain) (L : Law) (w : Core)
    (β : ℝ) (F : Strain) (t : ℝ) (s : Config) :
    Measurable (density g D L w β F t s) :=
  measurable_from_prod_countable_right fun m => (density_cont g D L w β F t s m).measurable

lemma Normalized.integrable (h : Normalized g D L w β) (F : Strain) (t : ℝ) :
    Integrable (density g D L w β F t 0) (measure g D) := by
  simpa using (h F t).2 0

lemma Normalized.mass_pos (h : Normalized g D L w β) (F : Strain) (t : ℝ) :
    0 < mass g D L w β F t 0 := by
  have hp : 0 ≤ mass g D L w β F t 0 := integral_nonneg (density_nn _ _ _ _ _ _ _ _)
  exact hp.lt_of_ne fun he => (h F t).1.ne' (by rw [Z,← he,mul_zero])

lemma Normalized.jac_pos (h : Normalized g D L w β) : 0 < jacobian g D :=
  pos_of_mul_pos_left (h 0 0).1 (h.mass_pos _ _).le

end Orientation.Ext

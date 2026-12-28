import Orientation.Free.Geometry.Rigidity
import Orientation.Rotation

/-! Translation is pinned at zero. A physical displacement can be
restricted to the vertices and recentered there. Adding a rotation changes
spin by exactly its parameter and leaves the projected field unchanged. -/
noncomputable section
open Real Finset
open Orientation.Ext.Periodic (turn physical)
namespace Orientation.Ext.Free

abbrev Sample (g : Geometry) (n : ℕ) := Draw g (.free n)
abbrev Displacements (n : ℕ) := Disp (mobile (.free n))
abbrev fill (g : Geometry) (n : ℕ) := install g (.free n) 0
abbrev field (g : Geometry) (n : ℕ) (p : Sample g n) := raw g (fill g n p)
abbrev theta (g : Geometry) (n : ℕ) (p : Sample g n) := angle g (.free n) (fill g n p)
abbrev proj (g : Geometry) (n : ℕ) (p : Sample g n) := distortion g (.free n) (fill g n p)
def removeSpin (g : Geometry) (n : ℕ) (X : Field) : Field :=
  fun e => X e - spin g (.free n) X • R g e

variable {g : Geometry} {n : ℕ}

lemma turn_inc (g : Geometry) (e : Bond) : inc (turn g) e = R g e := by
  rw [inc,map_add,add_sub_cancel_left]; rfl

lemma remove_circuit (g : Geometry) (n : ℕ) (X : Field) (x : T) (i : Dir) :
    circuit (removeSpin g n X) x i = circuit X x i := by
  have he : removeSpin g n X = X - spin g (.free n) X • inc (turn g) := by
    funext e; simp only [removeSpin,Pi.sub_apply,Pi.smul_apply,turn_inc]
  rw [he,circuit_sub,circuit_smul,circuit_inc,smul_zero,sub_zero]

lemma remove_spin (g : Geometry) (hn : 0 < n) (X : Field) :
    spin g (.free n) (removeSpin g n X) = 0 := by
  rw [spin_shift (g := g) hn (X := X) (t := -spin g (.free n) X)
    (by intro e _; simp [removeSpin,sub_eq_add_neg]),add_neg_cancel]

lemma spin_inc_add (g : Geometry) (n : ℕ) (X Y : Field) (r : ℝ) {Z : Field}
    (h : ∀ e ∈ active g n, Z e = r • X e + Y e) :
    spin g (.free n) Z = r * spin g (.free n) X + spin g (.free n) Y := by
  have he (e : Bond) (he : e ∈ bonds g (.free n)) :
      dot (Z e) (R g e) = r * dot (X e) (R g e) + dot (Y e) (R g e) := by
    rw [h e he]; simp [dot]; ring
  rw [spin,spin,spin,sum_congr rfl he,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

lemma remove_shift (hn : 0 < n) {X Y : Field} {r : ℝ}
    (h : ∀ e ∈ active g n, Y e = X e + r • R g e) (e : Bond) (he : e ∈ active g n) :
    removeSpin g n Y e = removeSpin g n X e := by
  simp only [removeSpin,h e he,spin_shift hn h,add_smul]; abel

def coords (g : Geometry) (v : V) := if g = .tri then latticeCoords v else v

lemma phys_coords (g : Geometry) (v : V) : physical g (coords g v) = v := by
  cases g
  · exact cart_latticeCoords v
  · rfl

def shiftDraw (g : Geometry) (n : ℕ) (U : T → V) (t : ℝ) : Sample g n :=
  (0,fun x => t • coords g (U x - U 0))

lemma shift_vertex (p : Sample g n) (U : T → V) (t : ℝ) {x : T} (hx : x ∈ vertices n) :
    phys g ((fill g n (shiftDraw g n U t + p)).1 x) =
      t • (U x - U 0) + phys g ((fill g n p).1 x) := by
  by_cases hz : x = 0
  · simp [hz,fill,install,mobile,reduce]
  have hm : x ∈ mobile (.free n) := mem_erase.mpr ⟨hz,hx⟩
  simp only [fill,install,reduce,hm,↓reduceDIte,Prod.snd_add,Pi.add_apply,shiftDraw]
  change physical g (_ + _) = _ + physical g _
  rw [map_add,map_smul,phys_coords]

lemma shift_slips (p : Sample g n) (U : T → V) (t : ℝ) :
    (fill g n (shiftDraw g n U t + p)).2 = (fill g n p).2 := by
  simp [fill,install,shiftDraw]

lemma shift_raw (p : Sample g n) (U : T → V) (t : ℝ) (e : Bond) (he : e ∈ active g n) :
    field g n (shiftDraw g n U t + p) e = t • inc U e + field g n p e := by
  obtain ⟨h₀,_,h₁⟩ := (active_iff e).mp he
  simp only [field,raw,inc,shift_slips,shift_vertex p U t h₀,shift_vertex p U t h₁,smul_sub]
  abel

lemma shift_angle (p : Sample g n) (U : T → V) (t : ℝ) :
    theta g n (shiftDraw g n U t + p) = t * spin g (.free n) (inc U) + theta g n p :=
  spin_inc_add g n (inc U) (field g n p) t (shift_raw p U t)

def rotation (g : Geometry) (n : ℕ) (t : ℝ) := shiftDraw g n (turn g) t

lemma rotation_raw (p : Sample g n) (t : ℝ) (e : Bond) (he : e ∈ active g n) :
    field g n (rotation g n t + p) e = field g n p e + t • R g e := by
  rw [rotation,shift_raw _ _ _ _ he,turn_inc,add_comm]

lemma rotation_angle (hn : 0 < n) (p : Sample g n) (t : ℝ) :
    theta g n (rotation g n t + p) = theta g n p + t :=
  spin_shift hn (rotation_raw p t)

lemma rotation_proj (hn : 0 < n) (p : Sample g n) (t : ℝ) (e) (he : e ∈ active g n) :
    proj g n (rotation g n t + p) e = proj g n p e :=
  remove_shift hn (rotation_raw p t) e he

theorem slice_unique (hn : 0 < n) (p : Sample g n) :
    ∃! t : ℝ, theta g n (rotation g n t + p) = 0 := by
  simp_rw [rotation_angle hn]
  exact ⟨-theta g n p,add_neg_cancel _,fun t ht => by linarith⟩

lemma slice_field (p : Sample g n) (e) (he : e ∈ active g n) :
    field g n (rotation g n (-theta g n p) + p) e = proj g n p e := by
  rw [rotation_raw _ _ _ he,neg_smul,← sub_eq_add_neg]
  rfl

private lemma dot_sum {ι : Type} (s : Finset ι) (v : V) (f : ι → V) :
    dot v (∑ x ∈ s, f x) = ∑ x ∈ s, dot v (f x) := by
  let d : V →+ ℝ := { toFun := dot v
                      map_zero' := by simp [dot]
                      map_add' := by intros; simp [dot]; ring }
  exact map_sum d _ _

private lemma endpoint (U : T → V) (h0 : U 0 = 0) (v : V) {x : T} (hx : x ∈ vertices n) :
    ∑ y ∈ mobile (.free n), dot (U y) (if x = y then v else 0) = dot (U x) v := by
  have he (y) : dot (U y) (if x = y then v else 0) = if x = y then dot (U y) v else 0 := by
    split <;> simp [dot]
  simp_rw [he]
  rw [sum_ite_eq]
  by_cases hz : x = 0
  · simp [hz,h0,dot]
  · simp [show x ∈ mobile (.free n) from mem_erase.mpr ⟨hz,hx⟩]

theorem normal_pair (g : Geometry) (n : ℕ) (U : T → V) (h0 : U 0 = 0) :
    ∑ x ∈ mobile (.free n), dot (U x) (normal g (.free n) x) =
      ∑ e ∈ active g n, dot (inc U e) (R g e) := by
  have hs (v w z : V) : dot v (w-z) = dot v w - dot v z := by simp [dot]; ring
  simp only [normal,dot_sum,hs]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨ht,_,hh⟩ := (active_iff e).mp he
  rw [sum_sub_distrib,endpoint U h0 _ hh,endpoint U h0 _ ht]
  simp [inc,dot]; ring

theorem normal_pos (g : Geometry) (hn : 0 < n) :
    0 < ∑ x ∈ mobile (.free n), sq (normal g (.free n) x) := by
  refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg' _) ?_
  intro hz
  have he := normal_pair g n (turn g) (map_zero _)
  have h0 : (∑ x ∈ mobile (.free n), dot (turn g x) (normal g (.free n) x)) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [sq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg' _).mp hz.symm x hx)]
    simp [dot]
  simp only [turn_inc,h0] at he
  exact (rot_pos g hn).ne he

lemma jacobian_pos (g : Geometry) (hn : 0 < n) : 0 < jacobian g (.free n) := by
  exact mul_pos (by split <;> positivity)
    (div_pos (sqrt_pos.mpr (normal_pos g hn)) (rot_pos g hn))

end Orientation.Ext.Free

import Orientation.General.Box.Joint
import Orientation.Square.Korn
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Extend a phase from the image of an integer circulation map.
No surjectivity is assumed: in particular the torus need not have a
lift for nonneutral charges. The sign convention is that of `Joint.probe`. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid

private abbrev Circle := AddCircle (2*π : ℝ)
private def quotientPhase : ℝ →+ Circle := QuotientAddGroup.mk' _

private lemma phase_factor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (Q : A →+ B) (L : A →+ ℝ)
    (h : ∀ m, Q m = 0 → ∃ j : ℤ, L m = j * (2*π)) :
    ∃ P : B →+ Circle, ∀ m, P (Q m) = quotientPhase (L m) := by
  let l := quotientPhase.comp L
  have he {m n : A} (he : Q m = Q n) : l m = l n := by
    obtain ⟨j,hj⟩ := h (m-n) (by rw [map_sub,he,sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (AddCircle.coe_eq_zero_iff (2*π)).mpr ⟨j,by rw [zsmul_eq_mul,hj]⟩
  choose r hr using fun b : Q.range => (show ∃ a, Q a = b.val from b.property)
  let R : Q.range →+ Circle :=
    { toFun := fun b => l (r b)
      map_zero' := (he (show Q (r 0) = Q 0 by rw [hr,map_zero]; rfl)).trans (map_zero _)
      map_add' := fun b c =>
        (he (show Q (r (b+c)) = Q (r b + r c) by rw [hr,map_add,hr,hr]; rfl)).trans (map_add _ _ _) }
  have hsurj : Function.Surjective quotientPhase := QuotientAddGroup.mk_surjective
  let _ : DivisibleBy Circle ℤ := hsurj.divisibleBy quotientPhase (fun a n => map_zsmul _ n a)
  obtain ⟨P,hP⟩ := (Module.Baer.of_divisible Circle).extension_property_addMonoidHom
    Q.range.subtype Subtype.val_injective R
  refine ⟨P,fun m => ?_⟩
  let b : Q.range := ⟨Q m,m,rfl⟩
  exact (DFunLike.congr_fun hP b).trans (he (show Q (r b) = Q m from hr b))

private lemma lattice_character (f : T →+ Circle) :
    ∃ v : V, ∀ z, f z = quotientPhase (-dot v (lat z)) := by
  have hsurj : Function.Surjective quotientPhase := QuotientAddGroup.mk_surjective
  obtain ⟨s,hs⟩ := hsurj (f a)
  obtain ⟨t,ht⟩ := hsurj (f b)
  refine ⟨-Square.invT (s,t),fun z => ?_⟩
  have he : -dot (-Square.invT (s,t)) (lat z) =
      z.1 • s + z.2 • t := by
    rw [show -dot (-Square.invT (s,t)) (lat z) =
      dot (cart (z.1,z.2)) (Square.invT (s,t)) by simp [dot,lat]; ring]
    rw [Square.invT_dot]
    simp [dot]
  rw [he,map_add,map_zsmul,map_zsmul,hs,ht,← map_zsmul,← map_zsmul,← map_add]
  congr 1
  ext <;> simp [a,b]

private def spike (S : Finset Face) (i : ↥S) : T →+ (↥S → T) where
  toFun v f := if f = i then v else 0
  map_zero' := by funext; simp
  map_add' u v := by funext; simp only [Pi.add_apply]; split <;> simp

private lemma represent_phase (S : Finset Face) (P : (↥S → T) →+ Circle) :
    ∃ h : Face → V, ∀ q : Face → T,
      P (fun f => q f) = quotientPhase (Joint.probe S h q) := by
  choose v hv using fun i : ↥S => lattice_character (P.comp (spike S i))
  let h := fun f => if hf : f ∈ S then v ⟨f,hf⟩ else 0
  refine ⟨h,fun q => ?_⟩
  have hsum : (fun f : ↥S => q f) = ∑ f : ↥S, spike S f (q f) := by
    funext x
    simp [Finset.sum_apply,spike]
  rw [hsum,map_sum]
  change _ = quotientPhase (∑ f ∈ S, -dot (h f) (lat (q f)))
  rw [map_sum,← sum_attach S]
  exact sum_congr rfl fun f _ => by simpa [h] using hv f (q f)

theorem extend_probe {A : Type} [AddCommGroup A] (S : Finset Face)
    (q : A → Face → T) (Q : A →+ (↥S → T)) (hq : ∀ m f, Q m f = q m f)
    (L : A →+ ℝ) (h : ∀ m, Q m = 0 → ∃ j : ℤ, L m = j * (2*π)) :
    ∃ v : Face → V, ∀ m, ∃ j : ℤ, L m = Joint.probe S v (q m) + j*(2*π) := by
  obtain ⟨P,hP⟩ := phase_factor Q L h
  obtain ⟨v,hv⟩ := represent_phase S P
  refine ⟨v,fun m => ?_⟩
  have he : quotientPhase (L m - Joint.probe S v (q m)) = 0 := by
    rw [map_sub,← hP,← hv,show Q m = fun f : ↥S => q m f from funext (hq m),sub_self]
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (2*π)).mp he
  rw [zsmul_eq_mul] at hj
  exact ⟨j,by linarith⟩

end Orientation.Ext.Grid

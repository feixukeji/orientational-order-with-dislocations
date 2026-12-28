import Orientation.General.Box.Waves.Primary
import Orientation.Square.Fourier.Combinations

/-! For each full square subdivision, the common phase at the center
multiplies the square boundary charge. All differences from that phase
form one test on the four local circuits. -/
noncomputable section
open Real Finset MeasureTheory
open Orientation.Ext.Square.Fourier (copies common_test slotWave correctionWave correction_le)
namespace Orientation.Ext.Grid

variable {G : Grid} {I : Finset Slot} {k : V} {ξ : Pol} {p : ℂ → ℝ}
  {L : Law} {w : Core} {β ε : ℝ}

def squarePart (G : Grid) (I : Finset Slot) (k : V) (ξ : Pol) (p : ℂ → ℝ) (s : Config) :=
  ∑ x ∈ cells G.dom, ∑ i ∈ I, dot (slotWave k ξ p i x) (charge .square s x i)

lemma square_re (G : Grid) (I : Finset Slot) (k : V) (ξ : Pol) (s : Config) :
    (amplitude .square G.dom I k ξ s).re = G.squarePart I k ξ Complex.re s := by
  simp only [amplitude,Fin.sum_univ_two,qHat,mul_sum,← sum_add_distrib,
    squarePart,Complex.re_sum,← mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  simp [slotWave,Free.polar,coord,dot]

lemma square_im (G : Grid) (I : Finset Slot) (k : V) (ξ : Pol) (s : Config) :
    (amplitude .square G.dom I k ξ s).im = G.squarePart I k ξ Complex.im s := by
  simp only [amplitude,Fin.sum_univ_two,qHat,mul_sum,← sum_add_distrib,
    squarePart,Complex.im_sum,← mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  simp [slotWave,Free.polar,coord,dot]

def slotCorrection (I : Finset Slot) (k : V) (ξ : Pol) (p : ℂ → ℝ) (e : Bond) : V :=
  if e.2.castSucc ∈ I then correctionWave k ξ p e.2.castSucc e.1 else 0

lemma charge_cast (s : Config) (x : T) (i : Dir) :
    charge .square s x i.castSucc = point .square (circuit s.2 x i) := by
  simp [charge,i.isLt]

lemma correction_sum (I : Finset Slot) (k : V) (ξ : Pol) (p : ℂ → ℝ) (s : Config) (x : T) :
    (∑ i ∈ I, dot (correctionWave k ξ p i x) (charge .square s x i)) =
      ∑ i ∈ triangles .square,
        dot (slotCorrection I k ξ p (x,i)) (point .square (circuit s.2 x i)) := by
  let f := fun i : Slot => dot (correctionWave k ξ p i x) (charge .square s x i)
  have hh : ∑ i ∈ I, f i = ∑ i : Slot, if i ∈ I then f i else 0 := by
    rw [← sum_filter]
    simp
  have hz : f (Fin.last 4) = 0 := by
    rw [show Fin.last 4 = (4 : Slot) from rfl]
    simp [f,correctionWave,dot]
  change ∑ i ∈ I, f i = _
  rw [hh,Fin.sum_univ_castSucc,hz,ite_self,add_zero]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.castSucc ∈ I
  · simp [slotCorrection,hi,f,charge_cast]
  · simp [slotCorrection,hi,dot]

lemma squarePart_decomp (G : Grid) (hI : I ∈ spectra .square)
    (k : V) (ξ : Pol) (p : ℂ → ℝ) (s : Config) :
    G.squarePart I k ξ p s =
      copies I * faceWork .square G.dom ∅ (Free.test .square k ξ p) s +
        G.slotWork .square (slotCorrection I k ξ p) s := by
  have hf : faceSites G.dom ∅ = cells G.dom := by unfold dom; split <;> rfl
  rw [squarePart,faceWork,hf,slotWork,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← correction_sum]
  change _ = copies I * dot (slotWave k ξ p 4 x) (charge .square s x 4) + _
  rw [← common_test hI s x (slotWave k ξ p 4 x),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [correctionWave,dot]
  ring

lemma correction_cost (G : Grid) (I : Finset Slot) (k : V) (ξ : Pol)
    (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) :
    ∑ x ∈ cells G.dom, ∑ i ∈ triangles .square, sq (slotCorrection I k ξ p (x,i)) ≤
      (1/4 : ℝ) * size G.dom * (sq k + correction G.dom) * ∑ i, ‖ξ i‖^2 := by
  have hn : 0 ≤ ∑ i, ‖ξ i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hk := sq_nonneg' k
  have h (x : T) (i : Dir) : sq (slotCorrection I k ξ p (x,i)) ≤
      sq k * (1/16) * ∑ j, ‖ξ j‖^2 := by
    unfold slotCorrection
    split
    · exact correction_le k ξ hp _ _
    · rw [sq_zero]
      positivity
  apply (sum_le_sum (s := cells G.dom) fun x _ =>
    sum_le_sum (s := triangles .square) fun i _ => h x i).trans
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,G.wave_card,
    show (triangles .square).card = 4 by simp [triangles,Dir]]
  push_cast
  have hc := G.wave_correction_nn
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (size G.dom)) hc) hn]

lemma correction_moment (hl : G.LocalBound .square L w β ε) (he : 0 ≤ ε)
    (I : Finset Slot) (k : V) (ξ : Pol) (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) :
    let f := G.slotWork .square (slotCorrection I k ξ p)
    Integrable (fun z => source .square G.dom L w β z * f (install .square G.dom 0 z)^2)
      (measure .square G.dom) ∧
    sample .square G.dom L w β 0 (fun s => f s ^ 2) ≤
      (1/4 : ℝ) * ε * size G.dom * (sq k + correction G.dom) * ∑ i, ‖ξ i‖^2 := by
  intro f
  obtain ⟨hi,hb⟩ := hl (slotCorrection I k ξ p)
  exact ⟨hi,hb.trans ((mul_le_mul_of_nonneg_left (G.correction_cost I k ξ hp) he).trans_eq
    (by ring))⟩

end Orientation.Ext.Grid

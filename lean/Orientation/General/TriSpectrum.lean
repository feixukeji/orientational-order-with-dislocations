import Orientation.General.TriBounds
import Orientation.Infinite.Net
import Orientation.Infinite

/-! The triangular spectrum in tail coordinates, with the two physical
triangle channels embedded in the common matrix type. -/
noncomputable section
open Finset MeasureTheory
namespace Orientation.Ext.Range

def project (s : Config) : State := (s.1,s.2 ∘ Square.bond)

lemma project_meas : Measurable project := by
  unfold project Function.comp
  fun_prop

lemma project_shift (z : T) : project ∘ Ext.shift z = Orientation.shift z ∘ project := by
  funext s
  refine Prod.ext rfl ?_
  funext e
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [project,Ext.shift,Orientation.shift,Function.comp,add_right_comm x z a]

lemma project_invariant {μ : Measure Config} (hi : ∀ z, μ.map (Ext.shift z) = μ) (z : T) :
    (μ.map project).map (Orientation.shift z) = μ.map project := by
  rw [Measure.map_map (Orientation.Infinite.cont_shift _).measurable project_meas,
    ← project_shift,← Measure.map_map project_meas (by unfold Ext.shift; fun_prop),hi]

lemma project_q (s : Config) (f : Face) :
    q (project s) f = circuit s.2 f.1 (if f.2 then 0 else 1) :=
  Square.curl_bond s.2 f

lemma probe_project {Λ : Region} (p : TriDraw Λ) (D : Finset Face) (h : Face → V) :
    faceTest D h (project (installed .tri Λ p)) = -probe (cut D h) p := by
  have he (f : Face) : q (project (installed .tri Λ p)) f = Joint.charge (toTri p) f :=
    (project_q _ _).trans (tri_charge _ _).symm
  let F := fun f => dot (cut D h f) (lat (Joint.charge (toTri p) f))
  rw [faceTest,probe,neg_neg]
  simp_rw [he]
  calc
    _ = ∑ f ∈ D, F f := sum_congr rfl fun f hf => by simp [F,cut,hf]
    _ = ∑ f ∈ D ∪ faces Λ, F f := sum_subset subset_union_left fun f _ hf => by
      simp [F,cut,hf,dot]
    _ = _ := (sum_subset subset_union_right fun f _ hf => by
      simp [F,Joint.charge_outside _ _ hf,dot]).symm

def index (i : Component) : Channel := (decide (i.1 = 0),i.2)
def pad (A : Spectral) : Spectrum := fun θ => Matrix.of fun i j =>
  if i.1.val < 2 ∧ j.1.val < 2 then A θ (index i) (index j) else 0

lemma channel_eq (x : T) (i : Component) (s : Config) :
    channel .tri x i s = if i.1.val < 2 then channelQ x (index i) (project s) else 0 := by
  obtain ⟨i,j⟩ := i
  fin_cases i <;> norm_num [channel,channelQ,index,project_q,charge] <;> rfl

lemma net_eq (A : Spectral) (k : V) :
    net .tri {0,1} (pad A) k = netSpectrum A k := by
  have h₀ : offset .tri 0 = center (0,true) := by
    ext <;> norm_num [offset,center,phys,lat,cart,a,b]
    ring
  have h₁ : offset .tri 1 = center (0,false) := by
    ext <;> norm_num [offset,center,phys,lat,cart,a,b]
    ring
  have hf : frequency .tri k = freq k := rfl
  ext i j : 1
  norm_num [net,pad,index,netSpectrum,h₀,h₁,hf,sum_insert]

theorem spectrum_project {μ : Measure Config} {C ε : ℝ}
    (hs : Orientation.InfiniteSpectrum (μ.map project) C ε) :
    Ext.InfiniteSpectrum .tri μ C ε := by
  obtain ⟨A,hi,hp,hc,hm⟩ := hs
  refine ⟨pad A,?_,?_,?_,?_⟩
  · intro i j
    simp only [pad,Matrix.of_apply]
    split
    · exact hi _ _
    · simp
  · intro θ n m
    simp only [pad,hp]
  · intro x i j
    simp only [channel_eq,pad,Matrix.of_apply]
    by_cases hi' : i.1.val < 2
    · by_cases hj' : j.1.val < 2
      · simp only [hi',hj',↓reduceIte,and_self]
        have hf (z : T) (u : Channel) : Measurable (channelQ z u) := by
          have hq := Orientation.Infinite.cont_q (z,u.1)
          exact (continuous_of_discreteTopology (f := fun t => coord (lat t) u.2)).comp hq
            |>.measurable
        exact (integral_map (μ := μ) project_meas.aemeasurable
          (((Complex.continuous_ofReal.measurable.comp (hf x (index i))).mul
            (Complex.continuous_ofReal.measurable.comp (hf 0 (index j)))).aestronglyMeasurable)).symm.trans
            (hc _ _ _)
      · simp [hj']
    · simp [hi']
  · filter_upwards [hm] with k hk
    intro I hI
    have he : I = {0,1} := mem_singleton.mp hI
    rw [he,net_eq]; exact hk

end Orientation.Ext.Range

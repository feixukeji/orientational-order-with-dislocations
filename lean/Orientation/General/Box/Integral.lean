import Orientation.General.Box.Kernel
import Orientation.General.Box.Moments

/-! Transfer from finite comparisons to the two Gibbs quotients. The
tests use real-valued representatives of the phases on both quotients. -/
noncomputable section
open Real Finset MeasureTheory
namespace Orientation.Ext.Grid

def Characteristic (G : Grid) (g : Geometry) (ν : Dir → ℝ) (w : Core) (β C ε : ℝ) : Prop :=
  ∀ (s : Bond → ℝ) (h u : Face → V) (H : ℝ), 0 ≤ H → G.Budget h H →
    exp (-G.price g β C ε s u H) ≤
      sample g G.dom (springs g ν) w β 0 (fun z => cos (G.signal g s h u z))

variable {G : Grid} {g : Geometry} {ν : Dir → ℝ} {w : Core} {w₀ β C ε H : ℝ}

lemma signal_measurable (G : Grid) (g : Geometry) (s : Bond → ℝ) (h u : Face → V) :
    Measurable (fun p => G.signal g s h u (G.fill g p)) := by
  apply measurable_from_prod_countable_right
  intro m
  have he (e : Bond) : Continuous fun z => dot (vector g e.2)
      (distortion g G.dom (G.fill g (m,z)) e) := by
    have hr := distortion_cont g G.dom 0 m e
    exact (continuous_const.mul hr.fst).add (continuous_const.mul hr.snd)
  let p : G.Sample g := (m,0)
  exact (((continuous_finsetSum (bonds g G.dom) fun e _ => continuous_const.mul (he e)).add
    (continuous_const (y := ∑ f ∈ G.F, -dot (h f) (lat (G.first g p f))))).add
      (continuous_const (y := ∑ f ∈ G.extra g, -dot (u f) (lat (G.second g p f))))).measurable

lemma signal_sub (s : Bond → ℝ) (h u : Face → V) (p q : G.Sample g) :
    G.signal g s h u (G.fill g (p-q)) =
      G.signal g s h u (G.fill g p) - G.signal g s h u (G.fill g q) := by
  have he (x y z : V) : dot x (y-z) = dot x y - dot x z := by simp [dot]; ring
  have hr : G.labelsAt g (p-q) = G.labelsAt g p - G.labelsAt g q := by
    funext f
    simp only [labelsAt,first_sub,Pi.sub_apply]
    split <;> simp
  simp only [signal_eq,extn_sub,hr,map_sub,second_sub,lat_sub,he,mul_sub,sum_sub_distrib]
  ring

lemma signal_congr (s : Bond → ℝ) (h u : Face → V) {x y : Config}
    (he : ∀ e ∈ bonds g G.dom, distortion g G.dom x e = distortion g G.dom y e)
    (hq : ∀ z ∈ box G.n, ∀ i ∈ triangles g, circuit x.2 z i = circuit y.2 z i) :
    G.signal g s h u x = G.signal g s h u y := by
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun e h' => by rw [he e h'])
    (sum_congr rfl fun f hf => ?_)) (sum_congr rfl fun f hf => ?_)
  · rw [hq _ (mem_product.mp hf).1 _ (by cases g <;> cases hj : f.2 <;> simp [triangles])]
  · cases g
    · simp [extra] at hf
    · rw [hq _ (mem_product.mp (show f ∈ G.F from hf)).1 _ (by simp [triangles])]

lemma normalized (G : Grid) (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β) :
    Normalized g G.dom (springs g ν) w β := by
  unfold dom
  split
  · exact Periodic.normalized_pos G.pos hν hw hb
  · exact Free.normalized_pos G.pos hν hw hb

theorem comparison (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β)
    (s : Bond → ℝ) (h u : Face → V) {r : ℝ}
    (hc : ∀ N : ℕ, ∀ p : Fin N → G.Sample g,
      Joint.Compare (fun i j => G.rho g ν w β (p i-p j))
        (fun i => G.signal g s h u (G.fill g (p i))) r) :
    exp (-r) ≤ sample g G.dom (springs g ν) w β 0 (fun z => cos (G.signal g s h u z)) := by
  obtain ⟨n,t,hn⟩ := G
  cases t
  · apply Free.comparison hn hν hw hb (signal_measurable ⟨n,false,hn⟩ g s h u) _
      (signal_sub (G := ⟨n,false,hn⟩) (g := g) s h u) hc
    intro v hv p
    exact signal_congr (G := ⟨n,false,hn⟩) s h u
      (fun e he => (Free.proj_gauge hn hv p e he).symm)
      (fun _ hx => Free.circuit_gauge hv p hx)
  · apply Periodic.comparison hn hν hw hb (signal_measurable ⟨n,true,hn⟩ g s h u) _
      (signal_sub (G := ⟨n,true,hn⟩) (g := g) s h u) hc
    intro v hv p
    have he := Periodic.proj_gauge hn hv p
    exact signal_congr (G := ⟨n,true,hn⟩) s h u
      (fun e h' => (he _ _ (mem_product.mp h').2).symm)
      (fun x _ i hi => (he.circuit_eq x i hi).symm)

theorem characteristic (hν : springOK g ν) :
    ∃ C c T : ℝ, 0 < C ∧ 0 < c ∧ 0 < T ∧
    ∀ w₀ w, coreOK g w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ G : Grid, G.Characteristic g ν w β C (C * exp (-c * min 1 w₀ * β)) := by
  obtain ⟨C,c,T,hC,hc,hT,ht⟩ := kernel_compare hν
  refine ⟨C,c,T,hC,hc,hT,?_⟩
  intro w₀ w hw β hb ht' G s h u H hH hh
  exact comparison hν hw hb s h u (ht _ _ hw _ hb ht' G s h u H hH hh)

lemma signal_scale (G : Grid) (g : Geometry) (h u : Face → V) (t : ℝ) (z : Config) :
    G.signal g 0 (t • h) (t • u) z = t * G.signal g 0 h u z := by
  have hv (x y : V) : dot (t • x) y = t * dot x y := by simp [dot]; ring
  simp only [signal,Pi.zero_apply,zero_mul,sum_const_zero,zero_add,Pi.smul_apply,hv,
    mul_add,mul_sum,mul_neg]

theorem Characteristic.moment (hc : G.Characteristic g ν w β C ε)
    (hn : Normalized g G.dom (springs g ν) w β) (he : 0 ≤ ε)
    (h u : Face → V) (hH : 0 ≤ H) (hh : ∀ t : ℝ, G.Budget (t • h) (t^2 * H)) :
    Integrable (fun p => G.rho g ν w β p * G.signal g 0 h u (G.fill g p) ^ 2)
      (measure g G.dom) ∧
    sample g G.dom (springs g ν) w β 0 (fun z => G.signal g 0 h u z ^ 2) ≤
      2 * (ε * (H + ∑ f ∈ G.extra g, sq (u f))) := by
  have hu : 0 ≤ ∑ f ∈ G.extra g, sq (u f) := sum_nonneg fun _ _ => sq_nonneg' _
  apply Ext.variance_of_cosine (μ := measure g G.dom) (ρ := G.rho g ν w β)
    (u := fun p => G.signal g 0 h u (G.fill g p))
    (density_measurable _ _ _ _ _ _ _ _) (hn.integrable 0 0)
    (density_nn _ _ _ _ _ _ _ _) (hn.mass_pos 0 0) (G.signal_measurable g 0 h u) (by positivity)
  intro t
  have ha := hc 0 (t • h) (t • u) _ (by positivity) (hh t)
  have hs (v : V) : sq (t • v) = t^2 * sq v := by simp [sq,dot]; ring
  simp only [signal_scale,price,Pi.zero_apply,Pi.smul_apply,hs,← mul_sum,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sum_const_zero,mul_zero,zero_add] at ha
  apply le_trans _ ha
  exact le_of_eq (congrArg exp (by ring))

end Orientation.Ext.Grid

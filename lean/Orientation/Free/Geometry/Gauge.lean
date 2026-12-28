import Orientation.Free.Geometry.Section
import Orientation.General.FixedIntegral

/-! A discrete group of pinned vertex shifts and integer rotations.
The unit rotation interval and the vertex cell give one representative. -/
noncomputable section
open MeasureTheory Finset
open scoped Pointwise
namespace Orientation.Ext.Free

variable {g : Geometry} {n : ℕ}

lemma fill_sub (p q : Sample g n) : fill g n (p-q) = fill g n p - fill g n q := by
  apply Prod.ext
  · funext x
    simp only [fill,install,Prod.fst_sub,Pi.sub_apply]
    split <;> simp
  · funext e
    simp only [fill,install,Prod.snd_sub,Pi.sub_apply]
    split <;> simp

lemma fill_zero (g : Geometry) (n : ℕ) : fill g n 0 = 0 := by
  simpa using fill_sub (0 : Sample g n) 0

lemma fill_neg (p : Sample g n) : fill g n (-p) = -fill g n p := by
  simpa [fill_zero] using fill_sub 0 p

lemma field_sub (p q : Sample g n) : field g n (p-q) = field g n p - field g n q := by
  have he (v w : V) : phys g (v-w) = phys g v - phys g w := map_sub (Periodic.physical g) _ _
  funext e
  simp only [field,fill_sub,raw,inc,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,he,point_sub]
  abel

lemma theta_sub (p q : Sample g n) : theta g n (p-q) = theta g n p - theta g n q := by
  change spin g (.free n) (field g n (p-q)) =
    spin g (.free n) (field g n p) - spin g (.free n) (field g n q)
  rw [field_sub,spin,spin,spin,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp [dot]; ring

lemma proj_sub (p q : Sample g n) : proj g n (p-q) = proj g n p - proj g n q := by
  have he (p : Sample g n) (e : Bond) :
      proj g n p e = field g n p e - theta g n p • R g e := rfl
  funext e
  simp only [he,field_sub,theta_sub,Pi.sub_apply,sub_smul]
  abel

lemma proj_zero (g : Geometry) (n : ℕ) : proj g n 0 = 0 := by
  simpa using proj_sub (0 : Sample g n) 0

lemma proj_neg (p : Sample g n) : proj g n (-p) = -proj g n p := by
  simpa [proj_zero] using proj_sub 0 p

lemma proj_add (p q : Sample g n) : proj g n (p+q) = proj g n p + proj g n q := by
  simpa [proj_neg] using proj_sub p (-q)

abbrev Moves (n : ℕ) := ℤ × SiteShift (mobile (.free n))

def gaugeMap (g : Geometry) (n : ℕ) : Moves n →+ Sample g n where
  toFun m := (fun e => inc (zeroExtend m.2) e,
    fun x => Periodic.embed (m.2 x) + (m.1:ℝ) • coords g (Periodic.turn g x))
  map_zero' := by ext <;> simp [inc,zeroExtend]
  map_add' m k := by
    have he (x : T) : zeroExtend (m.2+k.2) x = zeroExtend m.2 x + zeroExtend k.2 x := by
      unfold zeroExtend
      split <;> simp
    apply Prod.ext
    · funext e
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,inc,he]
      abel
    · funext x
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,Int.cast_add,add_smul]
      abel

def gauge (g : Geometry) (n : ℕ) := (gaugeMap g n).range

lemma gauge_countable (g : Geometry) (n : ℕ) : Countable (gauge g n) :=
  Set.countable_range (gaugeMap g n)

lemma gauge_vertex (m : Moves n) (p : Sample g n) {x : T} (hx : x ∈ vertices n) :
    phys g ((fill g n (gaugeMap g n m + p)).1 x) =
      point g (zeroExtend m.2 x) + (m.1:ℝ) • Periodic.turn g x + phys g ((fill g n p).1 x) := by
  by_cases hz : x = 0
  · simp [hz,fill,install,mobile,reduce,zeroExtend]
  have hm : x ∈ mobile (.free n) := mem_erase.mpr ⟨hz,hx⟩
  simp only [fill,install,reduce,hm,↓reduceDIte,Prod.snd_add,Pi.add_apply,gaugeMap,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,zeroExtend]
  change Periodic.physical g ((_ + _) + _) = _ + _ + Periodic.physical g _
  rw [map_add,map_add,map_smul,phys_coords]
  rfl

lemma gauge_slip (m : Moves n) (p : Sample g n) (e : Bond) (he : e ∈ active g n) :
    (fill g n (gaugeMap g n m + p)).2 e = inc (zeroExtend m.2) e + (fill g n p).2 e := by
  change e ∈ bonds g (.free n) at he
  simp [fill,install,show rep (.free n) e = e from rfl,he,gaugeMap]

lemma gauge_field (m : Moves n) (p : Sample g n) (e : Bond) (he : e ∈ active g n) :
    field g n (gaugeMap g n m+p) e = field g n p e + (m.1:ℝ) • R g e := by
  obtain ⟨h₀,_,h₁⟩ := (active_iff e).mp he
  rw [← turn_inc]
  simp only [field,raw,gauge_slip m p e he,inc,gauge_vertex m p h₀,gauge_vertex m p h₁,
    point_add,point_sub,smul_sub]
  abel

lemma gauge_angle (hn : 0 < n) (m : Moves n) (p : Sample g n) :
    theta g n (gaugeMap g n m+p) = theta g n p + m.1 := spin_shift hn (gauge_field m p)

lemma proj_gauge (hn : 0 < n) {v : Sample g n} (hv : v ∈ gauge g n) (p : Sample g n) :
    ∀ e ∈ active g n, proj g n p e = proj g n (v+p) e := by
  obtain ⟨m,rfl⟩ := hv
  exact fun e he => (remove_shift hn (gauge_field m p) e he).symm

lemma circuit_gauge {v : Sample g n} (hv : v ∈ gauge g n) (p : Sample g n)
    {x : T} (hx : x ∈ box n) (i : Dir) (hi : i ∈ triangles g) :
    circuit (fill g n (v+p)).2 x i = circuit (fill g n p).2 x i := by
  obtain ⟨m,rfl⟩ := hv
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := cell_edges g hx
  have he (e) (he : e ∈ active g n) :
      ((fill g n (gaugeMap g n m+p)).2 - (fill g n p).2) e = inc (zeroExtend m.2) e := by
    rw [Pi.sub_apply,gauge_slip m p _ he,add_sub_cancel_right]
  have hd (hj : (2:Dir) = i ∨ (3:Dir) = i) : (x,3) ∈ active g n := by
    have ht : 3 ∈ dirs g := by
      rcases hj with rfl | rfl <;> cases g <;> norm_num [triangles,dirs] at *
    simp [box] at hx
    simp [active_iff,ht,vertices,box,a,b]
    omega
  apply sub_eq_zero.mp
  rw [← circuit_sub,← circuit_inc (zeroExtend m.2) x i]
  fin_cases i
  · norm_num [circuit,he _ h₀,he _ h₁,he _ h₂]
  · norm_num [circuit,he _ h₂,he _ h₃,he _ h₄]
  · norm_num [circuit,he _ h₀,he _ h₄,he _ (hd (Or.inl rfl))]
  · norm_num [circuit,he _ h₁,he _ h₃,he _ (hd (Or.inr rfl))]

lemma core_gauge {v : Sample g n} (hv : v ∈ gauge g n) (p : Sample g n) (w : Core) :
    coreCost g (.free n) w (fill g n p) = coreCost g (.free n) w (fill g n (v+p)) :=
  sum_congr rfl fun _ hx => sum_congr rfl fun i hi =>
    congrArg w (circuit_gauge hv p hx i hi).symm

abbrev ambient (g : Geometry) (n : ℕ) : Measure (Sample g n) := Measure.count.prod volume

def domain (g : Geometry) (n : ℕ) : Set (Sample g n) :=
  (Set.univ ×ˢ cell (mobile (.free n))) ∩ window g (.free n)

lemma restrict_domain (g : Geometry) (n : ℕ) :
    measure g (.free n) = (ambient g n).restrict (domain g n) := by
  rw [measure,domain,ambient,Set.inter_comm,← Measure.restrict_restrict (window_measurable g _),
    ← Measure.prod_restrict,Measure.restrict_univ]

private def correction (p : Sample g n) (k : ℤ) : SiteShift (mobile (.free n)) :=
  fun x => let u := (k:ℝ) • coords g (Periodic.turn g x) + p.2 x
           (-⌊u.1⌋,-⌊u.2⌋)

lemma gauge_cell (p : Sample g n) (m : Moves n) :
    (gaugeMap g n m + p).2 ∈ cell _ ↔ m.2 = correction p m.1 := by
  let u := fun x : ↥(mobile (.free n)) =>
    (m.1:ℝ) • coords g (Periodic.turn g x) + p.2 x
  change (∀ x, Periodic.embed (m.2 x) + (m.1:ℝ) • coords g (Periodic.turn g x) + p.2 x ∈
    unitCell) ↔ _
  simp only [add_assoc]
  change (∀ x, ((m.2 x).1 + (u x).1 : ℝ) ∈ Set.Ico (0:ℝ) 1 ∧
    ((m.2 x).2 + (u x).2 : ℝ) ∈ Set.Ico (0:ℝ) 1) ↔ _
  simp only [← Int.floor_eq_zero_iff,Int.floor_intCast_add,add_eq_zero_iff_eq_neg,
    funext_iff,Prod.ext_iff,correction,u]

theorem window_unique (hn : 0 < n) (p : Sample g n) :
    ∃! m : Moves n, gaugeMap g n m + p ∈ domain g n := by
  let k := -⌊theta g n p⌋
  have he (m : Moves n) : gaugeMap g n m + p ∈ domain g n ↔
      m.2 = correction p m.1 ∧ m.1 = k := by
    change ((True ∧ (gaugeMap g n m+p).2 ∈ cell _) ∧
      theta g n (gaugeMap g n m+p) ∈ Set.Ico 0 1) ↔ _
    rw [true_and,gauge_cell,gauge_angle hn,← Int.floor_eq_zero_iff,Int.floor_add_intCast,
      add_comm ⌊_⌋,add_eq_zero_iff_eq_neg]
  refine ⟨(k,correction p k),(he _).mpr ⟨rfl,rfl⟩,?_⟩
  intro m hm
  obtain ⟨hu,hk⟩ := (he _).mp hm
  exact Prod.ext hk (hu.trans (congrArg (correction p) hk))

theorem fundamental (g : Geometry) (hn : 0 < n) :
    IsAddFundamentalDomain (gauge g n) (domain g n) (ambient g n) := by
  apply IsAddFundamentalDomain.mk'
    (((MeasurableSet.univ.prod (cell_measurable _)).inter (window_measurable g _)).nullMeasurableSet)
  intro p
  obtain ⟨m,hm,hu⟩ := window_unique hn p
  refine ⟨(gaugeMap g n).rangeRestrict m,hm,?_⟩
  rintro ⟨v,hv⟩ h
  obtain ⟨k,rfl⟩ := hv
  exact Subtype.ext (congrArg (gaugeMap g n) (hu k h))

instance free_left (g : Geometry) (n : ℕ) : (ambient g n).IsAddLeftInvariant := by
  unfold ambient
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  apply Measure.prod.instIsAddLeftInvariant

theorem translation (hn : 0 < n) (f : Sample g n → ℝ) (hf : Invariant (gauge g n) f)
    (v : Sample g n) :
    ((∫ p, f (v+p) ∂measure g (.free n)) = ∫ p, f p ∂measure g (.free n)) ∧
    (Integrable f (measure g (.free n)) →
      Integrable (fun p => f (v+p)) (measure g (.free n))) := by
  let _ := gauge_countable g n
  have h := fundamental g hn
  have h' := h.vadd_of_comm v
  have hi (m : gauge g n) (p : Sample g n) : f (m +ᵥ p) = f p := hf _ m.property p
  rw [restrict_domain]
  constructor
  · rw [h.setIntegral_eq h' hi]
    exact ((measurePreserving_add_left (ambient g n) v).setIntegral_image_emb
      (measurableEmbedding_addLeft v) f (domain g n)).symm
  intro hi'
  have ht := (h.integrableOn_iff h' hi).mp hi'
  have hp := ((measurePreserving_add_left (ambient g n) v).integrableOn_comp_preimage
    (measurableEmbedding_addLeft v) (s := (fun p => v+p) '' domain g n) (f := f)).mpr ht
  rw [Set.preimage_image_eq _ (add_right_injective v)] at hp
  exact hp

end Orientation.Ext.Free

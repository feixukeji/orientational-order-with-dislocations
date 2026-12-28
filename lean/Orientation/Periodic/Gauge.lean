import Orientation.Periodic.Normalization
import Orientation.General.FixedIntegral

/-! The kernel of the projected bond map includes both the vertex gauge
and the skew windings. Its projection to integer slips is injective. -/
noncomputable section
open MeasureTheory
namespace Orientation.Ext.Periodic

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
  have he (v w : V) : phys g (v-w) = phys g v - phys g w := map_sub (physical g) _ _
  funext e
  simp only [field,fill_sub,raw,inc,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,he,point_sub]
  abel

lemma theta_sub (p q : Sample g n) : theta g n (p-q) = theta g n p - theta g n q := by
  change spin g (.periodic n) (field g n (p-q)) =
    spin g (.periodic n) (field g n p) - spin g (.periodic n) (field g n q)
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

def projected (g : Geometry) (n : ℕ) : Sample g n →+ SlipSpace g n where
  toFun p e := proj g n p e
  map_zero' := by funext e; simp [proj_zero]
  map_add' p q := by funext e; simp [proj_add]

def gauge (g : Geometry) (n : ℕ) := (projected g n).ker

lemma projected_eq (hn : 0 < n) {p q : Sample g n} :
    projected g n p = projected g n q ↔ Equivalent p q := by
  constructor
  · intro h x i hi
    have he : proj g n p (red n x,i) = proj g n q (red n x,i) :=
      congrFun h ⟨_,Finset.mem_product.mpr ⟨red_mem hn x,hi⟩⟩
    exact ((repeats_proj p i).red_eq x).symm.trans (he.trans ((repeats_proj q i).red_eq x))
  · intro h
    funext e
    exact h e.val.1 e.val.2 (Finset.mem_product.mp e.property).2

lemma orbit_iff (hn : 0 < n) (p q : Sample g n) : q-p ∈ gauge g n ↔ Equivalent p q := by
  change projected g n (q-p) = 0 ↔ _
  rw [map_sub,sub_eq_zero,eq_comm,projected_eq hn]

lemma proj_gauge (hn : 0 < n) {v : Sample g n} (hv : v ∈ gauge g n) (p : Sample g n) :
    Equivalent p (v+p) := (orbit_iff hn _ _).mp (by rwa [add_sub_cancel_right])

lemma gauge_zero_slip (hn : 0 < n) (z : Displacements n)
    (h : ((0,z) : Sample g n) ∈ gauge g n) : z = 0 := by
  have he : Equivalent (0 : Sample g n) (0,z) := (orbit_iff hn _ _).mp (by rwa [sub_zero])
  let u := fun x => physical g ((fill g n (0,z)).1 x)
  have hu : Potential g (0 : Field) u := by
    intro x i hi
    have hh := he x i hi
    rw [proj_zero] at hh
    change (0:V) = inc u (x,i) - point g ((fill g n (0,z)).2 (x,i)) -
      theta g n (0,z) • R g (x,i) at hh
    simpa [vacuum_slip,vacuum_spin g hn] using hh
  have h0 : Potential g (0 : Field) 0 := fun _ _ _ => by simp [inc]
  have hz : u = 0 := hu.unique h0 (by simp [u,pinned])
  funext x
  apply phys_injective g
  rw [← show (fill g n (0,z)).1 x = z x from fill_site x.property,Pi.zero_apply,map_zero]
  exact congrFun hz x

theorem gauge_countable (g : Geometry) (hn : 0 < n) : Countable (gauge g n) := by
  let f : gauge g n → Slips g (.periodic n) := fun v => v.val.1
  have hf : Function.Injective f := by
    rintro ⟨⟨m,u⟩,hp⟩ ⟨⟨k,v⟩,hq⟩ he
    change m = k at he
    subst k
    have h := (gauge g n).sub_mem hp hq
    change (m-m,u-v) ∈ gauge g n at h
    rw [sub_self] at h
    have huv := sub_eq_zero.mp (gauge_zero_slip hn _ h)
    subst v
    rfl
  exact hf.countable

abbrev ambient (g : Geometry) (n : ℕ) : Measure (Sample g n) := Measure.count.prod volume

def domain (g : Geometry) (n : ℕ) : Set (Sample g n) :=
  (Set.univ ×ˢ cell (mobile (.periodic n))) ∩ window g (.periodic n)

lemma restrict_domain (g : Geometry) (n : ℕ) :
    measure g (.periodic n) = (ambient g n).restrict (domain g n) := by
  rw [measure,domain,ambient,Set.inter_comm,← Measure.restrict_restrict (window_measurable g _),
    ← Measure.prod_restrict,Measure.restrict_univ]

theorem fundamental (g : Geometry) (hn : 0 < n) :
    IsAddFundamentalDomain (gauge g n) (domain g n) (ambient g n) := by
  apply IsAddFundamentalDomain.mk'
    (((MeasurableSet.univ.prod (cell_measurable _)).inter (window_measurable g _)).nullMeasurableSet)
  intro p
  obtain ⟨q,⟨hq,hw,he⟩,hu⟩ := window_unique hn p
  refine ⟨⟨q-p,(orbit_iff hn _ _).mpr he⟩,?_,?_⟩
  · change q-p+p ∈ domain g n
    rw [sub_add_cancel]
    exact ⟨⟨trivial,hq⟩,hw⟩
  · rintro ⟨v,hv⟩ h
    change v+p ∈ domain g n at h
    have hh := hu (v+p) ⟨h.1.2,h.2,proj_gauge hn hv p⟩
    exact Subtype.ext (eq_sub_iff_add_eq.mpr hh)

private instance periodic_left (g : Geometry) (n : ℕ) : (ambient g n).IsAddLeftInvariant := by
  unfold ambient
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  apply Measure.prod.instIsAddLeftInvariant

theorem translation (hn : 0 < n) (f : Sample g n → ℝ) (hf : Invariant (gauge g n) f)
    (v : Sample g n) :
    ((∫ p, f (v+p) ∂measure g (.periodic n)) = ∫ p, f p ∂measure g (.periodic n)) ∧
    (Integrable f (measure g (.periodic n)) →
      Integrable (fun p => f (v+p)) (measure g (.periodic n))) := by
  let _ := gauge_countable g hn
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

end Orientation.Ext.Periodic

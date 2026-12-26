module

public import RegularSecond.Continuous.ShareEdges
public import RegularSecond.LineGap.Chance

/-! # Empirical control of short edge strips without a grid mesh

On a fixed compact interval, every strip of radius r is covered by one
of O(1/r) intervals of length 4r. Chebyshev gives a joint failure bound
of order 1/(nr²), sufficient for strips on the scale of the bin width. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ}


open LineGap
variable {F R r : ℝ}

theorem measurable_outside (R : ℝ) : MeasurableSet (outside R) :=
  measurableSet_lt measurable_const measurable_id.abs

theorem outside_small (hf : WeakDensity f) {p : ℝ} (hp : 0 < p) :
    ∃ R : ℝ, 1 ≤ R ∧ (∫ x in outside R, f x) ≤ p := by
  have := law1_prob hf
  have he : (⋂ R : ℝ, outside R) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x h
    exact lt_irrefl |x| (mem_iInter.mp h |x|)
  have h := tendsto_measure_iInter_atTop (μ := law1 f) (s := outside)
    (fun R => (measurable_outside R).nullMeasurableSet)
    (fun _ _ h _ hx => h.trans_lt hx) ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at h
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hp)))).exists
  refine ⟨R,hR,?_⟩
  rw [← law1_real hf (measurable_outside R),Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hr.le).trans_eq (ENNReal.toReal_ofReal hp.le)

theorem hits_tail (hf : WeakDensity f) (hn : 0 < n) {A : Set ℝ} (ha : MeasurableSet A)
    {p : ℝ} (hp : 0 < p) (hpA : (∫ x in A, f x) ≤ p) :
    sampleLaw f n {X | 2*p*n < hits A X} ≤ ENNReal.ofReal (1/(p*n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine le_trans (measure_mono ?_)
    ((cen_cheb (n := n) hf ha (show 0 < p*n by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro X hX
    change 2*p*n < hits A X at hX
    change p*n ≤ |hits A X - n * ∫ x in A, f x|
    refine le_trans ?_ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left hpA hn'.le]
  · calc _ ≤ n*p/(p*n)^2 := by gcongr
      _ = _ := by field_simp

private def cover (r : ℝ) (k : ℤ) : Set ℝ := Icc (k*r - 2*r) (k*r + 2*r)

private theorem cover_strip (hr : 0 < r) (hr1 : r ≤ 1) (z : ℝ)
    (hne : (strip R r z).Nonempty) :
    ∃ k ∈ labels ((R+2)/r), strip R r z ⊆ cover r k := by
  obtain ⟨y,hy,hyz⟩ := hne
  have hz : |z| ≤ R+1 := by
    calc _ = |y - (y-z)| := by ring_nf
      _ ≤ |y| + |y-z| := abs_sub _ _
      _ ≤ R+1 := add_le_add hy (hyz.trans hr1)
  set k := ⌊z/r⌋
  have h1 : k*r ≤ z := (le_div_iff₀ hr).mp (Int.floor_le _)
  have h2 : z < ((k:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
  refine ⟨k,mem_labels ?_,?_⟩
  · rw [le_div_iff₀ hr,← abs_of_pos hr,← abs_mul,abs_le]
    constructor <;> linarith [abs_le.mp hz]
  · rintro x ⟨_,hx⟩
    constructor <;> linarith [abs_le.mp hx]

private theorem cover_mass (hf : WeakDensity f) (hF : ∀ x, f x ≤ F)
    (hr : 0 < r) (k : ℤ) : (∫ x in cover r k, f x) ≤ 4*F*r := by
  unfold cover
  calc _ ≤ ∫ _x in Icc (k*r - 2*r) (k*r + 2*r), F := by
        exact setIntegral_mono_on hf.integrable.integrableOn
          (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc (fun x _ => hF x)
    _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]; ring

theorem strips_tail (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 < F)
    (hn : 0 < n) (hR : 1 ≤ R) (hr : 0 < r) (hr1 : r ≤ 1) :
    sampleLaw f n {X | ∃ z : ℝ, 8*F*r*n < hits (strip R r z) X} ≤
      ENNReal.ofReal ((2*R+7)/(4*F*n*r^2)) := by
  classical
  let I := labels ((R+2)/r)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : {X : Fin n → ℝ | ∃ z : ℝ, 8*F*r*n < hits (strip R r z) X} ⊆
      ⋃ k ∈ I, {X | 2*(4*F*r)*n < hits (cover r k) X} := by
    rintro X ⟨z,hz⟩
    have hne : (strip R r z).Nonempty := by
      by_contra! hem
      simp [hem,hits] at hz
      exact (not_lt_of_ge (by positivity)) hz
    obtain ⟨k,hk,hsub⟩ := cover_strip hr hr1 z hne
    refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
    change 2*(4*F*r)*n < hits (cover r k) X
    rw [show 2*(4*F*r)*n = 8*F*r*n by ring]
    refine hz.trans_le (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : X i ∈ strip R r z
    · rw [ite_eq_left hi,ite_eq_left (hsub hi)]
    · rw [ite_eq_right hi]; split <;> norm_num
  have h : ∀ k ∈ I, sampleLaw f n {X | 2*(4*F*r)*n < hits (cover r k) X} ≤
      ENNReal.ofReal (1/(4*F*r*n)) :=
    fun k _ => hits_tail hf hn measurableSet_Icc (by positivity) (cover_mass hf hF hr k)
  refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum h).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hi : (I.card:ℝ) ≤ (2*R+7)/r := by
    refine (card_labels (by positivity)).trans ?_
    rw [le_div_iff₀ hr,add_mul,mul_assoc,div_mul_cancel₀ _ hr.ne']
    linarith
  calc _ ≤ (2*R+7)/r * (1/(4*F*r*n)) := by gcongr
    _ = _ := by field_simp

/-- For any target fraction ε, a fixed small distance d suffices for
every pair of grids near m. The single exceptional event has probability
O(m²/n). Only the first grid needs an inverse-width bound. -/
theorem share_near (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 < F)
    {ε : ℝ} (hε : 0 < ε) : ∃ d ∈ Ioc (0:ℝ) (1/2), d ≤ ε ∧ ∃ K > (0:ℝ),
    ∀ n : ℕ, 0 < n → ∀ m : ℝ, 1 ≤ m →
    sampleLaw f n {X | ∃ G H : ℝ × ℝ, (m/2 ≤ 1/G.1 ∧ 1/G.1 ≤ 2*m) ∧
      gridDist G H ≤ d ∧ ε ≤ share G H X} ≤ ENNReal.ofReal (K*m^2/n) := by
  obtain ⟨R,hR,hp⟩ := outside_small hf (show 0 < ε/4 by positivity)
  let t := min 1 (ε/(32*(4*R+7)*F))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (32*(4*R+7)*F) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let d := min (min (1/2) ε) (t/(2*(R+1)))
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d * (R+1) ≤ t/2 := by
    have h : d * (2*(R+1)) ≤ t := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  let K := (2*R+7)/(4*F*t^2)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨d,⟨hd,(min_le_left _ _).trans (min_le_left _ _)⟩,
    (min_le_left _ _).trans (min_le_right _ _), 4/ε + K,by positivity,?_⟩
  intro n hn m hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 < m := by linarith
  let r := t/m
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := (div_le_iff₀ hm0).mpr (by linarith)
  have hdr : d * (R+1) ≤ r * (m/2) := hd1.trans_eq (by unfold r; field_simp)
  have h1 := hits_tail hf hn (measurable_outside R) (by positivity : 0 < ε/4) hp
  have h2 := strips_tail hf hF hF0 hn hR hr hr1
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · rintro X ⟨G,H,hμ,hg,hx⟩
    by_cases hb : 2*(ε/4)*n < hits (outside R) X
    · exact .inl hb
    refine .inr ?_
    by_contra h
    have h3 := share_bound hm hR hr hd (by linarith) hdr hμ hg
      (show 0 ≤ 8*F*r by positivity) hn (not_lt.mp hb) (fun z => not_lt.mp fun hz => h ⟨z,hz⟩)
    have h4 : (4*R+7)*m*(8*F*r) = t * (32*(4*R+7)*F)/4 := by unfold r; field_simp; ring
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = (4/ε + K*m^2)/n := by unfold K r; field_simp
      _ ≤ ((4/ε)*m^2 + K*m^2)/n := by
        gcongr; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)
      _ = _ := by ring

end OracleCount.RegularSecond.Continuous

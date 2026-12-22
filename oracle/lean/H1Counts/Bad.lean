module

public import H1Counts.Localize

/-! Exceptional times of one block. Time is cut into cells; a cell is bad when
all its points lie in the exceptional set O. Blocks where O or (f'-a)² is not
small are discarded, and there are few of them. -/

open MeasureTheory Set Real
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {a A B lo hi T p d h L δ : ℝ} {O : Set ℝ}

def badTimes (f : ℝ → ℝ) (T A B : ℝ) (O : Set ℝ) (p d h : ℝ) : Set ℝ :=
  {s | ∀ x ∈ Icc A B, ⌊(T*prim f x - p)/d/h⌋ = ⌊s/h⌋ → x ∈ O}

theorem badTimes_meas : MeasurableSet (badTimes f T A B O p d h) := by
  have : badTimes f T A B O p d h = (fun s : ℝ => ⌊s/h⌋) ⁻¹'
      {k | ∀ x ∈ Icc A B, ⌊(T*prim f x - p)/d/h⌋ = k → x ∈ O} := rfl
  rw [this]
  exact (Int.measurable_floor.comp (measurable_id.div_const h)) (MeasurableSet.of_discrete)

theorem badTimes_weight (hh : 0 < h) : Weight (ind (badTimes f T A B O p d h)) := by
  constructor
  · intro t; unfold ind; by_cases ht : t ∈ badTimes f T A B O p d h <;> simp [ht]
  · refine (countable_range (fun k : ℤ => (k:ℝ)*h)).mono fun t ht => ?_
    by_contra hno
    apply ht
    have h1 : t/h ≠ ⌊t/h⌋ := fun e => hno ⟨⌊t/h⌋, by simp only; rw [← e]; field_simp⟩
    have h2 : (⌊t/h⌋:ℝ) < t/h := (Int.floor_le _).lt_of_ne h1.symm
    have h3 := Int.lt_floor_add_one (t/h)
    have hc : ContinuousAt (fun s : ℝ => s/h) t := by fun_prop
    have h4 : ∀ᶠ s in nhds t, ⌊s/h⌋ = ⌊t/h⌋ := by
      filter_upwards [hc.eventually (Ioo_mem_nhds h2 h3)] with s hs
      exact Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
    refine (continuousAt_const (y := ind (badTimes f T A B O p d h) t)).congr ?_
    filter_upwards [h4] with s hs
    have : s ∈ badTimes f T A B O p d h ↔ t ∈ badTimes f T A B O p d h := by
      simp only [badTimes, mem_ofPred_eq, hs]
    unfold ind
    by_cases ht : t ∈ badTimes f T A B O p d h
    · rw [indicator_of_mem ht, indicator_of_mem (this.mpr ht)]; rfl
    · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (this.mp h))]

/-- A crossing outside the bad cells is close to a point outside O. -/
theorem badTimes_near (hD : Dens f g) (s : Spot f lo hi A B) (hT : 0 < T) (hd : 0 < d) (hh : 0 < h)
    {x : ℝ} (hx : x ∈ Icc A B) (hn : (T*prim f x - p)/d ∉ badTimes f T A B O p d h) :
    ∃ z ∈ Icc A B, z ∉ O ∧ |x-z| ≤ d*h/(T*lo) := by
  simp only [badTimes, mem_ofPred_eq] at hn
  push Not at hn
  obtain ⟨z, hz, he, hO⟩ := hn
  refine ⟨z, hz, hO, ?_⟩
  have hlo := s.pos
  have h1 : |(T*prim f z - p)/d/h - (T*prim f x - p)/d/h| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor he
  have h2 : (T*prim f z - p)/d/h - (T*prim f x - p)/d/h = (T*prim f z - T*prim f x)/(d*h) := by
    field_simp; ring
  rw [h2, abs_div, abs_of_pos (mul_pos hd hh), div_lt_one (mul_pos hd hh)] at h1
  rw [le_div_iff₀ (by positivity)]
  have h3 : lo*(T*|x-z|) ≤ |T*prim f z - T*prim f x| := by
    rcases le_total x z with hxz | hxz
    · rw [abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxz)]
      exact (s.time hD.cont hT.le hx.1 hxz hz.2).1.trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr hxz), abs_sub_comm]
      exact (s.time hD.cont hT.le hz.1 hxz hx.2).1.trans (le_abs_self _)
  linarith

/-- Physical window of a block with its buffers. -/
def win (f : ℝ → ℝ) (T A B L d p : ℝ) : Set ℝ :=
  Icc A B ∩ {x | T*prim f x ∈ Ioc (p-4*L) (p+2*d+4*L)}

theorem win_meas (hf : Continuous f) : MeasurableSet (win f T A B L d p) :=
  measurableSet_Icc.inter ((continuous_const.mul (prim_cont hf)).measurable measurableSet_Ioc)

/-- Blocks that are kept. -/
structure Keep (f g : ℝ → ℝ) (a A B hi : ℝ) (O : Set ℝ) (T L d δ p : ℝ) : Prop where
  small : T*hi*volume.real (O ∩ win f T A B L d p) ≤ δ*d
  slope : T*(∫ x in win f T A B L d p, (g x - a)^2) ≤ 1

theorem win_int (hD : Dens f g) (hAB : A ≤ B) : IntegrableOn (fun x => (g x - a)^2) (Icc A B) := by
  have h1 : IntervalIntegrable (fun x => (g x - a)^2) volume A B := by
    have : (fun t => (g t - a)^2) = fun t => g t ^ 2 - 2*a*g t + a^2 := by ext t; ring
    rw [this]
    exact ((hD.sq _ _).sub ((hD.int _ _).const_mul _)).add intervalIntegrable_const
  exact (integrableOn_congr_set_ae Ioc_ae_eq_Icc).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).mp h1)

theorem badTimes_small (hD : Dens f g) (s : Spot f lo hi A B) (hT : 0 < T) (hd : 0 < d)
    (hL : 0 < L) (hO : MeasurableSet O) (hk : Keep f g a A B hi O T L d δ p) (hh : 0 < h)
    (hA : T*prim f A ≤ p) (hB : p+d ≤ T*prim f B) :
    SmallSet (badTimes f T A B O p d h) δ := by
  refine ⟨badTimes_meas, badTimes_weight hh, ?_⟩
  have hhi := s.hi_pos
  let S := O ∩ win f T A B L d p
  let Φ := fun x => (T*prim f x - p)/d
  have hS : MeasurableSet S := hO.inter (win_meas hD.cont)
  have hfin : volume S ≠ ∞ := measure_ne_top_of_subset
    (inter_subset_right.trans inter_subset_left) (by simp : volume (Icc A B) ≠ ∞)
  have hsub : badTimes f T A B O p d h ∩ Ico 0 1 ⊆ Φ '' S := by
    rintro t ⟨ht, ht0, ht1⟩
    have h1 : d*t < d := by nlinarith
    have h2 : 0 ≤ d*t := by positivity
    obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := p+d*t) hD.cont s.lt.le
      ⟨by linarith, by linarith⟩
    have e : Φ x = t := by simp only [Φ, hxt]; field_simp; ring
    refine ⟨x, ⟨ht x hx ?_, hx, ?_⟩, e⟩
    · change ⌊Φ x/h⌋ = _; rw [e]
    · change T*prim f x ∈ Ioc (p-4*L) (p+2*d+4*L); rw [hxt]; constructor <;> linarith
  have hder (x : ℝ) : HasDerivAt Φ (T*f x/d) x :=
    (((prim_deriv hD.cont x).const_mul T).sub_const p).div_const d
  have hmono : MonotoneOn Φ S := fun x _ y _ hxy =>
    div_le_div_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le) _) hd.le
  have hvol : volume (Φ '' S) ≤ ENNReal.ofReal (T*hi/d) * volume S := by
    rw [← lintegral_deriv_eq_volume_image_of_monotoneOn hS
      (fun x _ => (hder x).hasDerivWithinAt) hmono, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
    have := s.upper x hx.2.1
    gcongr
  have h1 := (measure_mono hsub).trans hvol
  have h2 : volume.real (badTimes f T A B O p d h ∩ Ico 0 1) ≤ T*hi/d*volume.real S := by
    rw [measureReal_def, measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine h2.trans ?_
  have h3 := hk.small
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]; exact h3

/-- A bin over a stretch of length 2L of a kept block has slope close to a. -/
theorem Keep.near (hk : Keep f g a A B hi O T L d δ p) (hD : Dens f g) (s : Spot f lo hi A B)
    (hc : Calm g a A B O) (hT : 0 < T) (hL : 1 ≤ L) (hd : 0 < d) (hd1 : d ≤ 1) (hδ : δ ≤ 1)
    {l r q : ℝ} (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B) (h1 : T*prim f l ≤ q) (h2 : q+2*L ≤ T*prim f r)
    (hq : p-4*L ≤ q) (hq' : q+2*L ≤ p+2*d+4*L) : NearSlope g a l r := by
  have hhi := s.hi_pos
  obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := q) hD.cont hlr.le ⟨h1, by linarith⟩
  obtain ⟨y, hy, hyt⟩ := time_onto (T := T) (t := q+2*L) hD.cont hlr.le ⟨by linarith, h2⟩
  have hxy : x < y := lt_of_not_ge fun hle => by
    have := mul_le_mul_of_nonneg_left (hD.mono hle) hT.le; linarith
  have hw := (s.time hD.cont hT.le (hl.trans hx.1) hxy.le (hy.2.trans hr)).2
  obtain ⟨z, hz, hzO⟩ : ∃ z ∈ Ioc x y, z ∉ O := by
    by_contra! hall
    have hsub : Ioc x y ⊆ O ∩ win f T A B L d p := by
      intro z hz
      refine ⟨hall z hz, ⟨(hl.trans hx.1).trans hz.1.le, hz.2.trans (hy.2.trans hr)⟩, ?_⟩
      have e1 := mul_lt_mul_of_pos_left (hD.prim_lt hz.1 (.inl (s.fpos
        ⟨hl.trans hx.1, hxy.le.trans (hy.2.trans hr)⟩))) hT
      have e2 := mul_le_mul_of_nonneg_left (hD.mono hz.2) hT.le
      exact ⟨by linarith, by linarith⟩
    have h3 : volume.real (Ioc x y) ≤ volume.real (O ∩ win f T A B L d p) :=
      measureReal_mono hsub (measure_ne_top_of_subset
        (inter_subset_right.trans inter_subset_left) (by simp : volume (Icc A B) ≠ ∞))
    rw [Real.volume_real_Ioc_of_le hxy.le] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ T*hi)
    have h5 := hk.small
    have h6 : δ*d ≤ 1 := by nlinarith
    linarith
  exact hc.near hD hl hlr hr ⟨(hl.trans hx.1).trans hz.1.le, hz.2.trans (hy.2.trans hr)⟩ hzO
    (by linarith [hx.1, hz.1]) (by linarith [hy.2, hz.2])

theorem Keep.energy (hk : Keep f g a A B hi O T L d δ p) (hD : Dens f g) (s : Spot f lo hi A B)
    (hT : 0 < T) (hd1 : d ≤ 1) {l r : ℝ} (hl : A ≤ l) (hlr : l ≤ r) (hr : r ≤ B)
    (h1 : p-4*L ≤ T*prim f l) (h2 : T*prim f r ≤ p+2*d+4*L) :
    T*(∫ x in l..r, g x ^ 2) ≤ 2*a^2*((8*L+2)/lo) + 2 := by
  have hlo := s.pos
  have hi1 := win_int (a := a) hD s.lt.le
  have hsub : Ioc l r ⊆ win f T A B L d p := by
    intro z hz
    refine ⟨⟨hl.trans hz.1.le, hz.2.trans hr⟩, ?_⟩
    have e1 := mul_lt_mul_of_pos_left (hD.prim_lt hz.1 (.inl (s.fpos ⟨hl, hlr.trans hr⟩))) hT
    have e2 := mul_le_mul_of_nonneg_left (hD.mono hz.2) hT.le
    exact ⟨by linarith, by linarith⟩
  have h3 : (∫ x in l..r, (g x - a)^2) ≤ ∫ x in win f T A B L d p, (g x - a)^2 := by
    rw [intervalIntegral.integral_of_le hlr]
    exact setIntegral_mono_set (hi1.mono_set inter_subset_left)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have h4 : (∫ x in l..r, g x ^ 2) ≤ ∫ x in l..r, (2*a^2 + 2*(g x - a)^2) := by
    have hi2 : IntervalIntegrable (fun x => (g x - a)^2) volume l r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
        (hi1.mono_set (hsub.trans inter_subset_left))
    exact intervalIntegral.integral_mono_on hlr (hD.sq _ _)
      (intervalIntegrable_const.add (hi2.const_mul 2)) fun x _ => by nlinarith [sq_nonneg (g x - 2*a)]
  have hi2 : IntervalIntegrable (fun x => (g x - a)^2) volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
      (hi1.mono_set (hsub.trans inter_subset_left))
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi2.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at h4
  have h5 := (s.time hD.cont hT.le hl hlr hr).1
  have h6 : T*(r-l) ≤ (8*L+2)/lo := by rw [le_div_iff₀ hlo]; linarith
  have h7 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_right (mul_le_mul_of_nonneg_left h3
    zero_le_two) _)) hT.le
  have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2*a^2)
  have h9 := hk.slope
  linarith

/-- Few blocks are discarded. -/
theorem few_discarded (hD : Dens f g) (hAB : A ≤ B) (hT : 0 < T) (hhi : 0 < hi) (hd : 0 < d)
    (hδ : 0 < δ) (hO : MeasurableSet O) (I : Finset ℝ) (hI : ∀ p ∈ I, ¬ Keep f g a A B hi O T L d δ p)
    (hdis : (I : Set ℝ).PairwiseDisjoint (fun p => Ioc (p-4*L) (p+2*d+4*L))) :
    (I.card:ℝ) ≤ T*(hi/(δ*d)*volume.real (O ∩ Icc A B) + ∫ x in A..B, (g x - a)^2) := by
  have hi1 := win_int (a := a) hD hAB
  let W := win f T A B L d
  have hW (p) : MeasurableSet (W p) := win_meas hD.cont
  have hWd : (I : Set ℝ).PairwiseDisjoint W := by
    intro p hp q hq hpq
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp (hdis hp hq hpq) hx.2 hy.2
  have hfin : volume (O ∩ Icc A B) ≠ ∞ := measure_ne_top_of_subset inter_subset_right (by simp)
  have h1 : ∑ p ∈ I, volume.real (O ∩ W p) ≤ volume.real (O ∩ Icc A B) := by
    rw [← measureReal_biUnion_finset (fun p hp q hq hpq => (hWd hp hq hpq).mono inter_subset_right
      inter_subset_right) (fun p _ => hO.inter (hW p))
      (fun p _ => measure_ne_top_of_subset (inter_subset_inter_right _ inter_subset_left) hfin)]
    exact measureReal_mono (iUnion₂_subset fun p _ => inter_subset_inter_right _ inter_subset_left) hfin
  have h2 : ∑ p ∈ I, ∫ x in W p, (g x - a)^2 ≤ ∫ x in A..B, (g x - a)^2 := by
    rw [← integral_biUnion_finset I (fun p _ => hW p) hWd
      (fun p _ => hi1.mono_set inter_subset_left), intervalIntegral.integral_of_le hAB,
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hi1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (iUnion₂_subset fun p _ => inter_subset_left))
  have h3 : ∀ p ∈ I, (1:ℝ) ≤ T*hi/(δ*d)*volume.real (O ∩ W p) + T*∫ x in W p, (g x - a)^2 := by
    intro p hp
    have n1 : 0 ≤ T*hi/(δ*d)*volume.real (O ∩ W p) := by positivity
    have n2 : 0 ≤ T*∫ x in W p, (g x - a)^2 := mul_nonneg hT.le
      (setIntegral_nonneg (hW p) fun _ _ => sq_nonneg _)
    by_contra! hlt
    refine hI p hp ⟨?_, by linarith⟩
    have : T*hi/(δ*d)*volume.real (O ∩ W p) ≤ 1 := by linarith
    rwa [div_mul_eq_mul_div, div_le_one (by positivity)] at this
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at h4
  refine h4.trans ?_
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T*hi/(δ*d))
  have h6 := mul_le_mul_of_nonneg_left h2 hT.le
  have : T*hi/(δ*d)*volume.real (O ∩ Icc A B) = T*(hi/(δ*d)*volume.real (O ∩ Icc A B)) := by ring
  linarith

end OracleCount

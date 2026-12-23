module

public import CountClt.Unit
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic

/-! # The path follows a given curve from an observation

Time is T times the probability time, height is T for n = T³ points. `follow`: the path stays close
to any K-Lipschitz curve with a probability bounded below. `right_band`, `left_band`: the path from
an observation at p stays between g and g+δ for a K-Lipschitz curve g with g 0 = 0, to the right and
to the left. This has probability at least c/T on each side. The start is `near_start`. Its end
value has the size √h, which is small, so the rest of the path needs no correction. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- All increments of g are at most K times the length. -/
def LipK (K : ℝ) (g : ℝ → ℝ) : Prop := ∀ s t, |g s - g t| ≤ K*|s-t|

theorem LipK.cont {K : ℝ} {g : ℝ → ℝ} (h : LipK K g) : Continuous g := by
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (h 1 0)
  exact (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun x y => h x y).continuous

theorem LipK.shift {K : ℝ} {g : ℝ → ℝ} (h : LipK K g) (c : ℝ) : LipK K fun s => g (c+s) :=
  fun s t => by simpa using h (c+s) (c+t)

theorem LipK.back {K : ℝ} {g : ℝ → ℝ} (h : LipK K g) (c : ℝ) : LipK K fun s => g (c-s) :=
  fun s t => by
    have := h (c-s) (c-t)
    rwa [show c-s-(c-t) = -(s-t) by ring, abs_neg] at this

/-- Induction over the steps of a grid. -/
theorem follow_steps {K d δ δ' : ℝ} (hK : 0 < K) (hd : 0 < d) (hδ' : 0 < δ')
    (h1 : √(4*d) + K*d ≤ δ/2) (h2 : δ' + 2*K*d ≤ δ) (hδ : 0 < δ) (m : ℕ) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T a H : ℝ) (g : ℝ → ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 → 0 ≤ a →
      0 ≤ H → H ≤ m*d + d → a+H ≤ T → LipK K g →
      ∃ E : Set Batch, MeasurableSet[regionField (zone T a (a+H))] E ∧ q ≤ (batchLaw n).real E ∧
        ∀ w ∈ E, ∀ s ∈ Icc 0 H, |batchZ n T w (a+s) - batchZ n T w a - (g s - g 0)| ≤ δ + m*δ' := by
  induction m with
  | zero =>
    refine ⟨1/2, 4/δ, by norm_num, fun n T a H g hT1 hN hn ha h0 hH hT hg => ?_⟩
    have hT0 : 0 < T := by linarith
    rw [Nat.cast_zero, zero_mul, zero_add] at hH
    rcases h0.eq_or_lt with h0 | h0
    · refine ⟨univ, @MeasurableSet.univ _ (regionField _), by simp; norm_num, fun w _ s hs => ?_⟩
      have : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
      subst this
      simpa using hδ.le
    obtain ⟨E, hE, hp, hw⟩ := zone_max hT0 hn ha (by linarith : a < a+H) hT (x := 2) (by norm_num)
    refine ⟨E, hE, ?_, fun w hwE s hs => ?_⟩
    · have he : Real.exp (-2) ≤ 1/4 := by
        have h3 := Real.add_one_le_exp (1:ℝ)
        have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      rw [measureReal_compl (region_le measurableSet_Ioc _ hE), probReal_univ] at hp
      linarith
    · have h3 := hw w hwE (a+s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h4 := hg s 0
      rw [sub_zero, abs_of_nonneg hs.1] at h4
      have h5 : √(2*(a+H-a)*2) ≤ √(4*d) := Real.sqrt_le_sqrt (by linarith)
      have h6 : 2*(1/T)*2/3 ≤ δ/2 := by
        have := (div_le_iff₀ hδ).mp hN
        rw [show 2*(1/T)*2/3 = 4/(3*T) by field_simp; norm_num, div_le_iff₀ (by positivity)]
        nlinarith
      have h7 : K*s ≤ K*d := mul_le_mul_of_nonneg_left (hs.2.trans hH) hK.le
      have h8 := abs_sub (batchZ n T w (a+s) - batchZ n T w a) (g s - g 0)
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith
  | succ m ih =>
    obtain ⟨q, N, hq, ih⟩ := ih
    obtain ⟨q', N', hq', ht⟩ := linear_tube hd hδ' (show 0 < K*d by positivity)
    have : ∀ n, IsProbabilityMeasure (batchLaw n) := fun n => inferInstance
    refine ⟨min q (q'*q), max N N', by positivity, ?_⟩
    intro n T a H g hT1 hN hn ha h0 hH hT hg
    have hT0 : 0 < T := by linarith
    have hNT := (le_max_left _ _).trans hN
    by_cases hc : H ≤ m*d + d
    · obtain ⟨E, hE, hp, hw⟩ := ih n T a H g hT1 hNT hn ha h0 hc hT hg
      refine ⟨E, hE, (min_le_left _ _).trans hp, fun w hwE s hs => (hw w hwE s hs).trans ?_⟩
      push_cast; linarith
    have hc := not_le.mp hc
    have hmd : 0 ≤ (m:ℝ)*d := by positivity
    push_cast at hH
    have hy : |g d - g 0| ≤ K*d := by simpa [abs_of_pos hd] using hg d 0
    obtain ⟨E₁, hE₁, hp₁, hw₁⟩ := ht n T a (g d - g 0) hT1 ((le_max_right _ _).trans hN) hn ha
      (by linarith) hy
    obtain ⟨E₂, hE₂, hp₂, hw₂⟩ := ih n T (a+d) (H-d) (fun s => g (d+s)) hT1 hNT hn (by linarith)
      (by linarith) (by linarith) (by linarith) (hg.shift d)
    rw [show a+d+(H-d) = a+H by ring] at hE₂
    have hdis : Disjoint (zone T a (a+d)) (zone T (a+d) (a+H)) := Ioc_disjoint_Ioc_of_le le_rfl
    have hm {x y : ℝ} (h : x ≤ y) : x/T ≤ y/T := div_le_div_of_nonneg_right h hT0.le
    refine ⟨E₁ ∩ E₂, (region_mono measurableSet_Ioc measurableSet_Ioc
      (Ioc_subset_Ioc le_rfl (hm (by linarith))) _ hE₁).inter (region_mono measurableSet_Ioc
        measurableSet_Ioc (Ioc_subset_Ioc (hm (by linarith)) le_rfl) _ hE₂), ?_, ?_⟩
    · rw [batchLaw, region_pair n measurableSet_Ioc measurableSet_Ioc hdis hE₁ hE₂]
      exact (min_le_right _ _).trans (mul_le_mul hp₁ hp₂ hq.le measureReal_nonneg)
    · rintro w ⟨hwE₁, hwE₂⟩ s hs
      push_cast
      have hmδ : 0 ≤ (m:ℝ)*δ' := by positivity
      have h3 := hw₁ w hwE₁
      rcases le_total s d with hsd | hsd
      · have h4 := h3.at_time hd (t := a+s) ⟨by linarith [hs.1], by linarith⟩
        have h5 := hg s 0
        rw [sub_zero, abs_of_nonneg hs.1] at h5
        have h6 : |(a+s-a)/d*(g d - g 0)| ≤ K*d := by
          rw [abs_mul, add_sub_cancel_left, abs_of_nonneg (div_nonneg hs.1 hd.le)]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hd).mpr hsd)).trans hy
        have h7 : K*s ≤ K*d := mul_le_mul_of_nonneg_left hsd hK.le
        rw [abs_le] at h4 h5 h6 ⊢
        constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
      · have h4 := h3.at_time hd (t := a+d) ⟨by linarith, le_rfl⟩
        rw [add_sub_cancel_left, div_self hd.ne', one_mul] at h4
        have h5 := hw₂ w hwE₂ (s-d) ⟨by linarith, by linarith [hs.2]⟩
        rw [show a+d+(s-d) = a+s by ring, show d+(s-d) = s by ring, add_zero] at h5
        rw [abs_le] at h4 h5 ⊢
        constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- **The path stays close to any Lipschitz curve** with a probability that does not depend on the
curve, the place, and the length up to H. -/
theorem follow {K H δ : ℝ} (hK : 0 < K) (hH : 0 < H) (hδ : 0 < δ) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T a H' : ℝ) (g : ℝ → ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 → 0 ≤ a →
      0 ≤ H' → H' ≤ H → a+H' ≤ T → LipK K g →
      ∃ E : Set Batch, MeasurableSet[regionField (zone T a (a+H'))] E ∧ q ≤ (batchLaw n).real E ∧
        ∀ w ∈ E, ∀ s ∈ Icc 0 H', |batchZ n T w (a+s) - batchZ n T w a - (g s - g 0)| ≤ δ := by
  have h1 : Tendsto (fun d : ℝ => √(4*d) + 4*K*d) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun d : ℝ => √(4*d) + 4*K*d := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨d, h2, hd⟩ := ((h1.eventually_le_const (show 0 < δ/4 by positivity)).and
    self_mem_nhdsWithin).exists
  have hd : 0 < d := hd
  have hs := Real.sqrt_nonneg (4*d)
  have hKd : 0 < K*d := by positivity
  let m := ⌈H/d⌉₊
  let δ' := δ/(4*(m+1))
  have hδ' : 0 < δ' := by positivity
  have hmδ : m*δ' ≤ δ/4 := by
    unfold δ'
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hδ4 : δ' ≤ δ/4 := by
    unfold δ'
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by
      have : (0:ℝ) ≤ m := Nat.cast_nonneg _
      linarith)
  obtain ⟨q, N, hq, h⟩ := follow_steps (δ := δ/2) hK hd hδ' (by linarith) (by linarith)
    (by positivity) m
  refine ⟨q, N, hq, fun n T a H' g hT hN hn ha h0 hH' haT hg => ?_⟩
  have h3 : H ≤ m*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  obtain ⟨E, hE, hp, hw⟩ := h n T a H' g hT hN hn ha h0 (by linarith) haT hg
  exact ⟨E, hE, hp, fun w hwE s hs => (hw w hwE s hs).trans (by linarith)⟩

/-! ### The start in a window -/

theorem ioc_left (c : ℝ) (w : Batch) (t : ℝ) (_ht : t ≤ c) :
    ∀ᶠ t' in 𝓝[>] t, countIn (Ioc t' c) w = countIn (Ioc t c) w := by
  have h : ∀ i, ∀ᶠ v in 𝓝[>] t, (v < w.2 i ↔ t < w.2 i) := fun i => by
    rcases le_or_gt (w.2 i) t with h | h
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact iff_of_false (fun h' => (h'.trans_le h).not_gt hv) h.not_gt
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with v hv
      exact iff_of_true hv h
  filter_upwards [eventually_all.mpr h] with v hv
  exact count_congr fun i => and_congr_left fun _ => hv i

/-- The mean number of points in a window of length h. -/
def meanIn (T h : ℝ) : ℝ≥0 := (T^2*h).toNNReal

theorem meanIn_coe {T h : ℝ} (hh : 0 ≤ h) : (meanIn T h : ℝ) = T^2*h :=
  Real.coe_toNNReal _ (by positivity)

theorem sqrt_mean {T h : ℝ} (hT : 0 < T) : √(T^2*h) = T*√h := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le]

/-- The start to the right of p. -/
theorem right_start : ∃ c B Q : ℝ, 0 < c ∧ 0 < B ∧ 0 < Q ∧ ∀ (n : ℕ) (T p h K : ℝ), 1 ≤ T →
    (n:ℝ) = T^3 → 0 ≤ p → 0 < h → p+h ≤ T → Q ≤ T^2*h → 0 ≤ K → K*√h ≤ 1 →
    ∃ E : Set Batch, MeasurableSet[regionField (zone T p (p+h))] E ∧
      c/(T*√h) ≤ (batchLaw n).real E ∧ ∀ w ∈ E,
        (∀ s ∈ Icc 0 h, K*s ≤ 1/T + (batchZ n T w (p+s) - batchZ n T w p) ∧
          batchZ n T w (p+s) - batchZ n T w p ≤ B*√h) ∧
        √h ≤ batchZ n T w (p+h) - batchZ n T w p := by
  obtain ⟨c, B, Q, hc, hB, hQ, hstart⟩ := near_start
  refine ⟨c, B, Q, hc, hB, by linarith, fun n T p h K hT1 hn hp hh hpT hq hK hKh => ?_⟩
  have hT : 0 < T := by linarith
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  have hss : √h*√h = h := Real.mul_self_sqrt hh.le
  let q := meanIn T h
  have hqe : (q:ℝ) = T^2*h := meanIn_coe hh.le
  have hqs : √(q:ℝ) = T*√h := by rw [hqe, sqrt_mean hT]
  let κ := T^2*h + K*T*h
  have hκ1 : (q:ℝ) ≤ κ := by rw [hqe]; exact le_add_of_nonneg_right (by positivity)
  have hκ2 : κ ≤ q + √q := by
    rw [hqs, hqe]
    have : K*T*h = (K*√h)*(T*√h) := by linear_combination (-(K*T))*hss
    unfold κ; rw [this]
    linarith [mul_le_of_le_one_left (by positivity : 0 ≤ T*√h) hKh]
  have hprob := (hstart q κ (by rw [hqe]; exact hq)).1 hκ1 hκ2
  have hb : 0 < h/T := by positivity
  let φ (u : ℝ) := p/T + h/T*u
  let E : Set Batch :=
    {w | ∀ t ∈ Icc (p/T) (p/T+h/T), κ*((t-p/T)/(h/T)) - 1 ≤ countIn (Ioc (p/T) t) w ∧
      countIn (Ioc (p/T) t) w ≤ q*((t-p/T)/(h/T)) + B*√q} ∩
      countIn (Ioc (p/T) (p/T+h/T)) ⁻¹' {k : ℕ | κ + √q ≤ k}
  have hE : MeasurableSet[countField (Ioc (p/T) (p/T+h/T))] E :=
    (meas_band (by fun_prop) (by fun_prop)
      (fun _ hu => ⟨measurableSet_Ioc, Ioc_subset_Ioc le_rfl hu.2⟩)
      fun w u hu => ioc_right _ w u hu.1).inter
      (countIn_field measurableSet_Ioc Subset.rfl .of_discrete)
  have hzone : zone T p (p+h) = Ioc (p/T) (p/T+h/T) := by rw [zone, add_div]
  have hlaw := move_law uniformTime uniformTime (n:ℝ≥0) q (φ := φ) (by fun_prop)
    (A := Ioc (p/T) (p/T+h/T)) measurableSet_Ioc
    (fun S hS hsub => affine_mean (by positivity) hb
      (by rw [← add_div]; exact (div_le_one hT).mpr hpT)
      (by rw [hqe, NNReal.coe_natCast, hn]; field_simp) hS hsub) hE
  have hpre : High q κ B ⊆ mapBatch φ ⁻¹' E := by
    have hcnt (u : ℝ) (w : Batch) :
        countIn (Ioc (p/T) (p/T+h/T*u)) (mapBatch φ w) = countIn (Ioc 0 u) w := by
      refine (show countIn (Ioc (p/T) (p/T+h/T*u)) (mapBatch φ w) =
        countIn (φ ⁻¹' Ioc (p/T) (p/T+h/T*u)) w from rfl).trans (count_congr fun i => ?_)
      simp only [φ, mem_preimage, mem_Ioc, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hb,
        add_le_add_iff_left, mul_le_mul_iff_right₀ hb]
    rintro w ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · have h3 := h1 ((t-p/T)/(h/T)) ⟨div_nonneg (by linarith [ht.1]) hb.le,
        (div_le_one hb).mpr (by linarith [ht.2])⟩
      rwa [← hcnt, mul_div_cancel₀ _ hb.ne', add_sub_cancel] at h3
    · have h4 : κ + √q ≤ (countIn (Ioc 0 1) w : ℝ) := h2
      rw [← hcnt, mul_one] at h4
      exact h4
  refine ⟨E, hzone ▸ countField_le_region measurableSet_Ioc _ hE, ?_, ?_⟩
  · have h1 : (batchLaw n).real E = (poissonSample uniformTime q).real (mapBatch φ ⁻¹' E) :=
      congrArg ENNReal.toReal hlaw
    rw [h1, ← hqs]
    exact hprob.trans (measureReal_mono hpre)
  · rintro w ⟨h1, h2⟩
    have hinc (s : ℝ) (h0 : 0 ≤ s) : batchZ n T w (p+s) - batchZ n T w p =
        ((countIn (Ioc (p/T) (p/T+s/T)) w:ℝ) - T^2*s)/T := by
      rw [batchZ_inc hT hn (by linarith), zone, add_div, add_sub_cancel_left]
    constructor
    · intro s hs'
      have h3 := h1 (p/T+s/T) ⟨le_add_of_nonneg_right (div_nonneg hs'.1 hT.le),
        add_le_add le_rfl (div_le_div_of_nonneg_right hs'.2 hT.le)⟩
      rw [add_sub_cancel_left, show s/T/(h/T) = s/h by field_simp, hqs, hqe] at h3
      have e1 : κ*(s/h) = T^2*s + K*T*s := by unfold κ; field_simp
      have e2 : T^2*h*(s/h) = T^2*s := by field_simp
      rw [e1, e2] at h3
      rw [hinc s hs'.1]
      constructor
      · rw [← add_div, le_div_iff₀ hT]; linarith [h3.1]
      · rw [div_le_iff₀ hT]; linarith [h3.2]
    · have h3 : κ + √q ≤ (countIn (Ioc (p/T) (p/T+h/T)) w : ℝ) := h2
      rw [hinc h hh.le, le_div_iff₀ hT]
      rw [hqs] at h3
      have : 0 ≤ K*T*h := by positivity
      unfold κ at h3
      linarith

/-- The start to the left of p. -/
theorem left_start : ∃ c B Q : ℝ, 0 < c ∧ 0 < B ∧ 0 < Q ∧ ∀ (n : ℕ) (T p h K : ℝ), 1 ≤ T →
    (n:ℝ) = T^3 → 0 < h → h ≤ p → p ≤ T → Q ≤ T^2*h → 0 ≤ K → K*√h ≤ 1 →
    ∃ E : Set Batch, MeasurableSet[regionField (zone T (p-h) p)] E ∧
      c/(T*√h) ≤ (batchLaw n).real E ∧ ∀ w ∈ E,
        (∀ s ∈ Icc 0 h, K*s ≤ batchZ n T w (p-s) - batchZ n T w p ∧
          batchZ n T w (p-s) - batchZ n T w p ≤ B*√h) ∧
        √h ≤ batchZ n T w (p-h) - batchZ n T w p := by
  obtain ⟨c, B, Q, hc, hB, hQ, hstart⟩ := near_start
  refine ⟨c, B, Q, hc, hB, by linarith, fun n T p h K hT1 hn hh hp hpT hq hK hKh => ?_⟩
  have hT : 0 < T := by linarith
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  have hss : √h*√h = h := Real.mul_self_sqrt hh.le
  let q := meanIn T h
  have hqe : (q:ℝ) = T^2*h := meanIn_coe hh.le
  have hqs : √(q:ℝ) = T*√h := by rw [hqe, sqrt_mean hT]
  let κ := T^2*h - K*T*h
  have hκ1 : κ ≤ q := by rw [hqe]; exact sub_le_self _ (by positivity)
  have hκ2 : q - √q ≤ κ := by
    rw [hqs, hqe]
    have : K*T*h = (K*√h)*(T*√h) := by linear_combination (-(K*T))*hss
    unfold κ; rw [this]
    linarith [mul_le_of_le_one_left (by positivity : 0 ≤ T*√h) hKh]
  have hprob := (hstart q κ (by rw [hqe]; exact hq)).2 hκ2 hκ1
  have hb : 0 < h/T := by positivity
  let a := (p-h)/T
  have ha : 0 ≤ a := div_nonneg (by linarith) hT.le
  have hab : a + h/T = p/T := by unfold a; rw [← add_div]; congr 1; ring
  let φ (u : ℝ) := a + h/T*(1-u)
  let E : Set Batch :=
    {w | ∀ t ∈ Icc a (p/T), q*((p/T-t)/(h/T)) - B*√q ≤ countIn (Ioc t (p/T)) w ∧
      countIn (Ioc t (p/T)) w ≤ κ*((p/T-t)/(h/T))} ∩
      countIn (Ioc a (p/T)) ⁻¹' {k : ℕ | k ≤ κ - √q}
  have hE : MeasurableSet[countField (Ioc a (p/T))] E :=
    (meas_band (by fun_prop) (by fun_prop)
      (fun _ hu => ⟨measurableSet_Ioc, Ioc_subset_Ioc hu.1 le_rfl⟩)
      fun w u hu => ioc_left _ w u hu.2.le).inter
      (countIn_field measurableSet_Ioc Subset.rfl .of_discrete)
  have hlaw := move_law uniformTime uniformTime (n:ℝ≥0) q (φ := φ) (by fun_prop)
    (A := Ioc a (p/T)) measurableSet_Ioc (fun S hS hsub => ?_) hE
  swap
  · -- the reflected window has the same mean counts
    have h1 := affine_mean (r := (n:ℝ≥0)) (q := q) ha hb
      (by rw [hab]; exact (div_le_one hT).mpr hpT)
      (by rw [hqe, NNReal.coe_natCast, hn]; field_simp) hS (by rwa [hab])
    rw [h1]
    congr 1
    let R := (fun u => a + h/T*u) ⁻¹' S
    have hR : MeasurableSet R := hS.preimage (by fun_prop)
    have hR1 : R ⊆ Ioc 0 1 := fun u hu => by
      obtain ⟨h1, h2⟩ := hsub hu
      rw [← hab] at h2
      exact ⟨by nlinarith, by nlinarith⟩
    have h2 : φ ⁻¹' S = (fun u => 1-u) ⁻¹' R := rfl
    have h3 : (fun u : ℝ => 1-u) ⁻¹' R ⊆ Ico 0 1 := fun u hu => by
      have := hR1 hu
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    rw [h2, uniform_real hR hR1, ← uniform_ico, measureReal_def, measureReal_def,
      Measure.restrict_apply (hR.preimage (by fun_prop)), inter_eq_self_of_subset_left h3,
      (Measure.measurePreserving_sub_left volume (1:ℝ)).measure_preimage hR.nullMeasurableSet]
  have hcnt (u : ℝ) (w : Batch) :
      countIn (Ioc (p/T-h/T*u) (p/T)) (mapBatch φ w) = countIn (Ico 0 u) w := by
    refine (show countIn (Ioc (p/T-h/T*u) (p/T)) (mapBatch φ w) =
      countIn (φ ⁻¹' Ioc (p/T-h/T*u) (p/T)) w from rfl).trans (count_congr fun i => ?_)
    simp only [φ, mem_preimage, mem_Ioc, mem_Ico, ← hab]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hpre : ∀ᵐ w ∂poissonSample uniformTime q, w ∈ Low q κ B → w ∈ mapBatch φ ⁻¹' E := by
    filter_upwards [no_point uniformTime q 0] with w h0 ⟨h1, h2⟩
    have hle (u : ℝ) : countIn (Ico 0 u) w ≤ countIn (Ioc 0 u) w := by
      rw [count_congr (S := Ico 0 u) (S' := Ioo 0 u) fun i =>
        ⟨fun h => ⟨h.1.lt_of_ne (h0 i).symm, h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩]
      exact countIn_mono Ioo_subset_Ioc_self w
    refine ⟨fun t ht => ?_, ?_⟩
    · set u := (p/T-t)/(h/T)
      have hu : u ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith [ht.2]) hb.le,
        (div_le_one hb).mpr (by linarith [ht.1])⟩
      have ht' : t = p/T - h/T*u := by unfold u; rw [mul_div_cancel₀ _ hb.ne']; ring
      rw [ht', hcnt]
      refine ⟨?_, (Nat.cast_le.mpr (hle u)).trans (h1 u hu).2⟩
      rcases hu.1.eq_or_lt with h4 | h4
      · rw [← h4, mul_zero]
        have : 0 ≤ B*√q := by positivity
        linarith [(countIn (Ico 0 0) w).cast_nonneg (α := ℝ)]
      refine le_of_tendsto (((show Continuous fun v : ℝ => q*v - B*√q by fun_prop).tendsto
        u).mono_left nhdsWithin_le_nhds : Tendsto (fun v : ℝ => q*v - B*√q) (𝓝[<] u) _) ?_
      filter_upwards [Ioo_mem_nhdsLT h4] with v hv
      refine (h1 v ⟨hv.1.le, hv.2.le.trans hu.2⟩).1.trans (Nat.cast_le.mpr (countIn_mono ?_ w))
      exact fun z hz => ⟨hz.1.le, hz.2.trans_lt hv.2⟩
    · change (countIn (Ioc a (p/T)) (mapBatch φ w) : ℝ) ≤ κ - √q
      have h3 : (countIn (Ioc 0 1) w : ℝ) ≤ κ - √q := h2
      have h4 := hcnt 1 w
      rw [mul_one, show p/T-h/T = a by linarith] at h4
      rw [h4]
      exact (Nat.cast_le.mpr (hle 1)).trans h3
  refine ⟨E, countField_le_region measurableSet_Ioc _ hE, ?_, ?_⟩
  · have h1 : (batchLaw n).real E = (poissonSample uniformTime q).real (mapBatch φ ⁻¹' E) :=
      congrArg ENNReal.toReal hlaw
    rw [h1, ← hqs]
    exact hprob.trans (ENNReal.toReal_mono (by finiteness) (measure_mono_ae hpre))
  · rintro w ⟨h1, h2⟩
    have hinc (s : ℝ) (h0 : 0 ≤ s) : batchZ n T w (p-s) - batchZ n T w p =
        (T^2*s - (countIn (Ioc (p/T-s/T) (p/T)) w:ℝ))/T := by
      have := batchZ_inc hT hn (show p-s ≤ p by linarith) w
      rw [zone, sub_sub_cancel, sub_div p s T] at this
      rw [← neg_sub, this, ← neg_div]; congr 1; ring
    constructor
    · intro s hs'
      have h3 := h1 (p/T-s/T) ⟨by
        have := div_le_div_of_nonneg_right hs'.2 hT.le
        linarith, sub_le_self _ (div_nonneg hs'.1 hT.le)⟩
      rw [sub_sub_cancel, show s/T/(h/T) = s/h by field_simp, hqs, hqe] at h3
      have e1 : κ*(s/h) = T^2*s - K*T*s := by unfold κ; field_simp
      have e2 : T^2*h*(s/h) = T^2*s := by field_simp
      rw [e1, e2] at h3
      rw [hinc s hs'.1]
      constructor
      · rw [le_div_iff₀ hT]; linarith [h3.2]
      · rw [div_le_iff₀ hT]; linarith [h3.1]
    · have h3 : (countIn (Ioc a (p/T)) w : ℝ) ≤ κ - √q := h2
      rw [hinc h hh.le, le_div_iff₀ hT, show p/T-h/T = a by linarith]
      rw [hqs] at h3
      have : 0 ≤ K*T*h := by positivity
      unfold κ at h3
      linarith

/-! ### The bands -/

/-- A window that is small in all the ways that the bands need. -/
theorem small_window {K B H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < H ∧ K*√h ≤ 1/2 ∧ B*√h + K*h + √h ≤ δ/2 := by
  have h1 : Tendsto (fun h : ℝ => K*√h) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => K*√h := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h : ℝ => B*√h + K*h + √h) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => B*√h + K*h + √h := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨h, h3, h4, h5⟩ := ((h1.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)).and
    ((h2.eventually_le_const (show 0 < δ/2 by positivity)).and (Ioo_mem_nhdsGT hH))).exists
  exact ⟨h, h5.1, h5.2, h3, h4⟩

theorem band_scale {c Q h q δ : ℝ} (hc : 0 < c) (hh : 0 < h) (hq : 0 < q) (hδ : 0 < δ) (N : ℝ) :
    0 < c/√h*q ∧ ∀ T : ℝ, max (max 1 N) (max (Q/h) (2/δ)) ≤ T →
      1 ≤ T ∧ N ≤ T ∧ Q ≤ T^2*h ∧ 1/T ≤ δ/2 ∧ c/√h*q/T = c/(T*√h)*q := by
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  refine ⟨by positivity, fun T hT => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : (1 ≤ T ∧ N ≤ T) ∧ Q/h ≤ T ∧ 2/δ ≤ T := by
    simpa only [max_le_iff] using hT
  have hT0 : 0 < T := by linarith
  refine ⟨h1, h2, ?_, ?_, by field_simp⟩
  · have := (div_le_iff₀ hh).mp h3
    nlinarith [mul_nonneg (mul_nonneg hT0.le hh.le) (sub_nonneg.mpr h1)]
  · have := (div_le_iff₀ hδ).mp h4
    rw [div_le_iff₀ hT0]; linarith

/-- **The path to the right of an observation at p** stays between g and g+δ, with probability at
least c/T. The first term 1/T is the observation at p. -/
theorem right_band {K H₀ H δ : ℝ} (hK : 0 < K) (hH₀ : 0 < H₀) (hH : 0 < H) (hδ : 0 < δ) :
    ∃ c N : ℝ, 0 < c ∧ ∀ (n : ℕ) (T p H' : ℝ) (g : ℝ → ℝ), N ≤ T → (n:ℝ) = T^3 → 0 ≤ p →
      H₀ ≤ H' → H' ≤ H → p+H' ≤ T → LipK K g → g 0 = 0 →
      ∃ E : Set Batch, MeasurableSet[regionField (zone T p (p+H'))] E ∧
        c/T ≤ (batchLaw n).real E ∧ ∀ w ∈ E, ∀ s ∈ Icc 0 H',
          g s ≤ 1/T + (batchZ n T w (p+s) - batchZ n T w p) ∧
          1/T + (batchZ n T w (p+s) - batchZ n T w p) ≤ g s + δ := by
  obtain ⟨c, B, Q, hc, hB, hQ, hstart⟩ := right_start
  obtain ⟨h, hh, hhH, hKh, hsm⟩ := small_window (K := K) (B := B) hH₀ hδ
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  obtain ⟨q, N, hq, hfar⟩ := follow hK hH (show 0 < √h/2 by positivity)
  obtain ⟨hc', hscale⟩ := band_scale (Q := Q) hc hh hq hδ N
  refine ⟨c/√h*q, max (max 1 N) (max (Q/h) (2/δ)), hc',
    fun n T p H' g hN hn hp h0 hH' hpT hg hg0 => ?_⟩
  obtain ⟨hT1, hNT, hQT, hT, he⟩ := hscale T hN
  have hT0 : 0 < T := by linarith
  have hKh' : K*h ≤ √h/2 := by
    have : K*h = (K*√h)*√h := by rw [mul_assoc, Real.mul_self_sqrt hh.le]
    rw [this]; nlinarith
  obtain ⟨E₁, hE₁, hp₁, hw₁⟩ := hstart n T p h K hT1 hn hp hh (by linarith) hQT hK.le (by linarith)
  obtain ⟨E₂, hE₂, hp₂, hw₂⟩ := hfar n T (p+h) (H'-h) (fun s => g (h+s)) hT1 hNT hn (by linarith)
    (by linarith) (by linarith) (by linarith) (hg.shift h)
  rw [show p+h+(H'-h) = p+H' by ring] at hE₂
  have hdis : Disjoint (zone T p (p+h)) (zone T (p+h) (p+H')) := Ioc_disjoint_Ioc_of_le le_rfl
  have hm {x y : ℝ} (h : x ≤ y) : x/T ≤ y/T := div_le_div_of_nonneg_right h hT0.le
  have : IsProbabilityMeasure (batchLaw n) := inferInstance
  refine ⟨E₁ ∩ E₂, (region_mono measurableSet_Ioc measurableSet_Ioc
    (Ioc_subset_Ioc le_rfl (hm (by linarith))) _ hE₁).inter (region_mono measurableSet_Ioc
      measurableSet_Ioc (Ioc_subset_Ioc (hm (by linarith)) le_rfl) _ hE₂), ?_, ?_⟩
  · rw [batchLaw, region_pair n measurableSet_Ioc measurableSet_Ioc hdis hE₁ hE₂, he]
    exact mul_le_mul hp₁ hp₂ hq.le measureReal_nonneg
  · rintro w ⟨hwE₁, hwE₂⟩ s hs'
    obtain ⟨h1, h2⟩ := hw₁ w hwE₁
    have hgh := abs_le.mp (hg h 0)
    rw [sub_zero, hg0, sub_zero, abs_of_pos hh] at hgh
    have h1T : 0 < 1/T := by positivity
    rcases le_total s h with hsh | hsh
    · obtain ⟨h3, h4⟩ := h1 s ⟨hs'.1, hsh⟩
      have h5 := abs_le.mp (hg s 0)
      rw [sub_zero, hg0, sub_zero, abs_of_nonneg hs'.1] at h5
      have h6 : K*s ≤ K*h := mul_le_mul_of_nonneg_left hsh hK.le
      exact ⟨by linarith [h5.2], by linarith [h5.1]⟩
    · have h3 := abs_le.mp (hw₂ w hwE₂ (s-h) ⟨by linarith, by linarith [hs'.2]⟩)
      rw [show p+h+(s-h) = p+s by ring, show h+(s-h) = s by ring, add_zero] at h3
      have h4 := (h1 h ⟨hh.le, le_rfl⟩).2
      exact ⟨by linarith [h3.1, hgh.2], by linarith [h3.2, hgh.1]⟩

/-- **The path to the left of p** stays between g and g+δ, with probability at least c/T. -/
theorem left_band {K H₀ H δ : ℝ} (hK : 0 < K) (hH₀ : 0 < H₀) (hH : 0 < H) (hδ : 0 < δ) :
    ∃ c N : ℝ, 0 < c ∧ ∀ (n : ℕ) (T p H' : ℝ) (g : ℝ → ℝ), N ≤ T → (n:ℝ) = T^3 → p ≤ T →
      H₀ ≤ H' → H' ≤ H → H' ≤ p → LipK K g → g 0 = 0 →
      ∃ E : Set Batch, MeasurableSet[regionField (zone T (p-H') p)] E ∧
        c/T ≤ (batchLaw n).real E ∧ ∀ w ∈ E, ∀ s ∈ Icc 0 H',
          g s ≤ batchZ n T w (p-s) - batchZ n T w p ∧
          batchZ n T w (p-s) - batchZ n T w p ≤ g s + δ := by
  obtain ⟨c, B, Q, hc, hB, hQ, hstart⟩ := left_start
  obtain ⟨h, hh, hhH, hKh, hsm⟩ := small_window (K := K) (B := B) hH₀ hδ
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  obtain ⟨q, N, hq, hfar⟩ := follow hK hH (show 0 < √h/4 by positivity)
  obtain ⟨hc', hscale⟩ := band_scale (Q := Q) hc hh hq hδ N
  refine ⟨c/√h*q, max (max 1 N) (max (Q/h) (2/δ)), hc',
    fun n T p H' g hN hn hpT h0 hH' hp hg hg0 => ?_⟩
  obtain ⟨hT1, hNT, hQT, hT, he⟩ := hscale T hN
  have hT0 : 0 < T := by linarith
  have hKh' : K*h ≤ √h/2 := by
    have : K*h = (K*√h)*√h := by rw [mul_assoc, Real.mul_self_sqrt hh.le]
    rw [this]; nlinarith
  obtain ⟨E₁, hE₁, hp₁, hw₁⟩ := hstart n T p h K hT1 hn hh (by linarith) hpT hQT hK.le
    (by linarith)
  obtain ⟨E₂, hE₂, hp₂, hw₂⟩ := hfar n T (p-H') (H'-h) (fun s => g (H'-s)) hT1 hNT hn
    (by linarith) (by linarith) (by linarith) (by linarith) (hg.back H')
  rw [show p-H'+(H'-h) = p-h by ring] at hE₂
  have hdis : Disjoint (zone T (p-h) p) (zone T (p-H') (p-h)) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).symm
  have hm {x y : ℝ} (h : x ≤ y) : x/T ≤ y/T := div_le_div_of_nonneg_right h hT0.le
  have : IsProbabilityMeasure (batchLaw n) := inferInstance
  refine ⟨E₁ ∩ E₂, (region_mono measurableSet_Ioc measurableSet_Ioc
    (Ioc_subset_Ioc (hm (by linarith)) le_rfl) _ hE₁).inter (region_mono measurableSet_Ioc
      measurableSet_Ioc (Ioc_subset_Ioc le_rfl (hm (by linarith))) _ hE₂), ?_, ?_⟩
  · rw [batchLaw, region_pair n measurableSet_Ioc measurableSet_Ioc hdis hE₁ hE₂, he]
    exact mul_le_mul hp₁ hp₂ hq.le measureReal_nonneg
  · rintro w ⟨hwE₁, hwE₂⟩ s hs'
    obtain ⟨h1, h2⟩ := hw₁ w hwE₁
    have hgh := abs_le.mp (hg h 0)
    rw [sub_zero, hg0, sub_zero, abs_of_pos hh] at hgh
    rcases le_total s h with hsh | hsh
    · obtain ⟨h3, h4⟩ := h1 s ⟨hs'.1, hsh⟩
      have h5 := abs_le.mp (hg s 0)
      rw [sub_zero, hg0, sub_zero, abs_of_nonneg hs'.1] at h5
      have h6 : K*s ≤ K*h := mul_le_mul_of_nonneg_left hsh hK.le
      exact ⟨by linarith [h5.2], by linarith [h5.1]⟩
    · have h3 := abs_le.mp (hw₂ w hwE₂ (H'-s) ⟨by linarith [hs'.2], by linarith⟩)
      have h4 := abs_le.mp (hw₂ w hwE₂ (H'-h) ⟨by linarith, le_rfl⟩)
      rw [show p-H'+(H'-s) = p-s by ring, sub_sub_cancel, sub_zero] at h3
      rw [show p-H'+(H'-h) = p-h by ring, sub_sub_cancel, sub_zero] at h4
      have h5 := (h1 h ⟨hh.le, le_rfl⟩).2
      exact ⟨by linarith [h3.1, h4.2, hgh.2], by linarith [h3.2, h4.1, hgh.1]⟩

end OracleCount.CLT

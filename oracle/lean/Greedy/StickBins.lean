import Greedy.StickNoise
import Mathlib.Data.Set.Order

/-! # Bins with a useless cut inside

If a continuous function goes up and then down, or down and then up, some bin has a point inside where a
cut removes no bias. The same holds for all bins with nearly the same ends, and `tilt` is small in a
neighbourhood of that point. -/

open MeasureTheory Set Filter OracleCount
open scoped Topology ENNReal
noncomputable section
namespace GreedyCandidates
variable {f g : ℝ → ℝ} {a u c x y z : ℝ}

theorem tilt_neg (f : ℝ → ℝ) (a u c : ℝ) : tilt (fun x => -f x) a u c = -tilt f a u c := by
  unfold tilt; simp only [intervalIntegral.integral_neg]; ring

/-- Near a top there is a bin whose tilt has both signs. -/
theorem top_bin (hf : Continuous f) (hxy : x < y) (hyz : y < z) (h1 : f x < f y) (h2 : f z < f y) :
    ∃ a c u v, x < a ∧ a < u ∧ u < c ∧ a < v ∧ v < c ∧ c < z ∧ tilt f a u c < 0 ∧ 0 < tilt f a v c := by
  obtain ⟨h, hh, hh'⟩ := exists_between (max_lt h1 h2)
  have hx := (le_max_left _ _).trans_lt hh
  have hz := (le_max_right _ _).trans_lt hh
  -- the last point before y and the first point after y at the height h
  let A := Icc x y ∩ f ⁻¹' {h}
  let C := Icc y z ∩ f ⁻¹' {h}
  have cA : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have cC : IsCompact C := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have nA : A.Nonempty := by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hxy.le hf.continuousOn ⟨hx.le, hh'.le⟩
    exact ⟨t, ht, e⟩
  have nC : C.Nonempty := by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hyz.le hf.continuousOn ⟨hz.le, hh'.le⟩
    exact ⟨t, ht, e⟩
  obtain ⟨a, ha, hmax⟩ := cA.exists_isGreatest nA
  obtain ⟨c, hc, hmin⟩ := cC.exists_isLeast nC
  have fa : f a = h := ha.2
  have fc : f c = h := hc.2
  have xa : x < a := ha.1.1.lt_of_ne fun e => by rw [← e] at fa; linarith
  have ay : a < y := ha.1.2.lt_of_ne fun e => by rw [e] at fa; linarith
  have yc : y < c := hc.1.1.lt_of_ne fun e => by rw [← e] at fc; linarith
  have cz : c < z := hc.1.2.lt_of_ne fun e => by rw [e] at fc; linarith
  have ac := ay.trans yc
  have above : ∀ t ∈ Ioo a c, h < f t := by
    intro t ht
    by_contra! hn
    rcases le_total t y with h' | h'
    · obtain ⟨s, hs, e⟩ := intermediate_value_Icc h' hf.continuousOn ⟨hn, hh'.le⟩
      linarith [hmax ⟨⟨(xa.trans ht.1).le.trans hs.1, hs.2⟩, e⟩, hs.1, ht.1]
    · obtain ⟨s, hs, e⟩ := intermediate_value_Icc' h' hf.continuousOn ⟨hn, hh'.le⟩
      linarith [hmin ⟨⟨hs.1, hs.2.trans (ht.2.trans cz).le⟩, e⟩, hs.2, ht.2]
  have int (s t : ℝ) := hf.intervalIntegrable (μ := volume) s t
  -- the mean is above h
  set I := ∫ s in a..c, f s
  have mean : h*(c-a) < I := by
    have : 0 < ∫ s in a..c, (f s - h) := intervalIntegral.integral_pos ac (by fun_prop)
      (fun s hs => sub_nonneg.mpr (by
        rcases hs.2.eq_or_lt with e | e
        · rw [e, fc]
        · exact (above s ⟨hs.1, e⟩).le)) ⟨y, ⟨ay.le, yc.le⟩, sub_pos.mpr hh'⟩
    rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul] at this
    linarith
  have hd (t : ℝ) : HasDerivAt (fun t => tilt f a t c) (f t*(c-a) - I) t := by
    have h1 := (intervalIntegral.integral_hasDerivAt_right (int a t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).mul_const (c-a)
    have h2 := ((hasDerivAt_id t).sub_const a).const_mul I
    exact (h1.sub h2).congr_deriv (by ring)
  have ta : tilt f a a c = 0 := by simp [tilt]
  have tc : tilt f a c c = 0 := by simp [tilt]
  have da : f a*(c-a) - I < 0 := by rw [fa]; linarith
  have dc : f c*(c-a) - I < 0 := by rw [fc]; linarith
  have e1 : ∀ᶠ t in 𝓝[>] a, tilt f a t c < 0 := by
    have : Tendsto (slope (fun t => tilt f a t c) a) (𝓝[>] a) _ := ((hasDerivAt_iff_tendsto_slope.mp (hd a)).mono_left (nhdsWithin_mono a (by intro t ht; exact ne_of_gt ht)))
    filter_upwards [this.eventually_lt_const da, self_mem_nhdsWithin] with t h1 (h2 : a < t)
    rw [slope_def_field, ta, sub_zero, div_lt_iff₀ (sub_pos.mpr h2), zero_mul] at h1
    exact h1
  have e2 : ∀ᶠ t in 𝓝[<] c, 0 < tilt f a t c := by
    have : Tendsto (slope (fun t => tilt f a t c) c) (𝓝[<] c) _ := ((hasDerivAt_iff_tendsto_slope.mp (hd c)).mono_left (nhdsWithin_mono c (by intro t ht; exact ne_of_lt ht)))
    filter_upwards [this.eventually_lt_const dc, self_mem_nhdsWithin] with t h1 (h2 : t < c)
    rw [slope_def_field, tc, sub_zero, div_lt_iff_of_neg (sub_neg.mpr h2), zero_mul] at h1
    exact h1
  obtain ⟨u, hu, hu'⟩ := (e1.and (Ioo_mem_nhdsGT ac)).exists
  obtain ⟨v, hv, hv'⟩ := (e2.and (Ioo_mem_nhdsLT ac)).exists
  exact ⟨a, c, u, v, xa, hu'.1, hu'.2, hv'.1, hv'.2, cz, hu, hv⟩

/-- The same for every function that is neither increasing nor decreasing. -/
theorem turn_bin (hf : Continuous f) (h1 : ¬MonotoneOn f (Icc 0 1)) (h2 : ¬AntitoneOn f (Icc 0 1)) :
    ∃ a c u v, 0 < a ∧ a < u ∧ u < c ∧ a < v ∧ v < c ∧ c < 1 ∧ tilt f a u c < 0 ∧ 0 < tilt f a v c := by
  obtain ⟨x, hx, y, _, z, hz, hxy, hyz, h⟩ := not_monotoneOn_not_antitoneOn_iff_exists_lt_lt.mp ⟨h1, h2⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨a, c, u, v, p1, p2, p3, p4, p5, p6, p7, p8⟩ := top_bin hf hxy hyz h1 h2
    exact ⟨a, c, u, v, hx.1.trans_lt p1, p2, p3, p4, p5, p6.trans_le hz.2, p7, p8⟩
  · obtain ⟨a, c, u, v, p1, p2, p3, p4, p5, p6, p7, p8⟩ :=
      top_bin (f := fun x => -f x) hf.neg hxy hyz (neg_lt_neg h1) (neg_lt_neg h2)
    rw [tilt_neg] at p7 p8
    exact ⟨a, c, v, u, hx.1.trans_lt p1, p4, p5, p2, p3, p6.trans_le hz.2, by linarith, by linarith⟩

theorem tilt_cont (hf : Continuous f) : Continuous fun p : ℝ × ℝ × ℝ => tilt f p.1 p.2.1 p.2.2 := by
  have e : (fun p : ℝ × ℝ × ℝ => tilt f p.1 p.2.1 p.2.2) = fun p =>
      (prim f p.2.1 - prim f p.1)*(p.2.2-p.1) - (prim f p.2.2 - prim f p.1)*(p.2.1-p.1) := by
    ext p; rw [tilt, prim_sub hf, prim_sub hf]
  have := prim_cont hf
  rw [e]; fun_prop

theorem tilt_cont_mid (hf : Continuous f) (a c : ℝ) : Continuous fun t => tilt f a t c := by
  have e : (fun t => tilt f a t c) = fun t =>
      (prim f t - prim f a)*(c-a) - (prim f c - prim f a)*(t-a) := by
    ext t; rw [tilt, prim_sub hf, prim_sub hf]
  have := prim_cont hf
  rw [e]; fun_prop

/-- Bins with nearly the same ends: both signs, and f is not constant on the common part. -/
structure Turn (f : ℝ → ℝ) (a c r lo hi : ℝ) : Prop where
  pos : 0 < r
  left : r < a
  order : lo < hi
  inl : a + 2*r ≤ lo
  inr : hi + 2*r ≤ c
  right : c + r < 1
  zero : ∀ a' ∈ Icc (a-r) (a+r), ∀ c' ∈ Icc (c-r) (c+r), ∃ x ∈ Icc lo hi, tilt f a' x c' = 0
  uneven : ∃ x ∈ Icc (a+r) (c-r), ∃ y ∈ Icc (a+r) (c-r), f x ≠ f y

theorem below_all : ∀ s : List ℝ, (∀ x ∈ s, 0 < x) → ∃ r > 0, ∀ x ∈ s, r ≤ x
  | [], _ => ⟨1, one_pos, by simp⟩
  | y :: s, h => by
    obtain ⟨r, r0, hr⟩ := below_all s fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨min y r, lt_min (h y List.mem_cons_self) r0, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [min_le_left _ _, (min_le_right _ _).trans (hr x hx)]

theorem stable (hf : Continuous f) {v : ℝ} (hu : tilt f a u c < 0) (hv : 0 < tilt f a v c) :
    ∃ δ > 0, ∀ a' c', |a'-a| < δ → |c'-c| < δ → tilt f a' u c' < 0 ∧ 0 < tilt f a' v c' := by
  have near (t : ℝ) : Tendsto (fun r : ℝ × ℝ => tilt f r.1 t r.2) (𝓝 (a,c)) (𝓝 (tilt f a t c)) :=
    ((tilt_cont hf).comp (show Continuous fun r : ℝ × ℝ => (r.1, t, r.2) by fun_prop)).tendsto (a,c)
  have ev := ((near u).eventually_lt_const hu).and ((near v).eventually_const_lt hv)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ, δ0, fun a' c' h1 h2 => hδ (y := (a',c')) ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨h1, h2⟩

theorem not_const (p2 : a < u) (p3 : u < c) (hu : tilt f a u c < 0) :
    ∃ s ∈ Ioo a c, ∃ t ∈ Ioo a c, f s ≠ f t := by
  by_contra! hc
  have e (t : ℝ) (h1 : a ≤ t) (h2 : t ≤ c) : ∫ x in a..t, f x = (t-a)*f u := by
    have h : ∫ x in a..t, f x = ∫ _ in a..t, f u := by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ x : ℝ, x ≠ c := (measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := c)))
      filter_upwards [this] with x hx h
      rw [uIoc_of_le h1] at h
      exact hc x ⟨h.1, (h.2.trans h2).lt_of_ne hx⟩ u ⟨p2, p3⟩
    rw [h, intervalIntegral.integral_const, smul_eq_mul]
  rw [tilt, e u p2.le p3.le, e c (p2.trans p3).le le_rfl] at hu
  linarith

theorem room {δ lo hi s t : ℝ} (h0 : 0 < δ) (h1 : 0 < a) (h2 : c < 1) (h3 : a < lo) (h4 : hi < c) (h5 : a < s)
    (h6 : s < c) (h7 : a < t) (h8 : t < c) : ∃ r > 0, r ≤ δ/2 ∧ r ≤ a/2 ∧ r ≤ (1-c)/2 ∧ r ≤ (lo-a)/2 ∧
      r ≤ (c-hi)/2 ∧ r ≤ s-a ∧ r ≤ c-s ∧ r ≤ t-a ∧ r ≤ c-t := by
  obtain ⟨r, r0, hr⟩ := below_all [δ/2, a/2, (1-c)/2, (lo-a)/2, (c-hi)/2, s-a, c-s, t-a, c-t] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hr
  exact ⟨r, r0, hr⟩

theorem exists_turn (hf : Continuous f) (h1 : ¬MonotoneOn f (Icc 0 1)) (h2 : ¬AntitoneOn f (Icc 0 1)) :
    ∃ a c r lo hi, Turn f a c r lo hi := by
  obtain ⟨a, c, u, v, p1, p2, p3, p4, p5, p6, hu, hv⟩ := turn_bin hf h1 h2
  have ac := p2.trans p3
  obtain ⟨s, hs, t, ht, hst⟩ := not_const p2 p3 hu
  obtain ⟨δ, δ0, hδ⟩ := stable hf hu hv
  have uv : u ≠ v := fun e => by rw [e] at hu; linarith
  obtain ⟨r, r0, b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := room δ0 p1 p6 (lt_min p2 p4) (max_lt p3 p5) hs.1 hs.2 ht.1 ht.2
  have zero : ∀ a' ∈ Icc (a-r) (a+r), ∀ c' ∈ Icc (c-r) (c+r), ∃ x ∈ Icc (min u v) (max u v), tilt f a' x c' = 0 := by
    intro a' ha' c' hc'
    have h := hδ a' c' (abs_lt.mpr ⟨by linarith [ha'.1], by linarith [ha'.2]⟩)
      (abs_lt.mpr ⟨by linarith [hc'.1], by linarith [hc'.2]⟩)
    have cont := tilt_cont_mid hf a' c'
    obtain ⟨x, hx, e⟩ := intermediate_value_uIcc (a := u) (b := v) cont.continuousOn
      (show (0:ℝ) ∈ uIcc (tilt f a' u c') (tilt f a' v c') from mem_uIcc.mpr (Or.inl ⟨h.1.le, h.2.le⟩))
    exact ⟨x, hx, e⟩
  exact ⟨a, c, r, min u v, max u v,
    { pos := r0
      left := by linarith
      order := min_lt_max.mpr uv
      inl := by linarith
      inr := by linarith
      right := by linarith
      zero := zero
      uneven := ⟨s, ⟨by linarith, by linarith⟩, t, ⟨by linarith, by linarith⟩, hst⟩ }⟩

/-- The places in [lo,hi] where |tilt| ≤ ε have length at least K ε. -/
theorem flat_places (hf : Continuous f) {lo hi : ℝ} (h : lo < hi) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) :
    ∃ K > 0, ∀ a c, 0 ≤ a → a ≤ lo → hi ≤ c → c ≤ 1 → (∃ x ∈ Icc lo hi, tilt f a x c = 0) → ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ENNReal.ofReal (K*ε) ≤ volume {u | u ∈ Icc lo hi ∧ |tilt f a u c| ≤ ε} := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨min (1/(2*B+1)) ((hi-lo)/2), lt_min (by positivity) (by linarith), fun a c ha hal hhc hc ⟨x, hx, e⟩ ε hε hε1 => ?_⟩
  set K := min (1/(2*B+1)) ((hi-lo)/2)
  have K0 : 0 < K := lt_min (by positivity) (by linarith)
  have K1 : K*(2*B+1) ≤ 1 := by
    have : K ≤ 1/(2*B+1) := min_le_left _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have K2 : K ≤ (hi-lo)/2 := min_le_right _ _
  have bd {s t : ℝ} (h1 : 0 ≤ min s t) (h2 : max s t ≤ 1) : |∫ x in s..t, f x| ≤ B * |t-s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hB x ⟨h1.trans hx.1.le, hx.2.trans h2⟩
  have close (u : ℝ) (hu : u ∈ Icc lo hi) (hd : |u-x| ≤ K*ε) : |tilt f a u c| ≤ ε := by
    have e1 : tilt f a u c = (∫ t in x..u, f t)*(c-a) - (∫ t in a..c, f t)*(u-x) := by
      have adj := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) a x) (hf.intervalIntegrable x u)
      have : tilt f a u c = tilt f a u c - tilt f a x c := by rw [e, sub_zero]
      rw [this, tilt, tilt, ← adj]; ring
    have b1 := bd (s := x) (t := u) (le_min (h0.trans hx.1) (h0.trans hu.1)) (max_le (hx.2.trans h1) (hu.2.trans h1))
    have ac : a ≤ c := by linarith [hx.1, hx.2]
    have b2 := bd (s := a) (t := c) (le_min ha (ha.trans ac)) (max_le (ac.trans hc) hc)
    rw [abs_of_nonneg (sub_nonneg.mpr ac)] at b2
    have n1 := abs_nonneg (u-x)
    rw [e1]
    calc _ ≤ |(∫ t in x..u, f t)*(c-a)| + |(∫ t in a..c, f t)*(u-x)| := abs_sub _ _
      _ = |(∫ t in x..u, f t)| * (c-a) + |(∫ t in a..c, f t)| * |u-x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ac)]
      _ ≤ (B * |u-x|) * 1 + (B*1) * |u-x| := by
          gcongr
          · linarith
          · exact b2.trans (by gcongr; linarith)
      _ = 2*B * |u-x| := by ring
      _ ≤ 2*B*(K*ε) := by gcongr
      _ ≤ ε := by nlinarith [mul_nonneg K0.le hε]
  have Kε : K*ε ≤ (hi-lo)/2 := by nlinarith
  have Kε0 : 0 ≤ K*ε := by positivity
  rcases le_total x ((lo+hi)/2) with h | h
  · calc _ = volume (Icc x (x+K*ε)) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ _ := measure_mono fun u hu => by
          have hu' : u ∈ Icc lo hi := ⟨hx.1.trans hu.1, by linarith [hu.2]⟩
          exact ⟨hu', close u hu' (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)⟩
  · calc _ = volume (Icc (x-K*ε) x) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ _ := measure_mono fun u hu => by
          have hu' : u ∈ Icc lo hi := ⟨by linarith [hu.1], hu.2.trans hx.2⟩
          exact ⟨hu', close u hu' (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)⟩

end GreedyCandidates

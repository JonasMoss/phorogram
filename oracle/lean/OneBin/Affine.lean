import OneBin.Step

/-! # Greedy splitting and the middle rule, for a linear density

For a density of slope β on [0,1] the bias of a window falls by a multiple of p(1-p) at the cut p. So
without noise the best candidate is the one nearest the middle. With noise the mean loss changes by
O(L^(3/4)) if the first cut is made there, where L is the length of the window in units of n^(-1/3).
The pathwise bound is `error_le`, with the sample in place of the Brownian path. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OracleCount.RandomCuts.OneBin
open SharpRisk

variable {f g : ℝ → ℝ} {n m : ℕ} {a w α β H : ℝ}

/-- The density is α + βx on [0,1]. -/
def Linear (f : ℝ → ℝ) (α β : ℝ) : Prop := ∀ x ∈ Icc (0:ℝ) 1, f x = α + β*x

theorem Linear.prim_diff (hf : Linear f α β) (hc : Continuous f) {l r : ℝ} (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) :
    prim f r - prim f l = α*(r-l) + β*(r^2-l^2)/2 := by
  rw [prim_sub hc]
  have e : ∫ x in l..r, f x = ∫ x in l..r, (α + β*x) := intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le h] at hx; exact hf x ⟨hl.trans hx.1, hx.2.trans hr⟩
  rw [e, intervalIntegral.integral_add intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

theorem Linear.bias_eq (hf : Linear f α β) (hc : Continuous f) {l r : ℝ} (hl : 0 ≤ l) (h : l < r) (hr : r ≤ 1) :
    SharpRisk.bias f l r = β^2*(r-l)^3/12 := by
  have hp : r-l ≠ 0 := (sub_pos.mpr h).ne'
  have e : SharpRisk.bias f l r = ∫ x in l..r, β^2*(x-(l+r)/2)^2 := by
    rw [SharpRisk.bias, hf.prim_diff hc hl h.le hr]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h.le] at hx
    rw [hf x ⟨hl.trans hx.1, hx.2.trans hr⟩, ← mul_pow]
    congr 1
    field_simp; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x^2), integral_pow]
  norm_num; ring

/-- The error of the counts on the window, on a scale where the slope is one. -/
def path (f : ℝ → ℝ) (X : Fin n → ℝ) (a w Λ x : ℝ) : ℝ := √Λ * dev f X a w (x/Λ)

theorem path_inc (X : Fin n → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (s t : ℝ) :
    (path f X a w Λ (Λ*t) - path f X a w Λ (Λ*s))^2/(Λ*t-Λ*s) = (dev f X a w t - dev f X a w s)^2/(t-s) := by
  unfold path
  rw [mul_div_cancel_left₀ _ hΛ.ne', mul_div_cancel_left₀ _ hΛ.ne', ← mul_sub, ← mul_sub, mul_pow, Real.sq_sqrt hΛ.le,
    mul_div_mul_left _ _ hΛ.ne']

theorem winCost_path (hD : Dens f g) (hf : Linear f α β) (hb : Bin a w) {Λ : ℝ} (hΛ : 0 < Λ)
    (hc : Λ^3 = n*β^2*w^3) (X : Fin n → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    winCost f X a w s t = cost (path f X a w Λ) (Λ*s) (Λ*t) := by
  obtain ⟨h1, h2, h3⟩ := hb
  have p1 := mul_lt_mul_of_pos_left hst h2
  have p2 := mul_le_mul_of_nonneg_left ht h2.le
  rw [winCost_eq hD.cont X h2 hs hst, hf.bias_eq hD.cont (by positivity) (by linarith) (by linarith), cost, path_inc X hΛ,
    ← mul_sub, mul_pow Λ, hc]
  ring

/-- The cost of a window inside the window. -/
theorem winCost_sub (X : Fin n → ℝ) (b u s t : ℝ) :
    winCost f X (a+b*w) (u*w) s t = winCost f X a w (b+u*s) (b+u*t) := by
  unfold winCost
  rw [show a+b*w+u*w*s = a+w*(b+u*s) by ring, show a+b*w+u*w*t = a+w*(b+u*t) by ring]

theorem last_path (hD : Dens f g) (hf : Linear f α β) (hb : Bin a w) {Λ : ℝ} (hΛ : 0 < Λ)
    (hc : Λ^3 = n*β^2*w^3) (X : Fin n → ℝ) {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) {b u : ℝ} (hb0 : 0 ≤ b) (hu : 0 < u)
    (hbu : b + u ≤ 1) :
    lastCost (winCost f X (a+b*w) (u*w)) V 0 1 = final (path f X a w Λ) V (Λ*b) (Λ*b+Λ*u) := by
  rw [lastCost_map (K := cost (path f X a w Λ)) (r := 1) (l := Λ*b) (w := Λ*u) one_pos hV fun s t hs hst ht => ?_, one_mul,
    lastCost_model]
  have h1 := mul_lt_mul_of_pos_left hst hu
  have h2 := mul_le_mul_of_nonneg_left ht hu.le
  rw [winCost_sub, winCost_path hD hf hb hΛ hc X (by positivity) (by linarith) (by linarith), one_mul]
  congr 1 <;> ring

/-- The candidate nearest the middle. -/
def middle (U : Fin (m+1) → ℝ) : Fin (m+1) := atBest (Mid U) id 0

theorem middle_meas : Measurable (middle (m := m)) :=
  atBest_meas (fun i => mid_meas i) (fun _ => measurable_const) measurable_const

theorem middle_eq {U : Fin (m+1) → ℝ} {i : Fin (m+1)} (h : Mid U i) : middle U = i := atBest_mid h _ _

/-- The error of the forced cut, for one sample. -/
theorem cut_error (hD : Dens f g) (hf : Linear f α β) (hb : Bin a w) {Λ : ℝ} (hΛ : 0 < Λ)
    (hc : Λ^3 = n*β^2*w^3) (X : Fin n → ℝ) {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) (hM : ∃ i, Mid (V []) i) :
    ENNReal.ofReal |lastCost (winCost f X a w) V 0 1 -
      (lastCost (winCost f X a (V [] (middle (V []))*w)) (below false V) 0 1 +
        lastCost (winCost f X (a+V [] (middle (V []))*w) ((1-V [] (middle (V [])))*w)) (below true V) 0 1)| ≤
      errBound (path f X a w Λ) (V []) Λ := by
  obtain ⟨i, hi⟩ := hM
  rw [middle_eq hi]
  have hp := hV [] i
  have e0 := last_path hD hf hb hΛ hc X hV (b := 0) (u := 1) le_rfl one_pos (by norm_num)
  have e1 := last_path hD hf hb hΛ hc X (hV.below false) (b := 0) (u := V [] i) le_rfl hp.1 (by linarith [hp.2])
  have e2 := last_path hD hf hb hΛ hc X (hV.below true) (b := V [] i) (u := 1-V [] i) hp.1.le (sub_pos.mpr hp.2) (by linarith)
  simp only [zero_mul, add_zero, one_mul, mul_zero, zero_add, mul_one] at e0 e1
  have h := error_le (w := path f X a w Λ) hV hΛ hi
  have e3 : forced (path f X a w Λ) V Λ = final (path f X a w Λ) (below false V) 0 (Λ*V [] i) +
      final (path f X a w Λ) (below true V) (Λ*V [] i) (Λ*V [] i+Λ*(1-V [] i)) := by
    rw [show Λ*V [] i+Λ*(1-V [] i) = Λ by ring, forced, atBest_mid hi, place_zero, mul_comm]
  rw [e0, e1, e2, ← e3]
  exact h

/-! ### The mean over the sample -/

/-- The noise of a bin has mean at most the height of the density. -/
theorem noise_mean (hD : Dens f g) (hH : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ H) (hn : 0 < n) (hb : Bin a w) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ 1) :
    ∫⁻ X : Fin n → ℝ, ENNReal.ofReal ((dev f X a w t - dev f X a w s)^2/(t-s)) ∂iidLaw (densLaw f) n ≤ ENNReal.ofReal H := by
  obtain ⟨h1, h2, h3⟩ := hb
  have p1 := mul_lt_mul_of_pos_left hst h2
  have p2 := mul_le_mul_of_nonneg_left ht h2.le
  have hs' : 0 ≤ w*s := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp := sub_pos.mpr hst
  obtain ⟨i, e⟩ := hD.mass_var hn (l := a+w*s) (r := a+w*t) (by positivity) (by linarith) (by linarith)
  have e1 (X : Fin n → ℝ) : (dev f X a w t - dev f X a w s)^2/(t-s) = n/(w*(t-s)) * massErr f X (a+w*s) (a+w*t)^2 := by
    have := massErr_add f X (l := a) (u := a+w*s) (r := a+w*t) (by linarith) (by linarith)
    rw [dev, dev, ← mul_sub, ← mul_sub, ← this, add_sub_cancel_left, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have e2 : prim f (a+w*t) - prim f (a+w*s) ≤ H*(w*(t-s)) := by
    rw [prim_sub hD.cont]
    have := intervalIntegral.integral_mono_on (μ := volume) (show a+w*s ≤ a+w*t by linarith) (hD.cont.intervalIntegrable _ _)
      (intervalIntegrable_const (c := H)) fun x hx => hH x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine this.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  simp only [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (ae_of_all _ fun X => by positivity), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left e (by positivity)).trans ?_)
  rw [div_mul_div_cancel₀' hn'.ne', div_le_iff₀ (by positivity)]
  exact e2

/-- The mean of the pathwise bound. -/
theorem err_mean (hD : Dens f g) (hH : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ H) (hH0 : 0 ≤ H) (hn : 0 < n) (hb : Bin a w) {Λ : ℝ} (hΛ : 0 < Λ)
    {U : Fin (m+1) → ℝ} (hU : ∀ i, U i ∈ Ioo (0:ℝ) 1) :
    ∫⁻ X : Fin n → ℝ, errBound (path f X a w Λ) U Λ ∂iidLaw (densLaw f) n ≤
      ENNReal.ofReal H + ∑ i, (ENNReal.ofReal (2*H) + ENNReal.ofReal (Λ^(3/4:ℝ)*(1+2*H)) * gaps U i) := by
  have := hD.prob
  have dm := dev_meas f n a w
  have e0 (X : Fin n → ℝ) : (path f X a w Λ Λ - path f X a w Λ 0)^2/(Λ-0) = (dev f X a w 1 - dev f X a w 0)^2/(1-0) := by
    have := path_inc (f := f) (a := a) (w := w) X hΛ 0 1
    simpa using this
  have bm (i) : Measurable fun X : Fin n → ℝ => bump (path f X a w Λ) 0 Λ (place 0 Λ (U i)) := by
    unfold bump path; fun_prop
  have b1 (i) : ∫⁻ X : Fin n → ℝ, ENNReal.ofReal (bump (path f X a w Λ) 0 Λ (place 0 Λ (U i))) ∂iidLaw (densLaw f) n ≤
      ENNReal.ofReal (2*H) := by
    have h1 := noise_mean hD hH hn hb le_rfl (hU i).1 (hU i).2.le
    have h2 := noise_mean hD hH hn hb (hU i).1.le (hU i).2 le_rfl
    have q0 : 0 < U i - 0 := by linarith [(hU i).1]
    have q1 := sub_pos.mpr (hU i).2
    calc _ ≤ ∫⁻ X : Fin n → ℝ, (ENNReal.ofReal ((dev f X a w (U i) - dev f X a w 0)^2/(U i-0)) +
          ENNReal.ofReal ((dev f X a w 1 - dev f X a w (U i))^2/(1-U i))) ∂iidLaw (densLaw f) n := by
          refine lintegral_mono fun X => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have j1 := path_inc (f := f) (a := a) (w := w) X hΛ 0 (U i)
          have j2 := path_inc (f := f) (a := a) (w := w) X hΛ (U i) 1
          rw [mul_zero] at j1
          rw [mul_one] at j2
          have : 0 ≤ (path f X a w Λ Λ - path f X a w Λ 0)^2/(Λ-0) := by rw [sub_zero]; positivity
          rw [bump, place_zero, mul_comm (U i), j1, j2]
          linarith
      _ ≤ ENNReal.ofReal H + ENNReal.ofReal H := by
          rw [lintegral_add_left (by have := dm (U i); have := dm 0; fun_prop)]
          exact add_le_add h1 h2
      _ = _ := by rw [← ENNReal.ofReal_add hH0 hH0, two_mul]
  have b0 (i) (X : Fin n → ℝ) : 0 ≤ bump (path f X a w Λ) 0 Λ (place 0 Λ (U i)) :=
    bump_nonneg (place_mem hΛ (hU i)).1 (place_mem hΛ (hU i)).2
  unfold errBound
  have pm (x : ℝ) : Measurable fun X : Fin n → ℝ => path f X a w Λ x := (dm _).const_mul _
  rw [lintegral_add_left (by have := pm Λ; have := pm 0; fun_prop), lintegral_finsetSum _ fun i _ => by have := bm i; fun_prop]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · simp only [e0]
    exact noise_mean hD hH hn hb le_rfl one_pos le_rfl
  · rw [lintegral_add_left (bm i).ennreal_ofReal, lintegral_mul_const _ (by have := bm i; fun_prop)]
    refine add_le_add (b1 i) (mul_le_mul_left ?_ _)
    have hq : 0 ≤ Λ^(3/4:ℝ) := by positivity
    simp only [ENNReal.ofReal_mul hq]
    rw [lintegral_const_mul _ (by have := bm i; fun_prop)]
    refine mul_le_mul_right ?_ _
    simp only [fun X => ENNReal.ofReal_add zero_le_one (b0 i X)]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_add zero_le_one (by positivity)]
    exact add_le_add le_rfl (b1 i)

/-- An additive function of windows. -/
def Additive (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ a w, Bin a w → ∀ p ∈ Ioo (0:ℝ) 1, T a w = T a (p*w) + T (a+p*w) ((1-p)*w)

/-- **For a linear density a forced cut near the middle costs O(L^(3/4)).** -/
theorem Linear.falls (hD : Dens f g) (hf : Linear f α β) (hβ : β ≠ 0) (hH : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ H) (hH0 : 0 ≤ H)
    (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : ℝ → ℝ → ℝ), Additive T → ∀ n : ℕ, 0 < n → ∀ a w, Bin a w → 1 ≤ (n:ℝ)^(1/3:ℝ)*w →
      Falls (fun a w => |windowRisk (m+1) f n a w - T a w|) (pickLaw (middle (m := m))) a w (D*((n:ℝ)^(1/3:ℝ)*w)^(3/4:ℝ)) := by
  set σ := ∑ i : Fin (m+1), ∫ U, (gaps U i).toReal ∂fracs m
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => integral_nonneg fun U => ENNReal.toReal_nonneg
  set b := |β|^(2/3:ℝ) with hbd
  have b0 : 0 < b := Real.rpow_pos_of_pos (abs_pos.mpr hβ) _
  have b3 : b^3 = β^2 := by rw [hbd, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  refine ⟨H + (m+1)*(2*H) + b^(3/4:ℝ)*(1+2*H)*σ, by positivity, fun T hT n hn a w hb hL => ?_⟩
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set L := (n:ℝ)^(1/3:ℝ)*w with hLd
  have L0 : 0 < L := by linarith
  have r3 : ((n:ℝ)^(1/3:ℝ))^3 = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  set Λ := b*L with hΛd
  have hΛ : 0 < Λ := by positivity
  have hc : Λ^3 = n*β^2*w^3 := by rw [hΛd, hLd, mul_pow, mul_pow, r3, b3]; ring
  have q0 : 0 ≤ Λ^(3/4:ℝ)*(1+2*H) := by positivity
  let Q (V : Tree (Fin (m+1) → ℝ)) : ℝ := H + ∑ i, (2*H + Λ^(3/4:ℝ)*(1+2*H)*(gaps (V []) i).toReal)
  have root := measurePreserving_eval_infinitePi (fun _ : List Bool => fracs m) []
  have ig (i : Fin (m+1)) : Integrable (fun U : Fin (m+1) → ℝ => (gaps U i).toReal) (fracs m) :=
    integrable_toReal_of_lintegral_ne_top (gaps_meas i).aemeasurable (gaps_mean i).ne
  have iV (i : Fin (m+1)) : Integrable (fun V : Tree (Fin (m+1) → ℝ) => (gaps (V []) i).toReal) (cutLaw (m+1)) :=
    (root.integrable_comp (ig i).aestronglyMeasurable).mpr (ig i)
  have eV (i : Fin (m+1)) : ∫ V : Tree (Fin (m+1) → ℝ), (gaps (V []) i).toReal ∂cutLaw (m+1) = ∫ U, (gaps U i).toReal ∂fracs m := by
    have := integral_map root.measurable.aemeasurable (f := fun U : Fin (m+1) → ℝ => (gaps U i).toReal)
      (by rw [root.map_eq]; exact (ig i).aestronglyMeasurable)
    rw [root.map_eq] at this
    exact this.symm
  have i1 (i : Fin (m+1)) : Integrable (fun V : Tree (Fin (m+1) → ℝ) => 2*H + Λ^(3/4:ℝ)*(1+2*H)*(gaps (V []) i).toReal) (cutLaw (m+1)) :=
    (integrable_const _).add ((iV i).const_mul _)
  have i2 : Integrable (fun V : Tree (Fin (m+1) → ℝ) => ∑ i, (2*H + Λ^(3/4:ℝ)*(1+2*H)*(gaps (V []) i).toReal)) (cutLaw (m+1)) :=
    integrable_finsetSum _ fun i _ => i1 i
  refine falls_of_cut hD hb middle_meas (hT a w hb) (Q := Q) ((integrable_const H).add i2) ?_ ?_
  · have e : ∫ V, Q V ∂cutLaw (m+1) = H + ((m+1)*(2*H) + Λ^(3/4:ℝ)*(1+2*H)*σ) := by
      simp only [Q]
      rw [integral_add (integrable_const H) i2, integral_finsetSum _ fun i _ => i1 i]
      simp only [fun i => integral_add (integrable_const (2*H)) ((iV i).const_mul (Λ^(3/4:ℝ)*(1+2*H))), integral_const_mul, eV]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum (f := fun i : Fin (m+1) => ∫ U, (gaps U i).toReal ∂fracs m)]
      simp only [σ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      push_cast; ring
    rw [e, hΛd, Real.mul_rpow b0.le L0.le]
    have h1 : 1 ≤ L^(3/4:ℝ) := Real.one_le_rpow hL (by norm_num)
    have h2 : H + (m+1)*(2*H) ≤ (H + (m+1)*(2*H))*L^(3/4:ℝ) := le_mul_of_one_le_right (by positivity) h1
    linarith
  · have fin : ∀ᵐ U ∂fracs m, ∀ i, gaps U i < ∞ := ae_all_iff.mpr fun i => ae_lt_top (gaps_meas i) (gaps_mean i).ne
    filter_upwards [inside_ae, root.quasiMeasurePreserving.ae exists_mid, root.quasiMeasurePreserving.ae fin] with V hV hM hF
    have hp := hV [] (middle (V []))
    have j0 := (inner_bound hD n hb.2.1 hb.1 hb.2.2 hV).1
    have j1 := (inner_bound hD n (hb.left hp).2.1 (hb.left hp).1 (hb.left hp).2.2 (hV.below false)).1
    have j2 := (inner_bound hD n (hb.right hp).2.1 (hb.right hp).1 (hb.right hp).2.2 (hV.below true)).1
    have Q0 : 0 ≤ Q V := add_nonneg hH0 (Finset.sum_nonneg fun i _ => by
      have : 0 ≤ (gaps (V []) i).toReal := ENNReal.toReal_nonneg
      positivity)
    have h := (lintegral_mono fun X : Fin n → ℝ => cut_error hD hf hb hΛ hc X hV hM).trans
      (err_mean hD hH hH0 hn hb hΛ (hV []))
    have e : ENNReal.ofReal H + ∑ i, (ENNReal.ofReal (2*H) + ENNReal.ofReal (Λ^(3/4:ℝ)*(1+2*H)) * gaps (V []) i) =
        ENNReal.ofReal (Q V) := by
      rw [ENNReal.ofReal_add hH0 (Finset.sum_nonneg fun i _ => by
        have : 0 ≤ (gaps (V []) i).toReal := ENNReal.toReal_nonneg
        positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => by
        have : 0 ≤ (gaps (V []) i).toReal := ENNReal.toReal_nonneg
        positivity]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg q0 ENNReal.toReal_nonneg), ENNReal.ofReal_mul q0, ENNReal.ofReal_toReal (hF i).ne]
    rw [e] at h
    have j3 : Integrable (fun X : Fin n → ℝ => lastCost (winCost f X a (V [] (middle (V []))*w)) (below false V) 0 1 +
        lastCost (winCost f X (a+V [] (middle (V []))*w) ((1-V [] (middle (V [])))*w)) (below true V) 0 1)
        (iidLaw (densLaw f) n) := j1.add j2
    rw [fixedRisk, cutRisk, fixedRisk, fixedRisk, ← integral_add j1 j2, ← integral_sub j0 j3]
    refine abs_integral_le_integral_abs.trans ?_
    have j4 := (j0.sub j3).abs.aestronglyMeasurable
    simp only [Pi.sub_apply] at j4
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) j4]
    exact ENNReal.toReal_le_of_le_ofReal Q0 h

end OracleCount.RandomCuts.OneBin

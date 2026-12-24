module

public import LineThreshold.Basic

/-! # Knots for a monotone tail

p decreases on [r,∞) and p(x) ≤ 2/x there. The function w(x) = x^{-1/4} + p(x)^{1/4} decreases to
zero. The knots are the points where w falls by 1/m. There are at most 3m of them, the last one is
at least m⁴/16, and for each bin the length times the squared drop of p is at most C r^{-1/4}/m³. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineThreshold
variable {p : ℝ → ℝ} {r : ℝ} {m : ℕ}

/-- The bound for one bin [a,b), in terms of y = a^{-1/4}, z = b^{-1/4}, c = p(a)^{1/4} and
d = p(b)^{1/4}. -/
theorem step_algebra {a b y z c d δ : ℝ} (hz : 0 < z) (hzy : z ≤ y) (hd : 0 ≤ d)
    (hdc : d ≤ c) (hc : c ≤ 2*y) (hy : y ≤ 6*z) (hδ : 0 ≤ δ) (h : (y-z)+(c-d) ≤ δ)
    (ha : a*y^4 = 1) (hb : b*z^4 = 1) :
    (b-a)*(c^4-d^4)^2 ≤ 5308416*y*δ^3 := by
  have hy0 : 0 < y := hz.trans_le hzy
  have hc0 : 0 ≤ c := hd.trans hdc
  have h1 (s t : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (hst : s-t ≤ δ) : s^4-t^4 ≤ 4*s^3*δ := by
    have hs : 0 ≤ s := ht.trans hts
    have h2 : t^2 ≤ s^2 := pow_le_pow_left₀ ht hts 2
    have h3 : (s+t)*(s^2+t^2) ≤ (2*s)*(2*s^2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc s^4-t^4 = (s-t)*((s+t)*(s^2+t^2)) := by ring
      _ ≤ δ*((2*s)*(2*s^2)) := mul_le_mul hst h3 (by positivity) hδ
      _ = 4*s^3*δ := by ring
  have h2 := h1 y z hz.le hzy (by linarith)
  have h3 := h1 c d hd hdc (by linarith)
  have h4 : 0 ≤ c^4-d^4 := sub_nonneg.mpr (pow_le_pow_left₀ hd hdc 4)
  have h5 : c^4-d^4 ≤ 32*y^3*δ := by
    refine h3.trans ?_
    have := pow_le_pow_left₀ hc0 hc 3
    calc 4*c^3*δ ≤ 4*(2*y)^3*δ := by gcongr
      _ = _ := by ring
  -- the length
  have h6 : (b-a)*(y^4*z^4) = y^4-z^4 := by
    calc _ = (b*z^4)*y^4 - (a*y^4)*z^4 := by ring
      _ = _ := by rw [ha, hb]; ring
  have h7 : y^4 ≤ 1296*z^4 := by
    calc y^4 ≤ (6*z)^4 := pow_le_pow_left₀ hy0.le hy 4
      _ = _ := by ring
  have h8 : 0 ≤ b-a := by
    by_contra! h9
    have : (b-a)*(y^4*z^4) < 0 := mul_neg_of_neg_of_pos h9 (by positivity)
    have := pow_le_pow_left₀ hz.le hzy 4
    linarith
  have h9 : (b-a)*y^5 ≤ 5184*δ := by
    have h10 : (b-a)*y^4*y^4 ≤ 1296*(4*y^3*δ) := by
      calc (b-a)*y^4*y^4 ≤ (b-a)*y^4*(1296*z^4) := by gcongr
        _ = 1296*((b-a)*(y^4*z^4)) := by ring
        _ ≤ _ := by rw [h6]; gcongr
    refine le_of_mul_le_mul_right ?_ (show 0 < y^3 by positivity)
    calc _ = (b-a)*y^4*y^4 := by ring
      _ ≤ _ := h10
      _ = _ := by ring
  calc (b-a)*(c^4-d^4)^2 ≤ (b-a)*(32*y^3*δ)^2 := by gcongr
    _ = 1024*((b-a)*y^5)*(y*δ^2) := by ring
    _ ≤ 1024*(5184*δ)*(y*δ^2) := by gcongr
    _ = _ := by ring

/-- **The knots.** The sequence goes on after the last knot, only to have a simple statement. -/
theorem exists_tail_knots (hr : 1 ≤ r) (ha : AntitoneOn p (Ici r)) (hc : ContinuousOn p (Ici r))
    (h0 : ∀ x ∈ Ici r, 0 ≤ p x) (h2 : ∀ x ∈ Ici r, p x ≤ 2/x) (hm : 0 < m) :
    ∃ (M : ℕ) (s : ℕ → ℝ), s 0 = r ∧ (∀ i, s i < s (i+1)) ∧ (M:ℝ) ≤ 3*m ∧ (m:ℝ)^4/16 ≤ s M ∧
      ∀ i < M, (s (i+1) - s i)*(p (s i) - p (s (i+1)))^2 ≤
        5308416*r^(-(1/4):ℝ)/(m:ℝ)^3 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let y (x : ℝ) : ℝ := x^(-(1/4):ℝ)
  let c (x : ℝ) : ℝ := (p x)^(1/4:ℝ)
  let w (x : ℝ) : ℝ := y x + c x
  have hpos {x : ℝ} (hx : x ∈ Ici r) : 0 < x := by linarith [mem_Ici.mp hx]
  have hy0 {x : ℝ} (hx : x ∈ Ici r) : 0 < y x := Real.rpow_pos_of_pos (hpos hx) _
  have hc0 (x : ℝ) (hx : x ∈ Ici r) : 0 ≤ c x := Real.rpow_nonneg (h0 x hx) _
  have hy4 {x : ℝ} (hx : x ∈ Ici r) : x*y x^4 = 1 := by
    simp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos hx).le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ (hpos hx).ne']
  have hc4 {x : ℝ} (hx : x ∈ Ici r) : c x^4 = p x := by
    simp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 x hx)]
    norm_num
  have hcy {x : ℝ} (hx : x ∈ Ici r) : c x ≤ 2*y x := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by linarith [hy0 hx]) ?_
    have h3 : y x^4 = 1/x := by
      rw [eq_div_iff (hpos hx).ne', mul_comm]; exact hy4 hx
    rw [hc4 hx, mul_pow, h3]
    refine (h2 x hx).trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (hpos hx).le
  have hwy {x : ℝ} (hx : x ∈ Ici r) : w x ≤ 3*y x := by simp only [w]; linarith [hcy hx]
  have hyanti : StrictAntiOn y (Ici r) := fun a ha b hb hab =>
    Real.rpow_lt_rpow_of_neg (hpos ha) hab (by norm_num)
  have hcanti : AntitoneOn c (Ici r) := fun a h3 b h4 hab =>
    Real.rpow_le_rpow (h0 b h4) (ha h3 h4 hab) (by norm_num)
  have hwanti : StrictAntiOn w (Ici r) := fun a ha b hb hab =>
    add_lt_add_of_lt_of_le (hyanti ha hb hab) (hcanti ha hb hab.le)
  have hrr : r ∈ Ici r := mem_Ici.mpr le_rfl
  have hyr : y r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hwc : ContinuousOn w (Ici r) :=
    (continuousOn_id.rpow_const fun x hx => .inl (hpos hx).ne').add
      (hc.rpow_const fun x _ => .inr (by norm_num))
  have hwlim : Tendsto (fun x => 3*y x) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).const_mul 3
    rwa [mul_zero] at this
  have hex (t : ℝ) (ht : 0 < t) (htr : t ≤ w r) : ∃ x ∈ Ici r, w x = t := by
    obtain ⟨N, hN, hrN⟩ := ((hwlim.eventually_le_const ht).and (eventually_ge_atTop r)).exists
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc' hrN (hwc.mono Icc_subset_Ici_self)
      (show t ∈ Icc (w N) (w r) from ⟨(hwy (mem_Ici.mpr hrN)).trans hN, htr⟩)
    exact ⟨x, hx.1, hxt⟩
  have hwr : 0 < w r := add_pos_of_pos_of_nonneg (hy0 hrr) (hc0 r hrr)
  -- the number of knots
  set M := ⌊m*w r⌋₊ - 1 with hM
  have hfl := Nat.floor_le (show 0 ≤ m*w r by positivity)
  have hfl' := Nat.lt_floor_add_one (m*w r)
  have hMlow : m*w r < M+2 := by
    have : ⌊m*w r⌋₊ ≤ M+1 := by omega
    have : (⌊m*w r⌋₊:ℝ) ≤ M+1 := by exact_mod_cast this
    linarith
  have hMup (i : ℕ) (hi : i ≤ M) (hi0 : 0 < i) : (i:ℝ)+1 ≤ m*w r := by
    have : i+1 ≤ ⌊m*w r⌋₊ := by omega
    exact le_trans (by exact_mod_cast this) hfl
  have hlev (i : ℕ) (hi : i ≤ M) : 0 < w r - i/m := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using hwr
    · rw [sub_pos, div_lt_iff₀ hm']; linarith [hMup i hi hi0]
  have hsel (i : ℕ) : ∃ x ∈ Ici r, i ≤ M → w x = w r - i/m := by
    by_cases hi : i ≤ M
    · obtain ⟨x, hx, hxt⟩ := hex _ (hlev i hi) (sub_le_self _ (by positivity))
      exact ⟨x, hx, fun _ => hxt⟩
    · exact ⟨r, hrr, fun h => absurd h hi⟩
  choose q hq hqw using hsel
  have hstep (i : ℕ) (hi : i < M) : w (q i) = w (q (i+1)) + 1/m := by
    rw [hqw i hi.le, hqw (i+1) hi]; push_cast; ring
  have hqlt (i : ℕ) (hi : i < M) : q i < q (i+1) := by
    by_contra! h3
    have h4 := hwanti.antitoneOn (hq (i+1)) (hq i) h3
    have h5 : (0:ℝ) < 1/m := by positivity
    linarith [hstep i hi]
  have hq0 : q 0 = r := hwanti.injOn (hq 0) hrr (by rw [hqw 0 (Nat.zero_le _)]; simp)
  refine ⟨M, fun i => if i ≤ M then q i else q M + (i-M:ℕ), ?_, fun i => ?_, ?_, ?_,
    fun i hi => ?_⟩
  · simp [hq0]
  · rcases lt_trichotomy i M with hi | rfl | hi
    · simp only [hi.le, Nat.succ_le_of_lt hi, ite_true]; exact hqlt i hi
    · simp
    · beta_reduce
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have : i-M < i+1-M := by omega
      have : ((i-M:ℕ):ℝ) < (i+1-M:ℕ) := by exact_mod_cast this
      linarith
  · rcases Nat.eq_zero_or_pos M with h3 | h3
    · rw [h3]; simp
    · have := hMup M le_rfl h3
      have := mul_le_mul_of_nonneg_left (hwy hrr) hm'.le
      nlinarith
  · simp only [le_refl, ite_true]
    have h3 : y (q M) ≤ 2/m := by
      have h4 := hqw M le_rfl
      have h5 : w r - M/m ≤ 2/m := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm']; linarith
      have : y (q M) ≤ w (q M) := le_add_of_nonneg_right (hc0 _ (hq M))
      linarith
    have h4 := hy4 (hq M)
    have h5 := pow_le_pow_left₀ (hy0 (hq M)).le h3 4
    have h6 : 1 ≤ q M*(2/m)^4 := by
      rw [← h4]; exact mul_le_mul_of_nonneg_left h5 (hpos (hq M)).le
    rw [div_le_iff₀ (by norm_num)]
    have h7 : q M*(2/m)^4 = q M*16/(m:ℝ)^4 := by ring
    rw [h7, le_div_iff₀ (by positivity), one_mul] at h6
    exact h6
  · simp only [hi.le, Nat.succ_le_of_lt hi, ite_true]
    have h3 := hyanti (hq i) (hq (i+1)) (hqlt i hi)
    have h4 := hcanti (hq i) (hq (i+1)) (hqlt i hi).le
    have h5 : 1/m ≤ w (q (i+1)) := by
      rw [hqw (i+1) hi, le_sub_iff_add_le, ← add_div, div_le_iff₀ hm']
      linarith [hMup (i+1) hi (Nat.succ_pos i)]
    have h6 : y (q i) ≤ 6*y (q (i+1)) := by
      have : y (q i) ≤ w (q i) := le_add_of_nonneg_right (hc0 _ (hq i))
      linarith [hstep i hi, hwy (hq (i+1))]
    have h7 := step_algebra (δ := 1/m) (hy0 (hq (i+1))) h3.le (hc0 _ (hq (i+1))) h4 (hcy (hq i))
      h6 (by positivity) (by have := hstep i hi; simp only [w] at this; linarith) (hy4 (hq i))
      (hy4 (hq (i+1)))
    rw [hc4 (hq i), hc4 (hq (i+1))] at h7
    refine h7.trans ?_
    have h8 : y (q i) ≤ y r := hyanti.antitoneOn hrr (hq i) (hq i)
    calc 5308416*y (q i)*(1/m)^3 ≤ 5308416*y r*(1/m)^3 := by gcongr
      _ = _ := by simp only [y]; field_simp

/-- A decreasing density is at most 2/x far out. -/
theorem tail_le (hp : SquareDensity p) {R : ℝ} (ha : AntitoneOn p (Ici R)) {x : ℝ} (hx : 0 < x)
    (hR : R ≤ x/2) : p x ≤ 2/x := by
  have h1 : ∫ _ in x/2..x, p x ≤ ∫ t in x/2..x, p t :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hp.integrable.intervalIntegrable fun t ht =>
        ha (hR.trans ht.1) (mem_Ici.mpr (by linarith)) ht.2
  have h2 : ∫ t in x/2..x, p t ≤ 1 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← hp.total]
    exact setIntegral_le_integral hp.integrable (Eventually.of_forall hp.nonneg)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [le_div_iff₀ hx]
  linarith

end OracleCount.LineThreshold

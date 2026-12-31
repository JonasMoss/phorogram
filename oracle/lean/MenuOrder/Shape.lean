import MenuOrder.Frame

/-! # The knots near the bump

An optimal histogram has a knot in the bump, no knot in the high parts, and its next knots on both
sides are about one unit away, where the noise is at most half the height of the bump. -/

open Set
noncomputable section
namespace OracleCount.MenuOrder

variable {b E : ℝ → ℝ → ℝ} {G W : ℝ → ℝ} {R ζ μ ε : ℝ} {K T : Set ℝ}

theorem Fit.pos (h : Fit b W K T E R μ) (hb : Bias b G R ε) {u v : ℝ} (hu : u ∈ K) (hv : v ∈ K)
    (huv : u < v) : 0 ≤ E u v := by
  have := h.low u hu v hv huv u u le_rfl le_rfl huv.le fun k _ h => h.le
  rw [hb.self, add_zero] at this
  exact (div_nonneg (sq_nonneg _) (by linarith)).trans this

theorem Fit.shrink (h : Fit b W K T E R μ) (hb : Bias b G R ε) {u u' v' v : ℝ} (hu : u ∈ K)
    (hu' : u' ∈ K) (hv' : v' ∈ K) (hv : v ∈ K) (h1 : u ≤ u') (h2 : u' < v') (h3 : v' ≤ v) :
    E u' v' ≤ E u v := by
  have e1 : E u' v' ≤ E u v' := by
    rcases h1.eq_or_lt with rfl | h1
    · exact le_rfl
    · rw [h.add u hu u' hu' v' hv' h1 h2]; linarith [h.pos hb hu hu' h1]
  refine e1.trans ?_
  rcases h3.eq_or_lt with rfl | h3
  · exact le_rfl
  · rw [h.add u hu v' hv' v hv (by linarith) h3]; linarith [h.pos hb hv' hv h3]

theorem Fit.last_le (h : Fit b W K T E R μ) {a x : ℝ} (ha : a ∈ K) (hax : a ≤ x) :
    ∃ k ∈ K, a ≤ k ∧ k ≤ x ∧ ∀ j ∈ K, k < j → x < j := by
  obtain ⟨k, ⟨hk, hkx⟩, hm⟩ := (h.fin.subset (inter_subset_left (t := Iic x))).exists_maximal
    ⟨a, ha, hax⟩
  refine ⟨k, hk, ?_, hkx, fun j hj hkj => ?_⟩
  · by_contra hc
    exact hc (hm ⟨ha, hax⟩ (le_of_not_ge hc))
  · by_contra hc
    exact (hm ⟨hj, le_of_not_gt hc⟩ hkj.le).not_gt hkj

theorem Fit.first_gt (h : Fit b W K T E R μ) {a x : ℝ} (ha : a ∈ K) (hax : x < a) :
    ∃ k ∈ K, k ≤ a ∧ x < k ∧ ∀ j ∈ K, x < j → k ≤ j := by
  obtain ⟨k, ⟨hk, hkx⟩, hm⟩ := (h.fin.subset (inter_subset_left (t := Ioi x))).exists_minimal
    ⟨a, ha, hax⟩
  refine ⟨k, hk, ?_, hkx, fun j hj hkj => ?_⟩
  · by_contra hc
    exact hc (hm ⟨ha, hax⟩ (le_of_not_ge hc))
  · by_contra hc
    exact hc (hm ⟨hj, hkj⟩ (le_of_not_ge hc))

/-- A knot halfway up the slope is expensive. -/
theorem Fit.climb (h : Fit b W K T E R μ) (hb : Bias b G R ε) (hW : Tent W R ζ μ)
    (hs : Sizes R ζ μ ε) {a A : ℝ} (ha : a ∈ K) (hA : A ∈ K) (h1 : a ≤ -2) (h2 : -1 < A)
    (h3 : A ≤ -1 + 1/10^8) (h4 : 1/2000 < W A) : 22/10^7 ≤ E a A := by
  obtain ⟨hR, μ0, μ1, μR, ζ0, ζ1, ζR, ε0, ε1, εμ⟩ := hs
  obtain ⟨ma1, ma2⟩ := h.mem ha
  obtain ⟨mA1, mA2⟩ := h.mem hA
  obtain ⟨c, hc, c1, c2, c3⟩ := h.last_le (x := -1) ha (by linarith)
  obtain ⟨d, hd, d1, d2, d3⟩ := h.first_gt (x := c) hA (by linarith)
  have d4 := c3 d hd d2
  refine le_trans ?_ (h.shrink hb ha hc hA hA c1 (by linarith) le_rfl)
  have wc := (abs_le.1 (hW.flat c (by rw [abs_of_neg (by linarith)]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith))).2
  have e1 : (45/10^5:ℝ)^2 ≤ (W A - W c)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hx : 0 < A-c := by linarith
  rcases le_or_gt (A-c) (1/11) with h5 | h5
  · have := h.low c hc A hA (by linarith) c c le_rfl le_rfl (by linarith) fun k _ h => h.le
    rw [hb.self, add_zero] at this
    refine le_trans ?_ this
    rw [le_div_iff₀ hx]; linarith
  · have := h.low c hc A hA (by linarith) c (c+1/12) le_rfl (by linarith) (by linarith)
      fun k hk hck => by linarith [d3 k hk hck]
    have e2 := hb.low c (c+1/12) (by linarith) (by linarith) (by linarith) (by linarith)
    have e3 : 0 ≤ (W A - W c)^2/(A-c) := by positivity
    rw [add_sub_cancel_left] at e2
    norm_num at e2 ⊢
    linarith

theorem top_le {x y l : ℝ} (hx : x ≤ 1/2000) (hl0 : 0 < l) (hl : l ≤ 3/2)
    (h1 : (y-x)^2/l ≤ 1/5) : y ≤ 2 := by
  rw [div_le_iff₀ hl0] at h1
  by_contra hc
  nlinarith

/-- The positions of the knots around the bump. -/
structure Around (K : Set ℝ) (W : ℝ → ℝ) (A g g' A' : ℝ) : Prop where
  hA : A ∈ K
  hg : g ∈ K
  hg' : g' ∈ K
  hA' : A' ∈ K
  le : g ≤ g'
  A1 : A ≤ -1 + 1/10^8
  A2 : 1 - 1/10^8 ≤ A'
  g1 : -(1/10^8) ≤ g
  g2 : g' ≤ 1/10^8
  gapA : ∀ k ∈ K, A < k → g ≤ k
  gapA' : ∀ k ∈ K, k < A' → k ≤ g'
  lenA : g - A ≤ 3/2
  lenA' : A' - g' ≤ 3/2
  wA : W A ≤ 1/2000
  wA' : W A' ≤ 1/2000
  wg : W g ≤ 2
  wg' : W g' ≤ 2

set_option maxHeartbeats 800000 in
theorem Fit.around (h : Fit b W K T E R μ) (hb : Bias b G R ε) (hW : Tent W R ζ μ)
    (hs : Sizes R ζ μ ε) : ∃ A g g' A', Around K W A g g' A' := by
  have hs' := hs
  obtain ⟨hR, μ0, μ1, μR, ζ0, ζ1, ζR, ε0, ε1, εμ⟩ := hs'
  obtain ⟨a, ha, a1⟩ := h.first
  obtain ⟨a', ha', a1'⟩ := h.last
  have ma := h.mem ha
  have ma' := h.mem ha'
  have tot := h.total hb hW hs ha ha' a1 a1'
  -- no knots in the walls
  have wall : ∀ k ∈ K, 1/10^8 ≤ |k| → |k| ≤ 1-1/10^8 → False := fun k hk h1 h2 => by
    have h3 := hW.wall k h1 h2
    have h4 := abs_le.1 h2
    have := h.low a ha k hk (by linarith) a a le_rfl le_rfl (by linarith) fun k _ h => h.le
    rw [hb.self, add_zero] at this
    have h5 := h.shrink hb ha ha hk ha' le_rfl (by linarith) (by linarith)
    have wa := (abs_le.1 (hW.flat a (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith [ma.1]))).2
    have h6 : 2*R ≤ (W k - W a)^2/(k-a) := by
      rw [le_div_iff₀ (by linarith)]
      have : (2*R)^2 ≤ (W k - W a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [ma.1]
    linarith
  -- the neighbours
  obtain ⟨A, hA, A0, A1, A3⟩ := h.last_le (x := -1+1/10^8) ha (by linarith)
  have mA := h.mem hA
  obtain ⟨g, hg, g0, g1, g3⟩ := h.first_gt (x := A) ha' (by linarith)
  have g4 := A3 g hg g1
  have g5 : g ≤ 1/10^8 := by
    by_contra hc
    have g6 : 1-1/10^8 < g := by
      by_contra hc'
      exact wall g hg (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have h1 := h.low A hA g hg (by linarith) (-1+1/10^8) (1-1/10^8) A1 (by linarith)
      (by linarith) fun k hk hk1 => by linarith [g3 k hk (by linarith)]
    have h2 := hb.low (-1+1/10^8) (1-1/10^8) (by linarith) (by linarith) (by linarith)
      (by linarith)
    have h3 := h.shrink hb ha hA hg ha' A0 (by linarith) g0
    have h4 : 0 ≤ (W g - W A)^2/(g-A) := div_nonneg (sq_nonneg _) (by linarith)
    norm_num at h2 h1 tot
    linarith
  have g6 : -(1/10^8) ≤ g := by
    by_contra hc
    exact wall g hg (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith)
  obtain ⟨g', hg', k0, k1, k3⟩ := h.last_le (x := 1/10^8) hg g5
  obtain ⟨A', hA', A0', A1', A3'⟩ := h.first_gt (x := g') ha' (by linarith)
  have A4' := k3 A' hA' A1'
  have A2' : 1 - 1/10^8 ≤ A' := by
    by_contra hc
    exact wall A' hA' (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith)
  have mA' := h.mem hA'
  -- costs of the two long bins
  have bl := h.low A hA g hg g1 A g le_rfl g1.le le_rfl g3
  have br := h.low g' hg' A' hA' A1' g' A' le_rfl A1'.le le_rfl A3'
  have nl : 0 ≤ (W g - W A)^2/(g-A) := div_nonneg (sq_nonneg _) (by linarith)
  have nr : 0 ≤ (W A' - W g')^2/(A'-g') := div_nonneg (sq_nonneg _) (by linarith)
  have cl := h.shrink hb ha hA hg ha' A0 g1 g0
  have cr := h.shrink hb ha hg' hA' ha' (by linarith) A1' A0'
  have ml := hb.mono A (g-(1-2/10^8)) g g mA.1 (by linarith) (by linarith) le_rfl
    (by linarith)
  have mr := hb.mono g' g' (g'+(1-2/10^8)) A' (by linarith) le_rfl (by linarith)
    (by linarith) mA'.2
  have ll := hb.low (g-(1-2/10^8)) g (by linarith) (by linarith) (by linarith) (by linarith)
  have lr := hb.low g' (g'+(1-2/10^8)) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have lenA : g - A ≤ 3/2 := by
    by_contra hc
    have := hb.mono A (g-3/2) g g mA.1 (by linarith) (by linarith) le_rfl (by linarith)
    have := hb.low (g-3/2) g (by linarith) (by linarith) (by linarith) (by linarith)
    rw [sub_sub_cancel] at this
    norm_num at this tot
    linarith
  have lenA' : A' - g' ≤ 3/2 := by
    by_contra hc
    have := hb.mono g' g' (g'+3/2) A' (by linarith) le_rfl (by linarith) (by linarith) mA'.2
    have := hb.low g' (g'+3/2) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at this
    norm_num at this tot
    linarith
  rw [sub_sub_cancel] at ll
  rw [add_sub_cancel_left] at lr
  -- the outer knots are low
  have join : E a g + E g' A' ≤ E a a' := by
    have e1 := h.shrink hb ha ha hA' ha' le_rfl (by linarith) A0'
    have e2 := h.add a ha g hg A' hA' (by linarith) (by linarith)
    have e3 := h.shrink hb hg hg' hA' hA' k0 A1' le_rfl
    linarith
  have join' : E A g + E g A' ≤ E a a' := by
    have e1 := h.shrink hb ha hA hA' ha' A0 (by linarith) A0'
    have e2 := h.add A hA g hg A' hA' (by linarith) (by linarith)
    linarith
  have wA : W A ≤ 1/2000 := by
    by_contra hc
    have h1 : -1 < A := by
      by_contra h2
      have := (abs_le.1 (hW.flat A (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith [mA.1]))).2
      linarith
    have := h.climb hb hW hs ha hA a1 h1 A1 (by linarith)
    have := h.add a ha A hA g hg (by linarith) g1
    norm_num at ll lr tot this ⊢
    linarith
  have wA' : W A' ≤ 1/2000 := by
    by_contra hc
    have h1 : A' < 1 := by
      by_contra h2
      have := (abs_le.1 (hW.flat A' (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith [mA'.2]))).2
      linarith
    have h2 := h.flip.climb hb.flip hW.flip hs (a := -a') (A := -A') (by simpa using ha')
      (by simpa using hA') (by linarith) (by linarith) (by linarith) (by simpa using by linarith)
    simp only [neg_neg] at h2
    have h3 := h.add g hg A' hA' a' ha' (by linarith) (by linarith)
    have h4 := h.shrink hb hg hg' hA' hA' k0 A1' le_rfl
    have h5 := h.shrink hb ha hA ha' ha' A0 (by linarith) le_rfl
    have h6 := h.add A hA g hg a' ha' g1 (by linarith)
    norm_num at ll lr tot h2 ⊢
    linarith
  have tot' : E a a' ≤ 1/5 := tot.trans (by norm_num)
  have b1 := hb.nonneg A g mA.1 g1.le (by linarith)
  have b2 := hb.nonneg g' A' (by linarith) A1'.le mA'.2
  refine ⟨A, g, g', A', hA, hg, hg', hA', k0, A1, A2', g6, k1, g3, fun k hk hk1 => ?_, lenA, lenA',
    wA, wA', top_le wA (by linarith) lenA (by linarith), top_le wA' (by linarith) lenA' ?_⟩
  · by_contra hc
    exact (A3' k hk (lt_of_not_ge hc)).not_gt hk1
  · have : (W g' - W A')^2 = (W A' - W g')^2 := by ring
    rw [this]; linarith

end OracleCount.MenuOrder

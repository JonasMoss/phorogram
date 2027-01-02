module

public import StringLine.Height

/-! # The string near its ends

The slopes are nonnegative (`slope_nonneg`). Near l the path stays below ε and does not turn, and near
u it stays above 1 - ε and does not turn (`calm`). So the string does not change if the
observations at l and u are moved inside by a small amount (`IsStringOn.move`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {n m : ℕ} {X Y : Fin n → ℝ} {ε l u x y c g δ : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ}
  {L U S : ℝ → ℝ} {t w : ℕ → ℝ}

namespace LTaut

/-- **The slopes are nonnegative.** -/
theorem slope_nonneg (h : LTaut L U S ε l u m t w) (hl : S l = U l) (hu : S u = L u) (hε : 0 ≤ ε)
    (hL : Monotone L) (hLU : ∀ x y, x < y → L x ≤ U y) (hUL : ∀ x, U x ≤ L x)
    {j : ℕ} (hj : j < m) : 0 ≤ w j := by
  by_contra! hneg
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := h.neg.component hj
  have hab : t a < t b := h.strict (by omega) (by omega)
  have hc := h.neg.chord h3 h4 le_rfl hab.le le_rfl
  have h7 : S (t b) < S (t a) := by nlinarith
  have hS1 : S (t a) ≤ L (t a) := by
    rcases h5 with h5 | h5
    · rw [h5, h.zero, hl]; exact hUL l
    · linarith [h5.2.2]
  have hS1' : S (t a) ≤ U (t a) ∨ S (t a) ≤ L (t a) - ε := by
    rcases h5 with h5 | h5
    · left; rw [h5, h.zero, hl]
    · right; linarith [h5.2.2]
  rcases h6 with h6 | h6
  · have h8 : S (t b) = L (t b) := by rw [h6, h.one, hu]
    linarith [hL hab.le]
  · linarith [hLU _ _ hab]

theorem mono_path (h : LTaut L U S ε l u m t w) (hw : ∀ i < m, 0 ≤ w i) (hx : l ≤ x) (hxy : x ≤ y)
    (hy : y ≤ u) : S x ≤ S y := by
  have := h.chord (c := 0) (j := 0) (k := m) le_rfl (fun i _ hi => hw i hi) (h.zero ▸ hx) hxy
    (h.one ▸ hy)
  linarith

/-- The path cannot rise by ε close to l. -/
theorem low_start (h : LTaut L U S ε l u m t w) (hl : S l = 0) (hU0 : ∀ x, 0 ≤ U x)
    (hU1 : ∀ x, U x ≤ 1) (hL : ∀ x ∈ Ioo l (l+g), L x ≤ ε) (hε : 0 < ε) (hδ : 0 < δ) (hδg : δ < g)
    (hr : (1+ε)*δ < ε*(g-δ)) (hgu : l+g ≤ u) (hx : x ∈ Icc l (l+δ)) : S x < ε := by
  have hg : 0 < g-δ := by linarith
  obtain ⟨c, hc1, hc2⟩ := exists_between (show (1+ε)/(g-δ) < ε/δ by
    rw [div_lt_div_iff₀ hg hδ]; exact hr)
  rw [div_lt_iff₀ hg] at hc1
  rw [lt_div_iff₀ hδ] at hc2
  have hc0 : 0 < c := by by_contra! h0; nlinarith
  have hxu : x ∈ Icc l u := ⟨hx.1, by linarith [hx.2]⟩
  by_contra! hbig
  obtain ⟨i, hi, hxi⟩ := h.exists_bin hxu
  have hj : ∃ j < m, c < w j ∧ t j ≤ x := by
    by_contra! hno
    have h1 := h.neg.chord (c := -c) (j := 0) (k := i+1) hi (y := l) (z := x) (fun k _ hk => by
      have : t k ≤ x := (h.mono (show k ≤ i by omega)).trans hxi.1
      by_contra! h2
      linarith [hno k (by omega) (by linarith)]) h.zero.le hx.1 hxi.2
    rw [hl] at h1
    nlinarith [hx.2, hx.1]
  obtain ⟨j, hj, hcj, hjx⟩ := hj
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := h.component hj
  have hab : t a < t b := h.strict (by omega) (by omega)
  have hch := h.chord h3 (c := c) (fun i h7 h8 => hcj.le.trans (h4 i h7 h8)) le_rfl hab.le le_rfl
  have hSa : 0 ≤ S (t a) := by
    rcases h5 with h5 | h5
    · rw [h5, h.zero, hl]
    · linarith [h5.2.2, hU0 (t a)]
  have hta : t a ≤ l+δ := (h.mono h1).trans (hjx.trans hx.2)
  have hSb := h.high (t b) (h.mem b h3)
  rcases le_or_gt (l+g) (t b) with h7 | h7
  · nlinarith [hU1 (t b)]
  · rcases h6 with h6 | h6
    · rw [h6, h.one] at h7; linarith
    · have := hL (t b) ⟨(h.mem a (by omega)).1.trans_lt hab, h7⟩
      nlinarith [h6.2.2]

/-- The path does not turn down close to l. -/
theorem no_down_start (h : LTaut L U S ε l u m t w) (hl : S l = 0) (hw : ∀ i < m, 0 ≤ w i)
    (hL : ∀ x ∈ Ioo l (l+g), L x ≤ ε) {i : ℕ} (hi : i+1 < m) (hti : t (i+1) < l+g)
    (hd : w (i+1) < w i) (hS : S (t (i+1)) = L (t (i+1)) - ε) : False := by
  have h1 := h.lt i (by omega)
  have h2 := h.mem i (by omega)
  have h3 := h.lin_sub (i := i) (by omega) (x := t i) (y := t (i+1)) ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩
  have h4 := h.mono_path hw le_rfl h2.1 h2.2
  have h5 := hL _ ⟨h2.1.trans_lt h1, hti⟩
  nlinarith [hw (i+1) hi]

end LTaut

/-- What `calm` needs of a sample: at most one observation in [l,l+g), and in (u-g,u]. -/
structure Sparse (X : Fin n → ℝ) (l u g : ℝ) : Prop where
  within : Within X l u
  inj : Function.Injective X
  first : ∀ x ∈ Ioo l (l+g), upCdf X x ≤ 1/n
  last : ∀ x ∈ Ioo (u-g) u, 1 - 1/n ≤ loCdf X x

theorem upCdf_nonneg (X : Fin n → ℝ) (x : ℝ) : 0 ≤ upCdf X x :=
  (loCdf_nonneg X x).trans (loCdf_le_upCdf X x)

theorem loCdf_le_one (X : Fin n → ℝ) (x : ℝ) : loCdf X x ≤ 1 :=
  (loCdf_le_upCdf X x).trans (upCdf_le_one X x)

/-- **Near the ends the string is close to its end values and does not turn.** -/
theorem calm (h : IsStringOn X ε l u B v) (hlu : l < u) (hX : Sparse X l u g) (hn : 0 < n)
    (hε : 1/n ≤ ε) (hδ : 0 < δ) (hδg : δ < g) (hr : (1+ε)*δ < ε*(g-δ)) (hgu : l+g ≤ u) :
    (∀ x ∈ Icc l u, pathOn l B v x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ Icc l (l+δ), pathOn l B v x < ε) ∧
    (∀ x ∈ Icc (u-δ) u, 1-ε < pathOn l B v x) ∧
    ∀ e ∈ B, ∀ e' ∈ B, e.2 = e'.1 → e.2 ∈ Ioo (l+δ) (u-δ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  obtain ⟨m, t, hT, hB, hB'⟩ := h.taut hlu hX.within hX.inj hn hε
  set S := pathOn l B v with hSdef
  set w : ℕ → ℝ := fun i => v (t i, t (i+1)) with hw
  have hl0 : S l = 0 := pathOn_left _ _ _
  have hu1 : S u = 1 := h.last
  have hl : S l = loCdf X l := by rw [hl0, loCdf_low fun i => (hX.within i).1]
  have hu : S u = upCdf X u := by rw [hu1, upCdf_high hn fun i => (hX.within i).2]
  have hs : ∀ i < m, 0 ≤ w i := fun i hi => hT.slope_nonneg hl hu hε0.le (upCdf_mono X)
    (fun x y => upCdf_le_loCdf X) (loCdf_le_upCdf X) hi
  have hL : ∀ x ∈ Ioo l (l+g), upCdf X x ≤ ε := fun x hx => (hX.first x hx).trans hε
  have hF := hT.flip 1
  have hFl : 1 - S (- -u) = 0 := by rw [neg_neg, hu1, sub_self]
  have hFL : ∀ x ∈ Ioo (-u) (-u+g), 1 - loCdf X (-x) ≤ ε := fun x hx => by
    linarith [hX.last (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  have hFs : ∀ i < m, 0 ≤ w (m-1-i) := fun i hi => hs _ (by omega)
  have h1 : ∀ x ∈ Icc l (l+δ), S x < ε := fun x hx =>
    hT.low_start hl0 (loCdf_nonneg X) (loCdf_le_one X) hL hε0 hδ hδg hr hgu hx
  have h2 : ∀ x ∈ Icc (u-δ) u, 1-ε < S x := fun x hx => by
    have := hF.low_start (g := g) (δ := δ) (x := -x) hFl (fun x => by linarith [upCdf_le_one X (-x)])
      (fun x => by linarith [upCdf_nonneg X (-x)]) hFL hε0 hδ hδg hr (by linarith)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [neg_neg] at this
    linarith
  refine ⟨fun x hx => ⟨hl0 ▸ hT.mono_path hs le_rfl hx.1 hx.2, hu1 ▸ hT.mono_path hs hx.1 hx.2 le_rfl⟩,
    h1, h2, fun e he e' he' hee => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hB' e he
  obtain ⟨k, hk, rfl⟩ := hB' e' he'
  simp only at hee ⊢
  have hi1 : i+1 < m := (show i+1 ≤ m from hi).lt_of_ne fun h3 => by
    have := hT.lt k hk
    rw [← hee, h3, hT.one] at this
    linarith [(hT.mem (k+1) hk).2]
  have htm := hT.mem (i+1) hi
  constructor
  · by_contra! h3
    rcases hT.turn i hi1 with h4 | h4
    · linarith [h1 _ ⟨htm.1, h3⟩, h4.2, loCdf_nonneg X (t (i+1))]
    · exact hT.no_down_start hl0 hs hL hi1 (by linarith) h4.1 h4.2
  · by_contra! h3
    rcases hT.turn i hi1 with h4 | h4
    · have e1 : m - (m-1-(i+1)+1) = i+1 := by omega
      have e2 : m-1-(m-1-(i+1)+1) = i := by omega
      have e3 : m-1-(m-1-(i+1)) = i+1 := by omega
      refine hF.no_down_start (g := g) (i := m-1-(i+1)) hFl hFs hFL (by omega) ?_ ?_ ?_
      · rw [e1]; linarith
      · rw [e2, e3]; exact h4.1
      · simp only [e1, neg_neg]; linarith [h4.2]
    · linarith [h2 _ ⟨h3, htm.2⟩, h4.2, upCdf_le_one X (t (i+1))]

/-- **Moving the observations near the ends does not change the string.** -/
theorem IsStringOn.move (h : IsStringOn X ε l u B v) (hlu : l < u) (hX : Sparse X l u g)
    (hY : Sparse Y l u g) (hn : 0 < n) (hε : 1/n ≤ ε) (hδ : 0 < δ) (hδg : δ < g)
    (hr : (1+ε)*δ < ε*(g-δ)) (hgu : l+g ≤ u)
    (h1 : ∀ x ∈ Ioo (l+δ) (u-δ), upCdf X x = upCdf Y x ∧ loCdf X x = loCdf Y x) :
    IsStringOn Y ε l u B v := by
  obtain ⟨c1, c2, c3, c4⟩ := calm h hlu hX hn hε hδ hδg hr hgu
  refine ⟨h.part, h.last, fun x hx => ?_, fun x hx => ?_, fun e he e' he' hee => ?_⟩
  · have hx' := c1 x (Ioo_subset_Icc_self hx)
    rcases le_or_gt x (l+δ) with h2 | h2
    · linarith [hY.first x ⟨hx.1, by linarith⟩, hx'.1]
    rcases le_or_gt (u-δ) x with h3 | h3
    · linarith [c3 x ⟨h3, hx.2.le⟩, upCdf_le_one Y x]
    · rw [← (h1 x ⟨h2, h3⟩).1]; exact h.low x hx
  · have hx' := c1 x (Ioo_subset_Icc_self hx)
    rcases le_or_gt x (l+δ) with h2 | h2
    · linarith [c2 x ⟨hx.1.le, h2⟩, loCdf_nonneg Y x]
    rcases le_or_gt (u-δ) x with h3 | h3
    · linarith [hY.last x ⟨by linarith, hx.2⟩, hx'.2]
    · rw [← (h1 x ⟨h2, h3⟩).2]; exact h.high x hx
  · obtain ⟨h2, h3⟩ := h1 _ (c4 e he e' he' hee)
    rw [← h2, ← h3]; exact h.turn e he e' he' hee

end OracleCount.StringLine

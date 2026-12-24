module

public import TautString.Tube
public import TautString.Majorant

/-! # The string near a point where F is concave: one sample

Section 5 of the note, steps 1 to 4, for a fixed sample. F is strictly concave near x (`Bend`), the
errors of L and U are small at every scale (`Quiet`). Then the piece of the string at x is short, its
ends are lower vertices, and no upper vertex is near x. So near x the string is concave and touches
L - ε at the ends of its piece: this is `Above` (`above_of_quiet`). -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {m i j k : ℕ} {ε h δ κ x y z c : ℝ} {L U S F : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {t w : ℕ → ℝ}

/-- (z-y) times the height of F over its chord on [y, z] at the point c. -/
def curv (F : ℝ → ℝ) (y c z : ℝ) : ℝ := (z-y) * F c - (z-c) * F y - (c-y) * F z

/-- F is concave within 3δ of x, and strictly for triples that are not far from x. This is (4). -/
structure Bend (F : ℝ → ℝ) (x δ κ : ℝ) : Prop where
  nonneg : ∀ y c z, x - 3*δ ≤ y → y < c → c < z → z ≤ x + 3*δ → 0 ≤ curv F y c z
  strict : ∀ y c z, x - 3*δ ≤ y → y < c → c < z → z ≤ x + 3*δ → |c-x| ≤ max (c-y) (z-c) →
    κ * ((c-y) * (z-c) * (z-y)) ≤ curv F y c z

/-- E bounds the errors of L and U as estimates of the increments of F. -/
structure Errors (L U F : ℝ → ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  symm : ∀ y z, E y z = E z y
  le : ∀ z, U z ≤ L z
  LL : ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, |(L z - F z) - (L y - F y)| ≤ E y z
  UU : ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, |(U z - F z) - (U y - F y)| ≤ E y z
  LU : ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, |(L z - F z) - (U y - F y)| ≤ E y z

theorem Errors.neg (H : Errors L U F E) :
    Errors (fun z => -U z) (fun z => -L z) (fun z => -F z) E where
  symm := H.symm
  le z := neg_le_neg (H.le z)
  LL y hy z hz := by rw [abs_sub_comm]; convert H.UU y hy z hz using 2; ring
  UU y hy z hz := by rw [abs_sub_comm]; convert H.LL y hy z hz using 2; ring
  LU y hy z hz := by rw [H.symm]; convert H.LU z hz y hy using 2; ring

/-- The errors are small: at every scale β ≤ δ for the intervals of length at most β within 2β of x,
for all intervals around x of length at least h, and within 2h of x. -/
structure Quiet (E : ℝ → ℝ → ℝ) (ε x h δ κ : ℝ) : Prop where
  scale : ∀ y z β, 0 < β → β ≤ δ → y ∈ Icc (x-2*β) (x+2*β) → z ∈ Icc (x-2*β) (x+2*β) → y ≤ z →
    z - y ≤ β → E y z < (ε + κ * (z-y) * β) / 2
  far : ∀ a b y z, x - 2*δ ≤ a → b ≤ x + 2*δ → x ∈ Icc a b → h ≤ b - a → y ∈ Icc a b →
    z ∈ Icc a b → E y z < κ/4 * h * (b-a)
  mid : ∀ y ∈ Icc (x-2*h) (x+2*h), ∀ z ∈ Icc (x-2*h) (x+2*h), E y z < ε

/-- The nearest lower vertex on the left of the bin i, or 0. -/
theorem Taut.left_run (T : Taut L U S ε m t w) : ∀ i < m, ∃ l ≤ i, (∀ r, l ≤ r → r ≤ i → w r ≤ w i) ∧
    (l = 0 ∨ S (t l) = L (t l) - ε) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨0, le_rfl, fun r _ h => by rw [Nat.le_zero.1 h], .inl rfl⟩
  | succ i ih =>
    intro hi
    rcases T.turn i hi with h1 | h1
    · obtain ⟨l, hl, h2, h3⟩ := ih (by omega)
      refine ⟨l, by omega, fun r hr hr' => ?_, h3⟩
      rcases hr'.eq_or_lt with rfl | hr'
      · exact le_rfl
      · exact (h2 r hr (by omega)).trans h1.1.le
    · exact ⟨i+1, le_rfl, fun r hr hr' => by rw [le_antisymm hr' hr], .inr h1.2⟩

/-- The nearest lower vertex on the right of the bin i, or 1. -/
theorem Taut.right_run (T : Taut L U S ε m t w) : ∀ d i, i + d + 1 = m → ∃ l, i < l ∧ l ≤ m ∧
    (∀ r, i ≤ r → r < l → w i ≤ w r) ∧ (l = m ∨ S (t l) = L (t l) - ε) := by
  intro d
  induction d with
  | zero =>
    exact fun i hi => ⟨m, by omega, le_rfl, fun r h1 h2 => by rw [show r = i by omega], .inl rfl⟩
  | succ d ih =>
    intro i hi
    rcases T.turn i (by omega) with h1 | h1
    · obtain ⟨l, hl, hl', h2, h3⟩ := ih (i+1) (by omega)
      refine ⟨l, by omega, hl', fun r hr hr' => ?_, h3⟩
      rcases hr.eq_or_lt with rfl | hr
      · exact le_rfl
      · exact h1.1.le.trans (h2 r hr hr')
    · exact ⟨i+1, by omega, by omega, fun r hr hr' => by rw [show r = i by omega], .inr h1.2⟩

/-- Inequality (5): at an upper vertex c the errors to the left and to the right compensate the
curvature of F, and also ε if a neighbouring lower vertex is close. -/
theorem upper_curv (H : Errors L U F E) (hy : y ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hyc : y < c) (hcz : c < z) {e₁ e₂ : ℝ} (h1 : S y ≤ L y + e₁)
    (h2 : S z ≤ L z + e₂) (h3 : S c = U c + ε) (h4 : (z-y) * S c ≤ (z-c) * S y + (c-y) * S z) :
    curv F y c z + (z-c) * (ε - e₁) + (c-y) * (ε - e₂) ≤ (z-c) * E y c + (c-y) * E c z := by
  have a1 := (abs_le.1 (H.LU c hc y hy)).2
  have a2 := (abs_le.1 (H.LU c hc z hz)).2
  rw [H.symm] at a1
  have b1 : 0 < z - c := by linarith
  have b2 : 0 < c - y := by linarith
  have c1 := mul_le_mul_of_nonneg_left a1 b1.le
  have c2 := mul_le_mul_of_nonneg_left a2 b2.le
  have c3 := mul_le_mul_of_nonneg_left h1 b1.le
  have c4 := mul_le_mul_of_nonneg_left h2 b2.le
  rw [h3] at h4
  unfold curv
  linarith

variable (T : Taut L U S ε m t w) (H : Errors L U F E) (hB : Bend F x δ κ) (Q : Quiet E ε x h δ κ)
  (hε : 0 < ε) (hκ : 0 < κ) (hh : 0 < h) (hhδ : h ≤ δ) (hεδ : 20*ε ≤ κ*δ^2) (h0 : 0 < x - 3*δ)
  (h1 : x + 3*δ < 1)
include T H hB Q hε hκ hh hhδ hεδ h0 h1

/-- **Step 2.** No upper vertex is within h of x, and no end of the bin of x is an upper vertex. -/
theorem no_upper (hj : 0 < j) (hjm : j < m) (hw : w (j-1) < w j) (hS : S (t j) = U (t j) + ε)
    (hd : |t j - x| ≤ δ)
    (hx : |t j - x| ≤ h ∨ (t j ≤ x ∧ x ≤ t (j+1)) ∨ (t (j-1) ≤ x ∧ x ≤ t j)) : False := by
  have hδ : 0 < δ := hh.trans_le hhδ
  obtain ⟨l, hl, hlw, hls⟩ := T.left_run (j-1) (by omega)
  obtain ⟨r, hr, hrm, hrw, hrs⟩ := T.right_run (m-1-j) j (by omega)
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  set c := t j with hc
  have hlc : t l < c := T.strict (by omega) (by omega)
  have hcr : c < t r := T.strict hr hjm
  set y := max (t l) (c-δ) with hy
  set z := min (t r) (c+δ) with hz
  have hyc : y < c := max_lt hlc (by linarith)
  have hcz : c < z := lt_min hcr (by linarith)
  have hy1 : c - δ ≤ y := le_max_right _ _
  have hz1 : z ≤ c + δ := min_le_right _ _
  have y01 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have z01 : z ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have c01 : c ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hS1 : S y ≤ L y + ε := (T.high y y01).trans (by linarith [H.le y])
  have hS2 : S z ≤ L z + ε := (T.high z z01).trans (by linarith [H.le z])
  -- a neighbour closer than δ is a lower vertex
  have hL1 : c - y < δ → S y ≤ L y - ε := fun h2 => by
    have h3 : y = t l := (max_choice (t l) (c-δ)).resolve_right fun h4 => by
      rw [← hy] at h4; linarith
    rcases hls with rfl | h4
    · rw [T.zero] at h3; linarith
    · rw [h3, h4]
  have hL2 : z - c < δ → S z ≤ L z - ε := fun h2 => by
    have h3 : z = t r := (min_choice (t r) (c+δ)).resolve_right fun h4 => by
      rw [← hz] at h4; linarith
    rcases hrs with rfl | h4
    · rw [T.one] at h3; linarith
    · rw [h3, h4]
  -- convexity on [y, z]
  have hch1 : S c - S y ≤ w j * (c - y) := by
    have h2 := T.neg.chord (c := -w (j-1)) (j := l) (k := j) hjm.le
      (fun i h3 h4 => neg_le_neg (hlw i h3 (by omega))) (le_max_left _ _) hyc.le le_rfl
    nlinarith
  have hch2 : w j * (z - c) ≤ S z - S c :=
    T.chord hrm hrw le_rfl hcz.le (min_le_left _ _)
  have hα : 0 < c - y := sub_pos.2 hyc
  have hβ : 0 < z - c := sub_pos.2 hcz
  have hcv : (z-y) * S c ≤ (z-c) * S y + (c-y) * S z := by
    nlinarith [mul_le_mul_of_nonneg_left hch1 hβ.le, mul_le_mul_of_nonneg_left hch2 hα.le]
  have hα1 : c - y ≤ δ := by linarith
  have hβ1 : z - c ≤ δ := by linarith
  by_cases hA : |c-x| ≤ max (c-y) (z-c)
  · -- case A
    set μ := max (c-y) (z-c) with hμ
    have hμ1 : μ ≤ δ := max_le hα1 hβ1
    have hαμ : c - y ≤ μ := le_max_left _ _
    have hβμ : z - c ≤ μ := le_max_right _ _
    obtain ⟨g1, g2⟩ := abs_le.1 hA
    have q1 := Q.scale y c μ (hα.trans_le hαμ) hμ1 ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hyc.le hαμ
    have q2 := Q.scale c z μ (hα.trans_le hαμ) hμ1 ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hcz.le hβμ
    have k1 := hB.strict y c z (by linarith) hyc hcz (by linarith) hA
    have q3 := mul_lt_mul_of_pos_left q1 hβ
    have q4 := mul_lt_mul_of_pos_left q2 hα
    have k2 : κ*((c-y)*(z-c)*μ) ≤ κ*((c-y)*(z-c)*(z-y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (max_le (by linarith) (by linarith)) (by positivity)) hκ.le
    have hRHS : (z-c) * E y c + (c-y) * E c z <
        (z-y)*ε/2 + κ*((c-y)*(z-c)*μ) := by linarith
    have pα := mul_pos hα hε
    have pβ := mul_pos hβ hε
    rcases hα1.lt_or_eq with a1 | a1 <;> rcases hβ1.lt_or_eq with b1 | b1
    · have := upper_curv H y01 c01 z01 hyc hcz (e₁ := -ε) (e₂ := -ε) (by linarith [hL1 a1])
        (by linarith [hL2 b1]) hS hcv
      linarith
    · have := upper_curv H y01 c01 z01 hyc hcz (e₁ := -ε) (by linarith [hL1 a1]) hS2 hS hcv
      linarith [mul_lt_mul_of_pos_right (a1.trans_eq b1.symm) hε]
    · have := upper_curv H y01 c01 z01 hyc hcz (e₂ := -ε) hS1 (by linarith [hL2 b1]) hS hcv
      linarith [mul_lt_mul_of_pos_right (b1.trans_eq a1.symm) hε]
    · have := upper_curv H y01 c01 z01 hyc hcz hS1 hS2 hS hcv
      have e1 : μ = δ := by rw [hμ, a1, b1, max_self]
      have e2 : z - y = 2*δ := by linarith
      rw [e1, a1, b1, e2] at hRHS
      rw [a1, b1, e2] at k1
      rw [a1, b1, sub_self, mul_zero, add_zero, add_zero] at this
      have e3 := mul_le_mul_of_nonneg_right hεδ hδ.le
      have e4 : κ*δ^2*δ = κ*(δ*δ*δ) := by ring
      have e5 := mul_pos hε hδ
      have e6 : κ*(δ*δ*(2*δ)) = 2*(κ*(δ*δ*δ)) := by ring
      have e7 : 2*δ*ε/2 = ε*δ := by ring
      linarith
  · -- case B: c is within h of x, and its neighbours are closer
    rw [not_le, max_lt_iff] at hA
    obtain ⟨hA1, hA2⟩ := hA
    have hch : |c-x| ≤ h := by
      rcases hx with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact h2
      · exfalso
        have h4 : x ≤ z := le_min (h3.trans (T.mono (by omega))) (by linarith)
        rw [abs_of_nonpos (by linarith)] at hA2
        linarith
      · exfalso
        have h4 : y ≤ x := max_le ((T.mono (by omega)).trans h2) (by linarith)
        rw [abs_of_nonneg (by linarith)] at hA1
        linarith
    obtain ⟨g1, g2⟩ := abs_le.1 hch
    have hyI : y ∈ Icc (x-2*h) (x+2*h) := ⟨by linarith, by linarith⟩
    have hzI : z ∈ Icc (x-2*h) (x+2*h) := ⟨by linarith, by linarith⟩
    have hcI : c ∈ Icc (x-2*h) (x+2*h) := ⟨by linarith, by linarith⟩
    have := upper_curv H y01 c01 z01 hyc hcz (e₁ := -ε) (e₂ := -ε)
      (by linarith [hL1 (by linarith)]) (by linarith [hL2 (by linarith)]) hS hcv
    have k0 := hB.nonneg y c z (by linarith) hyc hcz (by linarith)
    linarith [mul_lt_mul_of_pos_left (Q.mid y hyI c hcI) hβ,
      mul_lt_mul_of_pos_left (Q.mid c hcI z hzI) hα, mul_pos hα hε, mul_pos hβ hε]

omit hε hκ in
/-- **Step 1.** S is not linear on an interval of length δ that begins or ends at x. -/
theorem no_long (hy : y = x ∧ z = x + δ ∨ y = x - δ ∧ z = x)
    (hl : S ((y+z)/2) = (S y + S z)/2) : False := by
  have hδ : 0 < δ := hh.trans_le hhδ
  have hyz : z - y = δ := by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hr : x - δ ≤ y ∧ z ≤ x + δ := by
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  set c := (y+z)/2 with hc
  have y01 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have z01 : z ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have c01 : c ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd : |c-x| ≤ max (c-y) (z-c) := by
    refine le_trans ?_ (le_max_left _ _)
    rw [abs_le]
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  have k1 := hB.strict y c z (by linarith) (by linarith) (by linarith) (by linarith) hd
  have e1 : c - y = δ/2 := by linarith
  have e2 : z - c = δ/2 := by linarith
  rw [curv, e1, e2, hyz] at k1
  have q1 := Q.scale y c (δ/2) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith) e1.le
  have q2 := Q.scale c z (δ/2) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith) e2.le
  rw [e1] at q1
  rw [e2] at q2
  have a1 := (abs_le.1 (H.LU y y01 c c01)).1
  have a2 := (abs_le.1 (H.LU z z01 c c01)).1
  rw [H.symm] at a2
  have b1 := T.low c c01
  have b2 := T.high y y01
  have b3 := T.high z z01
  have k2 : κ*δ^2/2 ≤ 2*F c - F y - F z := by
    refine le_of_mul_le_mul_left ?_ (half_pos hδ)
    linarith
  linarith

/-- **Steps 1 to 4.** Near x the string is concave and lies above L - ε, and it touches L - ε at the
ends of its piece around x. -/
theorem above_of_quiet (hi : i < m) (hx : x ∈ Ioo (t i) (t (i+1))) : Above L ε x h (w i) S := by
  have hδ : 0 < δ := hh.trans_le hhδ
  have hlin {a b : ℝ} (ha : a ∈ Icc (t i) (t (i+1))) (hb : b ∈ Icc (t i) (t (i+1))) :
      S ((a+b)/2) = (S a + S b)/2 := by
    rw [T.lin i hi a ha, T.lin i hi b hb, T.lin i hi ((a+b)/2)
      ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩]; ring
  have hxI : x ∈ Icc (t i) (t (i+1)) := ⟨hx.1.le, hx.2.le⟩
  -- step 1: the piece is short
  have hb1 : t (i+1) < x + δ := by
    by_contra! h2
    exact no_long T H hB Q hh hhδ hεδ h0 h1 (.inl ⟨rfl, rfl⟩)
      (hlin hxI ⟨by linarith [hx.1], h2⟩)
  have ha1 : x - δ < t i := by
    by_contra! h2
    exact no_long T H hB Q hh hhδ hεδ h0 h1 (.inr ⟨rfl, rfl⟩)
      (hlin ⟨h2, by linarith [hx.2]⟩ hxI)
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h2
    · rw [T.zero] at ha1; linarith
    · exact h2
  have him : i + 1 < m := by
    rcases (show i + 1 ≤ m from hi).eq_or_lt with h2 | h2
    · rw [h2, T.one] at hb1; linarith
    · exact h2
  -- step 2: both ends are lower vertices
  have hSa : S (t i) = L (t i) - ε := by
    have h2 := T.turn (i-1) (by omega)
    rw [Nat.sub_add_cancel hi0] at h2
    rcases h2 with h2 | h2
    · exact (no_upper T H hB Q hε hκ hh hhδ hεδ h0 h1 hi0 hi h2.1 h2.2
        (abs_le.2 ⟨by linarith, by linarith [hx.1]⟩) (.inr (.inl hxI))).elim
    · exact h2.2
  have hSb : S (t (i+1)) = L (t (i+1)) - ε := by
    rcases T.turn i him with h2 | h2
    · exact (no_upper T H hB Q hε hκ hh hhδ hεδ h0 h1 (Nat.succ_pos i) him h2.1 h2.2
        (abs_le.2 ⟨by linarith [hx.2], by linarith⟩) (.inr (.inr hxI))).elim
    · exact h2.2
  -- step 3: the piece is shorter than h
  have hlen : t (i+1) - t i < h := by
    by_contra! h2
    set a := t i
    set b := t (i+1)
    set c := (a+b)/2 with hc
    have hab : a < b := hx.1.trans hx.2
    have a01 : a ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have b01 : b ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have c01 : c ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hcI : c ∈ Icc a b := ⟨by linarith, by linarith⟩
    have k1 := hB.strict a c b (by linarith) (by linarith) (by linarith) (by linarith)
      (le_trans (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩) (le_max_left (c-a) (b-c)))
    have e1 : c - a = (b-a)/2 := by linarith
    have e2 : b - c = (b-a)/2 := by linarith
    rw [curv, e1, e2] at k1
    have q1 := Q.far a b a c (by linarith) (by linarith) hxI h2 ⟨le_rfl, hab.le⟩ hcI
    have q2 := Q.far a b b c (by linarith) (by linarith) hxI h2 ⟨hab.le, le_rfl⟩ hcI
    have a1 := (abs_le.1 (H.LL a a01 c c01)).1
    have a2 := (abs_le.1 (H.LL b b01 c c01)).1
    have b1 := T.low c c01
    have b2 : S c = (S a + S b)/2 := hlin ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
    have hab' : 0 < b - a := sub_pos.2 hab
    have k2 : κ*(b-a)^2/2 ≤ 2*F c - F a - F b := by
      refine le_of_mul_le_mul_left ?_ (half_pos hab')
      linarith
    have k3 : κ*(h*(b-a)) ≤ κ*(b-a)^2 := by
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      rw [pow_two]; exact mul_le_mul_of_nonneg_right h2 hab'.le
    linarith
  -- step 4: the slopes decrease within h of x
  have hdec (r : ℕ) (hr : 0 < r) (hrm : r < m) (hd : |t r - x| ≤ h) : w r ≤ w (r-1) := by
    have h2 := T.turn (r-1) (by omega)
    rw [Nat.sub_add_cancel hr] at h2
    rcases h2 with h2 | h2
    · exact (no_upper T H hB Q hε hκ hh hhδ hεδ h0 h1 hr hrm h2.1 h2.2 (hd.trans hhδ)
        (.inl hd)).elim
    · exact h2.1.le
  have hV {s : ℝ} (hs : s ∈ Icc (x-h) (x+h)) : s ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨concaveOn_of_slope_anti_adjacent (convex_Icc _ _) fun {y c z} hy hz hyc hcz => ?_,
    fun s hs => T.low s (hV hs), t i, ⟨by linarith [hx.2], hx.1⟩, t (i+1),
    ⟨hx.2, by linarith [hx.1]⟩, fun s hs => ?_, hSa, hSb⟩
  · have hc : c ∈ Icc (x-h) (x+h) := ⟨hy.1.trans hyc.le, hcz.le.trans hz.2⟩
    obtain ⟨k, hk, hck⟩ := T.exists_bin (hV hc)
    obtain ⟨k₁, hk₁, hyk⟩ := T.exists_bin (hV hy)
    obtain ⟨k₂, hk₂, hzk⟩ := T.exists_bin (hV hz)
    have l1 (d : ℕ) : k₁ + d ≤ k → w k ≤ w (k-d) := by
      induction d with
      | zero => exact fun _ => le_rfl
      | succ d ih =>
        intro hd
        refine (ih (by omega)).trans (hdec (k-d) (by omega) (by omega) (abs_le.2 ⟨?_, ?_⟩))
        · linarith [hy.1, hyk.2, T.mono (show k₁+1 ≤ k-d by omega)]
        · linarith [hc.2, hck.1, T.mono (show k-d ≤ k by omega)]
    have l2 (d : ℕ) : k + d ≤ k₂ → w (k+d) ≤ w k := by
      induction d with
      | zero => exact fun _ => le_rfl
      | succ d ih =>
        intro hd
        refine (hdec (k+(d+1)) (by omega) (by omega) (abs_le.2 ⟨?_, ?_⟩)).trans (ih (by omega))
        · linarith [hc.1, hck.2, T.mono (show k+1 ≤ k+(d+1) by omega)]
        · linarith [hz.2, hzk.1, T.mono (show k+(d+1) ≤ k₂ by omega)]
    have m1 : w k * (c-y) ≤ S c - S y := T.chord (j := k₁) (k := k+1) hk (fun r hr hr' => by
      have := l1 (k-r) (by omega)
      rwa [show k-(k-r) = r by omega] at this) hyk.1 hyc.le hck.2
    have m2 := T.neg.chord (c := -w k) (j := k) (k := k₂+1) hk₂ (fun r hr hr' => by
      have := l2 (r-k) (by omega)
      rw [show k+(r-k) = r by omega] at this
      exact neg_le_neg this) hck.1 hcz.le hzk.2
    have m2' : S z - S c ≤ w k * (z-c) := by linarith
    exact ((div_le_iff₀ (sub_pos.2 hcz)).2 m2').trans ((le_div_iff₀ (sub_pos.2 hyc)).2 m1)
  · linarith [T.lin_sub hi hxI hs]

end OracleCount.TautString

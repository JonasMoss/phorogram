module

public import RegularSecond.LineGap.CondBound
public import RegularSecond.LineGap.Rates2

/-! # Near ties among the grids with about m₀ bins per unit length -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f g' : ℝ → ℝ} {n : ℕ} {j : ℤ} {m F Ff θ₀ c C κ Cc cc : ℝ} {D : Set (ℝ × ℝ)}

/-- The constant that sets the size of the cells of the coarse mesh. -/
def cellB (c C : ℝ) : ℝ := 16 + 256 * C / min 1 c

/-- The number of coarse cells near a mesh point is bounded. -/
theorem cells_le {B ε L : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε1 : ε ≤ 4) (hL0 : 0 ≤ L)
    (hL : L ≤ B / ε + 1) : (⌈3 * (2 * (ε / 4) * L + 1) ^ 2⌉₊ : ℝ) ≤ 3 * (B / 2 + 3) ^ 2 + 1 := by
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  have h1 : ε * L ≤ B + ε := by
    calc _ ≤ ε * (B / ε + 1) := by gcongr
      _ = _ := by field_simp
  have h2 : 2 * (ε / 4) * L + 1 ≤ B / 2 + 3 := by linarith
  have h3 : (2 * (ε / 4) * L + 1) ^ 2 ≤ (B / 2 + 3) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  linarith

/-- The width of the ties in units of the standard deviation. -/
theorem width_le {p N n θ₀ m l η e : ℝ} (hp : 0 < p) (hN : n * p / 2 ≤ N) (hn : 0 < n)
    (hθ₀ : 0 < θ₀) (hm : 0 < m) (hl : 0 < l) (hη : 0 < η) (he : e = 24 * θ₀ * η / p) :
    η * (√m / (n * √l)) + 2 * (η * (√m / (n * √l))) ≤ N * √m / (θ₀ * n ^ 2) * (e / √(12 * l)) := by
  have hsm : 0 < √m := by positivity
  have hsl : 0 < √l := by positivity
  have h1 : √(12 * l) ≤ 4 * √l := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt hl.le]; linarith
  have h2 : p * √m / (2 * θ₀ * n) ≤ N * √m / (θ₀ * n ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = (n * p / 2) * (2 * θ₀ * n * √m) := by ring
      _ ≤ N * (2 * θ₀ * n * √m) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by ring
  have he0 : 0 < e := by rw [he]; positivity
  calc _ = p * √m / (2 * θ₀ * n) * (e / (4 * √l)) := by rw [he]; field_simp; norm_num
    _ ≤ p * √m / (2 * θ₀ * n) * (e / √(12 * l)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

theorem exp_small {Cc cc x : ℝ} (hCc : 0 ≤ Cc) (hcc : 0 < cc) (hx : 0 < x) :
    Cc * exp (-cc * (x / 8)) ≤ 8 * Cc / cc / x := by
  have h1 : exp (-cc * (x / 8)) ≤ 1 / (cc * (x / 8)) := by
    rw [neg_mul, exp_neg, ← one_div]
    gcongr
    linarith [add_one_le_exp (cc * (x / 8))]
  calc _ ≤ Cc * (1 / (cc * (x / 8))) := by gcongr
    _ = _ := by field_simp

/-- The bad observations outside. -/
theorem bad_outside {X x : ℝ} (hf : WeakDensity f) (hFf : ∀ x, f x ≤ Ff) (hFf0 : 0 < Ff)
    (hp : 0 < pj f j) (hbig : Big X x n (log n) m) (X13 : 32 * Ff * (4 * Ff + 2) ≤ X)
    (X14 : 2 / pj f j ≤ X) (X3 : 32 ≤ X) :
    sampleLaw f n ({Z | ¬ EndsGood f j (2 / m) (x ^ 35) Z} ∪ {Z | x ^ 51 ≤ |excess f j Z|}) ≤
      ENNReal.ofReal (2 / x) := by
  have hx := hbig.x0
  have hm := hbig.m0
  obtain ⟨e1, et, e2⟩ := hbig.ends hFf0 (Nat.le_ceil _ : 4 * Ff * x ^ 32 ≤ ⌈4 * Ff * x ^ 32⌉₊)
    (Nat.ceil_lt_add_one (by positivity)).le X13 X3 rfl
  refine (measure_union_le _ _).trans ((add_le_add (ends_likely hf hFf hFf0 j (by positivity)
    (by positivity) (Nat.ceil_pos.2 (by positivity)) e1 (by positivity) et)
      (excess_likely hf j (by positivity))).trans ?_)
  have h3 : n / (x ^ 51) ^ 2 ≤ 1 / x :=
    (hbig.inside hp X14 (N := n * pj f j) (by rw [sub_self, abs_zero]; positivity)).2
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((add_le_add e2 h3).trans (le_of_eq (by ring)))

/-- One sample size, with separate growth conditions for the two shrinking parameters. -/
theorem near_tie_at (hf : WeakDensity f) (hFf : ∀ x, f x ≤ Ff) (hFf0 : 0 < Ff) (hp : 0 < pj f j)
    (hg : UnitH1 (bar f j (pj f j)) g') (hF : ∀ x, bar f j (pj f j) x ≤ F) (hF0 : 0 < F)
    (hK : CoupleFacts (bar f j (pj f j)) Cc cc) (hCc : 0 ≤ Cc) (hcc : 0 < cc)
    (hV : VarFacts (bar f j (pj f j)) j θ₀ c C κ m) (hθ₀ : 0 < θ₀) (hC : 0 < C) (hc : 0 < c)
    (hκ : κ ≤ 1 / 2) (hκ0 : 0 < κ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 4) {w X x : ℝ}
    (hw : w = 2 * (|(j:ℝ)| + 2) + 2) (hX : ∀ y ∈ ({6, 4 / κ, 32, 2 * F, 20,
      16 * Cc, 4 * F * w * (w + 2), 2 * F * (w + 2), w + 2, 24 * (2 * w + 1),
      32 * Ff * (4 * Ff + 2), 2 / pj f j} : Set ℝ), y ≤ X)
    (X4 : cellB c C / ε + 1 ≤ x ^ 16)
    (X9 : (44 + 14 * w) * √(log n) ≤ η * x ^ 13)
    (X15 : 16 * C / (min 1 c * (ε / 4) / 2) ≤ x ^ 16)
    (X16 : 4800 * C / (min 1 c * (ε / 4) / 2) * log n ≤ x ^ 16)
    (hbig : Big X x n (log n) m) (hDc : D.Countable)
    (hD : ∀ P ∈ D, |P.1 - m| ≤ κ * m / 2 ∧ P.2 ∈ Ico (0:ℝ) 1) :
    sampleLaw f n (TieP f n D (η * (√m / (n * √(log n)))) ε) ≤
      ENNReal.ofReal ((11 + 8 * Cc / cc) / x + (3 * (cellB c C / 2 + 3) ^ 2 + 1) *
        (8 * exp 8 / (min 1 c * (ε / 4) / 2) * (24 * θ₀ * η / pj f j))) := by
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] at hX
  obtain ⟨X1, X2, X3, X5, X6, X7, X8, X10, X11, X12, X13, X14⟩ := hX
  have hx := hbig.x0
  have hx1 := hbig.x1
  have hn0 := hbig.n0
  have hn : 0 < n := by exact_mod_cast hn0
  have hm := hbig.m0
  have hXx := hbig.large
  have hXm : X ≤ m := hXx.trans hbig.m1
  have hl0 := hbig.l0
  have hmin : 0 < min 1 c := by positivity
  set p := pj f j with hpd
  set l := log (n:ℝ) with hl
  set B := cellB c C with hB
  have hB0 : 0 < B := by rw [hB, cellB]; positivity
  set cs := min 1 c * (ε / 4) / 2 with hcs
  have hcs0 : 0 < cs := by positivity
  set L := ⌈B / ε⌉₊ with hLd
  have hL1 : B / ε ≤ L := Nat.le_ceil _
  have hL2 : (L:ℝ) ≤ B / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL0 : 0 < L := Nat.ceil_pos.2 (by positivity)
  have hL0' : (0:ℝ) < L := by exact_mod_cast hL0
  set R := n ^ 5 with hRd
  have hR : (R:ℝ) = (n:ℝ) ^ 5 := by rw [hRd]; push_cast; rfl
  have hRx : (R:ℝ) = x ^ 500 := by rw [hR, hbig.pow]; ring
  have hR0 : (0:ℝ) < R := by rw [hRx]; positivity
  set U := ⌈2 * m * R⌉₊ with hUd
  have hU1 : 2 * m * R ≤ U := Nat.le_ceil _
  have hU2 : (U:ℝ) ≤ 2 * m * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set W := ⌈2 * m * (|(j:ℝ)| + 2) + 1⌉₊ with hWd
  have hW1 : 2 * m * (|(j:ℝ)| + 2) + 1 ≤ W := Nat.le_ceil _
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hW2 : (W:ℝ) ≤ w * m := by
    have h1 : (W:ℝ) ≤ 2 * m * (|(j:ℝ)| + 2) + 1 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : w * m = 2 * m * (|(j:ℝ)| + 2) + 2 * m := by rw [hw]; ring
    linarith
  have hW0 : (0:ℝ) ≤ W := Nat.cast_nonneg _
  have hU0 : (0:ℝ) ≤ U := Nat.cast_nonneg _
  obtain ⟨f1, f2, f3⟩ := hbig.fine hF0.le hw0 hW2 hR X10 X11
  obtain ⟨g1, g2, g3, g4⟩ := hbig.mesh hl hw0 hW0 hW2 hR hU0 hU2 (by linarith) X12
  set θ := η * (√m / (n * √l)) with hθ
  set e := 24 * θ₀ * η / p with he
  have he0 : 0 < e := by positivity
  let Bad : Set (Fin n → ℝ) := {Z | ¬ EndsGood f j (2 / m) (x ^ 35) Z} ∪
    {Z | x ^ 51 ≤ |excess f j Z|}
  have hp2 : 0 < p / 2 := by positivity
  have hBad : sampleLaw f n Bad ≤ ENNReal.ofReal (2 / x) :=
    bad_outside hf hFf hFf0 hp hbig X13 X14 X3
  have hsq : x ^ 16 ≤ √m := hbig.sqrt_m.1
  have hsm : 0 < √m := by positivity
  have hsl : 0 < √l := by positivity
  have hprob : IsProbabilityMeasure (law1 (bar f j p)) := hg.isProbability
  have hTm : MeasurableSet (TieP f n D θ ε) := measurableSet_tieP hf hDc (fun P hP => by
    have := (abs_le.1 (hD P hP).1).1
    nlinarith) n θ ε
  have hcond : ∀ Z ∉ Bad, sampleLaw (bar f j p) n {Y | resample j Z Y ∈ TieP f n D θ ε} ≤
      ENNReal.ofReal ((9 + 8 * Cc / cc) / x + (3 * (B / 2 + 3) ^ 2 + 1) *
        (8 * exp 8 / cs * e)) := by
    intro Z hZ
    simp only [Bad, mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hZ
    obtain ⟨z1, z2⟩ := hZ
    have hN := (hbig.inside hp X14 z2.le).1
    have hNn : (num j Z : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hN0 : (0:ℝ) < num j Z := lt_of_lt_of_le (by positivity) hN
    obtain ⟨l1, l2⟩ := hbig.lam hF0.le hN0.le hNn X6 X5
    rw [fill_law hprob Z hTm]
    refine (cond_bound (L := L) (R := R) (U := U) (W := W) (cs := cs) (N₀ := (n:ℝ) ^ 12) (e := e)
      (u := x ^ 35) (x₀ := x / 8) (s := 20 * l) (Λ := x ^ 35) (Λ' := x ^ 19) (δ := x) (ξ := θ)
      hf hn hp hg hF hF0 hK hV hθ₀ hC hc hκ ?_ (by linarith) hL0 ?_ ?_ hU1 hW1 f1 hDc hD hε hε1
      ?_ hcs ?_ ?_ ?_ ?_ ?_ he0 (by exact_mod_cast hN0) z1 (by positivity) (by positivity) l1 l2 ?_
      (hbig.error hη hw0 hF0.le hW0 hW2 hR z2.le X8 X9) ?_).trans ?_
    · have := X2.trans hXm
      rwa [div_le_iff₀ hκ0, mul_comm] at this
    · have : (L:ℝ) ≤ R := by
        rw [hRx]
        exact (hL2.trans X4).trans (pow_le_pow_right₀ hx1 (by norm_num))
      exact_mod_cast this
    · rw [hRx]; exact hbig.high.trans (pow_le_pow_right₀ hx1 (by norm_num))
    · refine le_trans ?_ hL1
      gcongr; rw [hB, cellB]; exact le_add_of_nonneg_right (by positivity)
    · have h1 : 256 * C / min 1 c / ε ≤ L := by
        refine le_trans ?_ hL1
        gcongr; rw [hB, cellB]; exact le_add_of_nonneg_left (by norm_num)
      have h2 : C * (2 / L) = 2 * C / L := by ring
      rw [h2, div_le_iff₀ hL0']
      calc 2 * C = cs / 16 * (256 * C / min 1 c / ε) := by rw [hcs]; field_simp; norm_num
        _ ≤ _ := by gcongr
    · have := X15.trans ((pow_le_pow_right₀ hx1 (by norm_num : 16 ≤ 33)).trans hbig.low)
      rw [div_le_iff₀ hcs0] at this
      rw [div_le_iff₀ hm]; linarith
    · rw [g2]; linarith [hbig.log1]
    · push_cast; exact_mod_cast g1
    · rw [g2]
      have h1 : 4800 * C / cs * l ≤ x ^ 16 := X16
      have h3 : 4800 * C * l ≤ cs * √m := by
        calc _ = cs * (4800 * C / cs * l) := by field_simp
          _ ≤ _ := by gcongr; exact h1.trans hsq
      calc 400 * (C / √m * (12 * l)) = 4800 * C * l / √m := by ring
        _ ≤ cs := by rw [div_le_iff₀ hsm]; exact h3
    · have h1 : Cc * log (num j Z) ≤ Cc * l :=
        mul_le_mul_of_nonneg_left (by rw [hl]; exact log_le_log hN0 hNn) hCc
      have h2 : 16 * Cc * l ≤ x := hbig.Kl X7
      have h3 : (num j Z : ℝ) * (F * ((W + 2) / R)) ≤ n * (F * ((W + 2) / R)) :=
        mul_le_mul_of_nonneg_right hNn (by positivity)
      have h4 := X3.trans hXx
      linarith
    · rw [g2]
      exact width_le hp hN hn0 hθ₀ hm hl0 hη he
    · have hK1 := cells_le hB0 hε hε1 hL0'.le hL2
      have hexp := exp_small hCc hcc hx
      have hNsq : (num j Z : ℝ) ^ 2 * (2 * F * ((W + 2) / R)) ≤ 1 / x :=
        le_trans (by gcongr) f2
      have hmain : (⌈3 * (2 * (ε / 4) * L + 1) ^ 2⌉₊ : ℝ) * (8 * exp 8 / cs * e) ≤
          (3 * (B / 2 + 3) ^ 2 + 1) * (8 * exp 8 / cs * e) := by gcongr
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have g3' : (((U + 1) * R : ℕ) : ℝ) * ((2 * W + 1) * (2 * exp (1 - 20 * l))) ≤ 1 / x := by
        push_cast; exact_mod_cast g3
      have e9 : (9 + 8 * Cc / cc) / x = 1 / x + (8 * Cc / cc / x + (1 / x + 7 / x)) := by ring
      rw [e9]; linarith
  refine (resample_bound hf hp hprob hTm hcond).trans ((add_le_add hBad le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- One sample size. -/
theorem near_tie_one (hf : WeakDensity f) (hFf : ∀ x, f x ≤ Ff) (hFf0 : 0 < Ff) (hp : 0 < pj f j)
    (hg : UnitH1 (bar f j (pj f j)) g') (hF : ∀ x, bar f j (pj f j) x ≤ F) (hF0 : 0 < F)
    (hK : CoupleFacts (bar f j (pj f j)) Cc cc) (hCc : 0 ≤ Cc) (hcc : 0 < cc)
    (hV : VarFacts (bar f j (pj f j)) j θ₀ c C κ m) (hθ₀ : 0 < θ₀) (hC : 0 < C) (hc : 0 < c)
    (hκ : κ ≤ 1 / 2) (hκ0 : 0 < κ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 4) {w X x : ℝ}
    (hw : w = 2 * (|(j:ℝ)| + 2) + 2) (hX : ∀ y ∈ ({6, 4 / κ, 32, cellB c C / ε + 1, 2 * F, 20,
      16 * Cc, 4 * F * w * (w + 2), (44 + 14 * w) / η, 2 * F * (w + 2), w + 2, 24 * (2 * w + 1),
      32 * Ff * (4 * Ff + 2), 2 / pj f j, 16 * C / (min 1 c * (ε / 4) / 2),
      4800 * C / (min 1 c * (ε / 4) / 2)} : Set ℝ), y ≤ X)
    (hbig : Big X x n (log n) m) (hDc : D.Countable)
    (hD : ∀ P ∈ D, |P.1 - m| ≤ κ * m / 2 ∧ P.2 ∈ Ico (0:ℝ) 1) :
    sampleLaw f n (TieP f n D (η * (√m / (n * √(log n)))) ε) ≤
      ENNReal.ofReal ((11 + 8 * Cc / cc) / x + (3 * (cellB c C / 2 + 3) ^ 2 + 1) *
        (8 * exp 8 / (min 1 c * (ε / 4) / 2) * (24 * θ₀ * η / pj f j))) := by
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] at hX
  obtain ⟨X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15, X16⟩ := hX
  have h16 : x ≤ x ^ 16 := le_self_pow₀ hbig.x1 (by norm_num)
  have h16' := hbig.large.trans h16
  refine near_tie_at hf hFf hFf0 hp hg hF hF0 hK hCc hcc hV hθ₀ hC hc hκ hκ0 hη hε hε1 hw ?_
    (X4.trans h16') ?_ (X15.trans h16') ((hbig.Kl X16).trans h16) hbig hDc hD
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨X1, X2, X3, X5, X6, X7, X8, X10, X11, X12, X13, X14⟩
  · have hsl : √(log n) ≤ log n := sqrt_le_iff.mpr ⟨hbig.l0.le,by nlinarith [hbig.log1]⟩
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    calc _ ≤ (44 + 14 * w) * log n := by gcongr
      _ = η * ((44 + 14 * w) / η * log n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((hbig.Kl X9).trans (le_self_pow₀ hbig.x1 (by norm_num))) hη.le

/-- **Near ties near m₀.** -/
theorem near_tie {Ω : Set ℝ} {f' : ℝ → ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') :
    ∃ K > (0:ℝ), ∃ κ > (0:ℝ), κ ≤ 1 / 2 ∧ ∀ η > (0:ℝ), ∀ ε > (0:ℝ), ε ≤ 4 → ∀ᶠ n : ℕ in atTop,
      ∀ D : Set (ℝ × ℝ), D.Countable →
      (∀ P ∈ D, |P.1 - lineCount f' n| ≤ κ * lineCount f' n ∧ P.2 ∈ Ico (0:ℝ) 1) →
      sampleLaw f n (TieP f n D (η * gapScale f' n) ε) ≤ ENNReal.ofReal (K * (η / ε)) := by
  obtain ⟨j, _, hp, hg⟩ := exists_unit hΩ hf
  obtain ⟨F, hF1, hF⟩ := hg.bounded
  obtain ⟨Cc, cc, hCc, hcc, hK⟩ := couple hg
  obtain ⟨θ₀, hθ₀, c, hc, C, hC, κ, hκ0, hκ, m₁, _, hV⟩ := var_pair hg j
  set Ff := 1 + √(∫ t, f' t ^ 2)
  set A := (3 * (cellB c C / 2 + 3) ^ 2 + 1) * (8 * exp 8 / (min 1 c / 8) * (24 * θ₀ / pj f j)) with hA
  have hmin : 0 < min 1 c := by positivity
  have hB0 : 0 < cellB c C := by unfold cellB; positivity
  have hA0 : 0 < A := by positivity
  refine ⟨A + 1, by positivity, κ / 2, by positivity, by linarith, fun η hη ε hε hε1 => ?_⟩
  set w := 2 * (|(j:ℝ)| + 2) + 2
  set T : Set ℝ := {6, 4 / κ, 32, cellB c C / ε + 1, 2 * F, 20,
      16 * Cc, 4 * F * w * (w + 2), (44 + 14 * w) / η, 2 * F * (w + 2), w + 2, 24 * (2 * w + 1),
      32 * Ff * (4 * Ff + 2), 2 / pj f j, 16 * C / (min 1 c * (ε / 4) / 2),
      4800 * C / (min 1 c * (ε / 4) / 2)} with hT
  have hTf : T.Finite := by rw [hT]; exact Set.toFinite _
  obtain ⟨X₀, hX₀⟩ := hTf.bddAbove
  filter_upwards [big_ev hΩ hf (le_max_left 1 (max X₀ ((11 + 8 * Cc / cc) * (ε / η)))),
    (LineH1.count_tendsto hΩ hf).eventually_ge_atTop m₁] with n ⟨x, hb⟩ hm₁ D hDc hD
  have hb1 := (le_max_left _ _).trans ((le_max_right _ _).trans hb.large)
  have hb2 := (le_max_right _ _).trans ((le_max_right _ _).trans hb.large)
  have hx := hb.x0
  refine (near_tie_one (line_weak hΩ hf) (LineH1.le_bound hΩ hf) (by positivity) hp hg hF
    (by linarith) hK hCc hcc (fun M h1 h2 => hV _ hm₁ M h1 h2) hθ₀ hC hc hκ hκ0 hη hε hε1 rfl
    (fun y hy => (hX₀ hy).trans ((le_max_left _ _).trans (le_max_right _ _))) hb hDc
    fun P hP => ⟨by have := (hD P hP).1; linarith, (hD P hP).2⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (11 + 8 * Cc / cc) / x ≤ η / ε := by
    rw [div_le_iff₀ hx]
    calc _ = η / ε * ((11 + 8 * Cc / cc) * (ε / η)) := by field_simp
      _ ≤ _ := by gcongr
  have h2 : (3 * (cellB c C / 2 + 3) ^ 2 + 1) * (8 * exp 8 / (min 1 c * (ε / 4) / 2) *
      (24 * θ₀ * η / pj f j)) = A * (η / ε) := by rw [hA]; field_simp; norm_num
  rw [h2, add_mul, one_mul]; linarith

end OracleCount.RegularSecond.LineGap

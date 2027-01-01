import CountCurve.EqualBins
import CountCurve.HalvesRow

/-! # The gaps settle without an unknown common term

If k w = 1 then the only histogram with k bins of width at least w has equal bins, and its gap is
known. This fixes the common term for the least widths 1/⌊1/w⌋ and 1/⌈1/w⌉. The width w lies
between them, and the least score is monotone in the least width. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {n : ℕ} {f : ℝ → ℝ} {w v τ : ℝ}

theorem even_unique {k : ℕ} {c : Fin (k+1) → ℝ} (hk : 0 < k) (hkw : k*w = 1) (hc : WideCuts w c) :
    c = evenCuts k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hw : w = 1/k := by rw [eq_div_iff hk'.ne']; linarith
  have hm : Monotone fun j : Fin (k+1) => c j - (j:ℕ)*w := Fin.monotone_iff_le_succ.mpr fun j => by
    have := hc.wide j
    simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; linarith
  funext j
  have h1 := hm (Fin.zero_le j)
  have h2 := hm (Fin.le_last j)
  simp only [hc.first, hc.last, Fin.val_zero, Fin.val_last, hkw, Nat.cast_zero, zero_mul,
    sub_self] at h1 h2
  unfold evenCuts
  rw [hw] at h1 h2
  have : (j:ℕ)*(1/(k:ℝ)) = (j:ℕ)/k := by ring
  linarith

/-- The samples on which some fit is not near D and S. -/
def pairBad (f : ℝ → ℝ) (d : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (D S : ℝ → ℝ)
    (g g' : Numbers w → ℝ) (δ ε : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ k l : Numbers w, (δ ≤ k*w ∧ δ ≤ l*w) ∧ (ε < |n*w*histLoss f X (cutBins (d k X)) - D (g k)| ∨
    ε < |n*w*histLoss f X (cutBins (d l X)) - D (g' l)| ∨
    ε < |n*w*(score X (cutBins (d k X)) - score X (cutBins (d l X))) - (S (g k) - S (g' l))|)}

theorem pairBad_meas (h : H1Density f) (hw : 0 < w)
    {d : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ} (hd : Fits w τ d) (D S : ℝ → ℝ)
    (g g' : Numbers w → ℝ) (δ ε : ℝ) : MeasurableSet (pairBad f d D S g g' δ ε) := by
  have := numbers_finite hw
  have e : pairBad f d D S g g' δ ε = ⋃ k : Numbers w, ⋃ l : Numbers w,
      {_X : Fin n → ℝ | δ ≤ k*w ∧ δ ≤ l*w} ∩
      ({X | ε < |n*w*histLoss f X (cutBins (d k X)) - D (g k)|} ∪
      ({X | ε < |n*w*histLoss f X (cutBins (d l X)) - D (g' l)|} ∪
      {X | ε < |n*w*(score X (cutBins (d k X)) - score X (cutBins (d l X))) -
        (S (g k) - S (g' l))|})) := by
    ext X; simp [pairBad]
  rw [e]
  have a1 := fun k => hd.loss_meas hw h k
  have a2 := fun k => hd.score_meas hw k
  have ab : ∀ {u : (Fin n → ℝ) → ℝ}, Measurable u → MeasurableSet {X | ε < |u X|} := fun hu =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hu)
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l => 
    (MeasurableSet.const _).inter ?_
  exact (ab (((a1 k).const_mul _).sub_const _)).union ((ab (((a1 l).const_mul _).sub_const _)).union
    (ab ((((a2 k).sub (a2 l)).const_mul _).sub_const _)))

/-- `settle_dual`, on the sample itself. -/
theorem settle_pair {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {ι : Type} [Finite ι] {w : ι → ℕ → ℝ}
    (hw : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w i n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) : ∃ (D S : ℝ → ℝ) (κ ρ : ℝ), 0 < κ ∧ 0 < ρ ∧
      (∃ B, ∀ z, |z| ≤ 2 → |S z| ≤ B) ∧ Dual (sl f c) (ext f) D S 1 p₀ (ε/2) ∧ ∀ i, ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w i n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w i n) τ d → 0 ≤ τ →
      n*w i n*τ ≤ κ → ∀ g g' : Numbers (w i n) → ℝ, (∀ k, |g k - k*w i n| ≤ ρ) →
        (∀ k, |g' k - k*w i n| ≤ ρ) → (sampleLaw f n).real (pairBad f d D S g g' δ ε) ≤ ε := by
  obtain ⟨D, S, κ, ρ, hκ, hρ, hB, hdual, H⟩ := settle_dual h hne hc hw hδ (half_pos hε) one_pos hp₀
  refine ⟨D, S, κ, ρ, hκ, hρ, hB, hdual, fun i => ?_⟩
  filter_upwards [H i, width_window hc one_pos (hw i)] with n hn hn' τ d hd hτ0 hτ g g' hg hg'
  obtain ⟨Ω, mΩ, μ, hμ, X, r, hX, hbad⟩ := hn τ d hd hτ0 hτ
  have hpre : (sampleLaw f n).real (pairBad f d D S g g' δ ε) =
      μ.real (X ⁻¹' pairBad f d D S g g' δ ε) := by
    change (iidLaw (densLaw f) n).real _ = _
    unfold Measure.real
    rw [hX.measure_preimage (pairBad_meas h.h1 hn'.2.1 hd D S g g' δ ε).nullMeasurableSet]
  rw [hpre]
  refine (measureReal_mono ?_).trans (hbad.trans (by linarith))
  rintro ω ⟨k, l, ⟨hk, hl⟩, hω⟩ hN
  obtain ⟨a1, a2⟩ := hN k hk _ (hg k)
  obtain ⟨b1, b2⟩ := hN l hl _ (hg' l)
  rcases hω with h1 | h1 | h1
  · linarith
  · linarith
  · refine absurd h1 (not_lt.mpr ?_)
    rw [abs_le] at a2 b2 ⊢
    constructor <;> linarith [a2.1, a2.2, b2.1, b2.2]

/-- The samples on which the gap of some equal bins is off. -/
def evenBad (f : ℝ → ℝ) (n : ℕ) (w δ t : ℝ) : Set (Fin n → ℝ) := {X | ∃ k : Numbers w, δ ≤ k*w ∧
  t ≤ n*w*|gapOf f X (cutBins (evenCuts k)) - 2*center f X - 2*k/n|}

/-- The score with its common term, for a least width of the form 1/T. -/
theorem unit_value (hn : 0 < n) (hv : 0 < v) {T : ℕ} (hT : T*v = 1)
    {d : ∀ k : Numbers v, (Fin n → ℝ) → Fin (k + 1) → ℝ} (hd : Fits v τ d) {D S : ℝ → ℝ}
    {g g' : Numbers v → ℝ} (hg' : ∀ k : Numbers v, (k:ℕ) = T → g' k = 1) {δ e : ℝ} (hδ : δ ≤ 1)
    {X : Fin n → ℝ} (h1 : X ∉ pairBad f d D S g g' δ e) (h2 : X ∉ evenBad f n v δ e)
    (k : Numbers v) (hk : δ ≤ k*v) :
    |n*v*(score X (cutBins (d k X)) + ((∫ x in (0:ℝ)..1, f x^2) + 2*center f X)) -
      (S (g k) - S 1 + D 1 - 2)| ≤ 3*e := by
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h] at hT; simp at hT
    · exact h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let l : Numbers v := ⟨T, hT0, hT.le⟩
  have hl : (l:ℕ)*v = 1 := hT
  have el : d l X = evenCuts T := even_unique (k := T) hT0 hT (hd.near l X).wide
  have a : ¬((e < |n*v*histLoss f X (cutBins (d k X)) - D (g k)| ∨
    e < |n*v*histLoss f X (cutBins (d l X)) - D (g' l)| ∨
    e < |n*v*(score X (cutBins (d k X)) - score X (cutBins (d l X))) - (S (g k) - S (g' l))|)) :=
    fun hno => h1 ⟨k, l, ⟨hk, by rw [hl]; exact hδ⟩, hno⟩
  push Not at a
  obtain ⟨-, a2, a3⟩ := a
  have b : n*v*|gapOf f X (cutBins (d l X)) - 2*center f X - 2*T/n| ≤ e := by
    rw [el]
    by_contra hlt
    exact h2 ⟨l, by rw [hl]; exact hδ, (not_le.mp hlt).le⟩
  rw [hg' l rfl] at a2 a3
  have b' := scaled_abs (mul_pos hn' hv) b
  have e1 : n*v*(gapOf f X (cutBins (d l X)) - 2*center f X - 2*T/n) =
      n*v*(gapOf f X (cutBins (d l X)) - 2*center f X) - 2 := by
    have : n*v*(2*T/n) = 2*(T*v) := by field_simp
    rw [mul_sub, this, hT, mul_one]
  rw [e1] at b'
  unfold gapOf at b'
  rw [abs_le] at a2 a3 ⊢
  constructor <;> linarith [a2.1, a2.2, a3.1, a3.2, b'.1, b'.2]

theorem nearBest_tol {k : ℕ} {X : Fin n → ℝ} {c : Fin (k+1) → ℝ} (h : NearBest w τ X c) : 0 ≤ τ := by
  linarith [h.best c h.wide]

/-- Widths close to w have the same limit. -/
theorem close_width {w v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, |v n - w n| ≤ 2*w n^2) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*v n) atTop (𝓝 c) := by
  have h0 := width_zero hc hw
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(v n - w n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => 2*((n:ℝ)^(1/3:ℝ)*w n)*w n) ?_ (by
      simpa using (hw.const_mul 2).mul h0)
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (n:ℝ)^(1/3:ℝ)*(2*w n^2) := by gcongr
      _ = _ := by ring
  have h2 := hw.add h1
  rw [add_zero] at h2
  exact h2.congr fun n => by ring

/-- For one sample size: w lies between v₁ and v₂, the inverses of integers. -/
theorem anchor_row (hn : 0 < n) (hw : 0 < w) {v₁ v₂ τ₁ τ₂ : ℝ} (hv₂ : 0 < v₂)
    (h1 : w ≤ v₁) (h2 : v₂ ≤ w)
    (hTT : ∀ k : ℕ, k*w ≤ 1 → k*v₁ ≤ 1) (h3 : 1 - w ≤ w/v₁) (h4 : w/v₂ ≤ 1 + w)
    {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {d₁ : ∀ k : Numbers v₁, (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {d₂ : ∀ k : Numbers v₂, (Fin n → ℝ) → Fin (k + 1) → ℝ}
    (hc : Fits w τ c) (hd₁ : Fits v₁ τ₁ d₁) (hd₂ : Fits v₂ τ₂ d₂) {D S G : ℝ → ℝ} {g e B : ℝ}
    (he : 0 < e) (hB : |S g - S 1 + D 1 - 2| ≤ B) (hwB : w*(B + 3*e) ≤ e) (hw1 : w ≤ 1)
    (hτ : n*w*τ ≤ e) (hτ₂ : n*v₂*τ₂ ≤ e)
    (hG : G g = D g - (S g - S 1 + D 1 - 2)) {X : Fin n → ℝ} {k : Numbers w}
    (r0 : |n*w*histLoss f X (cutBins (c k X)) - D g| ≤ e)
    (r1 : ∀ l : Numbers v₁, (l:ℕ) = k →
      |n*v₁*(score X (cutBins (d₁ l X)) + ((∫ x in (0:ℝ)..1, f x^2) + 2*center f X)) -
        (S g - S 1 + D 1 - 2)| ≤ 3*e)
    (r2 : ∀ l : Numbers v₂, (l:ℕ) = k →
      |n*v₂*(score X (cutBins (d₂ l X)) + ((∫ x in (0:ℝ)..1, f x^2) + 2*center f X)) -
        (S g - S 1 + D 1 - 2)| ≤ 3*e) :
    |n*w*(gapOf f X (cutBins (c k X)) - 2*center f X) - G g| ≤ 8*e := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv₁ : 0 < v₁ := hw.trans_le h1
  obtain ⟨k, hk⟩ := k
  have hk2 : (k:ℝ)*v₂ ≤ 1 := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)).trans hk.2
  let l₁ : Numbers v₁ := ⟨k, hk.1, hTT k hk.2⟩
  let l₂ : Numbers v₂ := ⟨k, hk.1, hk2⟩
  have q1 := r1 l₁ rfl
  have q2 := r2 l₂ rfl
  have wide : WideCuts w (d₁ l₁ X) := ⟨(hd₁.near l₁ X).wide.first, (hd₁.near l₁ X).wide.last,
    fun j => h1.trans ((hd₁.near l₁ X).wide.wide j)⟩
  have wide' : WideCuts v₂ (c ⟨k, hk⟩ X) := ⟨(hc.near _ X).wide.first, (hc.near _ X).wide.last,
    fun j => h2.trans ((hc.near _ X).wide.wide j)⟩
  have s1 : score X (cutBins (c ⟨k, hk⟩ X)) ≤ score X (cutBins (d₁ l₁ X)) + τ :=
    (hc.near ⟨k, hk⟩ X).best (d₁ l₁ X) wide
  have s2 : score X (cutBins (d₂ l₂ X)) ≤ score X (cutBins (c ⟨k, hk⟩ X)) + τ₂ :=
    (hd₂.near l₂ X).best (c ⟨k, hk⟩ X) wide'
  set V := S g - S 1 + D 1 - 2
  unfold gapOf
  set A := (∫ x in (0:ℝ)..1, f x^2) + 2*center f X with hA
  set x := score X (cutBins (c ⟨k, hk⟩ X))
  set x₁ := score X (cutBins (d₁ l₁ X))
  set x₂ := score X (cutBins (d₂ l₂ X))
  have t₂ : 0 ≤ τ₂ := nearBest_tol (hd₂.near l₂ X)
  -- a change of the factor costs little
  have fac : ∀ (r y : ℝ), |r - 1| ≤ w → |y - V| ≤ 3*e → |r*y - V| ≤ 4*e := fun r y hr hy => by
    have e1 : r*y - V = (r-1)*y + (y - V) := by ring
    have e2 : |y| ≤ B + 3*e := by
      calc |y| = |V + (y - V)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hB hy)
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hr e2 (abs_nonneg _) hw.le
    linarith
  have hr1 : w/v₁ ≤ 1 := (div_le_one hv₁).mpr h1
  have hr2 : 1 ≤ w/v₂ := (one_le_div hv₂).mpr h2
  have f1 := abs_le.mp (fac (w/v₁) _ (by rw [abs_le]; constructor <;> linarith) q1)
  have f2 := abs_le.mp (fac (w/v₂) _ (by rw [abs_le]; constructor <;> linarith) q2)
  have g1 : w/v₁*(n*v₁*(x₁ + A)) = n*w*(x₁ + A) := by field_simp
  have g2 : w/v₂*(n*v₂*(x₂ + A)) = n*w*(x₂ + A) := by field_simp
  rw [g1] at f1
  rw [g2] at f2
  have hs0 : 0 < n*w := mul_pos hn' hw
  have u1 := mul_le_mul_of_nonneg_left s1 hs0.le
  have u2 := mul_le_mul_of_nonneg_left s2 hs0.le
  have u3 : n*w*τ₂ ≤ 2*e := by
    have : n*w*τ₂ = w/v₂*(n*v₂*τ₂) := by field_simp
    rw [this]
    have h5 : w/v₂ ≤ 2 := by linarith
    exact mul_le_mul h5 hτ₂ (by positivity) zero_le_two
  have r0' := abs_le.mp r0
  have fin : n*w*(histLoss f X (cutBins (c ⟨k, hk⟩ X)) - (∫ x in (0:ℝ)..1, f x^2) - x -
      2*center f X) = n*w*histLoss f X (cutBins (c ⟨k, hk⟩ X)) - n*w*(x + A) := by rw [hA]; ring
  rw [fin, hG, abs_le]
  constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, r0'.1, r0'.2]

end OracleCount.CountCurve

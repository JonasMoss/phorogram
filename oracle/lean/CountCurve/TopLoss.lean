import CountCurve.Packed

/-! # The loss of all fits with nearly the largest number of bins -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ} {n : ℕ} {w : ℝ}

/-- The samples on which some loss is not near D. -/
def lossBad (f : ℝ → ℝ) (d : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (D : ℝ → ℝ) (g : Numbers w → ℝ) (δ ε : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ k : Numbers w, δ ≤ k*w ∧ ε < |n*w*listLoss f d k X - D (g k)|}

theorem lossBad_meas (h : H1Density f) (hw : 0 < w) {τ : ℝ}
    {d : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ} (hd : Fits w τ d) (D : ℝ → ℝ)
    (g : Numbers w → ℝ) (δ ε : ℝ) : MeasurableSet (lossBad f d D g δ ε) := by
  have := numbers_finite hw
  have e : lossBad f d D g δ ε = ⋃ k : Numbers w, {X | δ ≤ k*w ∧
      ε < |n*w*listLoss f d k X - D (g k)|} := by ext X; simp [lossBad]
  rw [e]
  refine MeasurableSet.iUnion fun k => ?_
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (((hd.loss_meas hw h k).const_mul _).sub_const _)))

/-- The losses settle at one function D of k w, which is read off a block curve. -/
theorem loss_dual (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {ι : Type} [Finite ι] {w : ι → ℕ → ℝ}
    (hw : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w i n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) {L : ℕ} (hL : 0 < L) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    ∃ (D S : ℝ → ℝ) (κ ρ : ℝ), 0 < κ ∧ 0 < ρ ∧ Dual (sl f c) (ext f) D S L p₀ ε ∧ ∀ i, ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w i n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w i n) τ d → 0 ≤ τ →
      n*w i n*τ ≤ κ → ∀ g : Numbers (w i n) → ℝ, (∀ k : Numbers (w i n), δ ≤ k*w i n → |g k - k*w i n| ≤ ρ) →
        (sampleLaw f n).real (lossBad f d D g δ ε) ≤ ε := by
  obtain ⟨D, S, κ, ρ, hκ, hρ, -, hdual, H⟩ := settle_dual h hne hc hw hδ hε hL hp₀
  refine ⟨D, S, κ, ρ, hκ, hρ, hdual, fun i => ?_⟩
  filter_upwards [H i, width_window hc one_pos (hw i)] with n hn hn' τ d hd hτ0 hτ g hg
  obtain ⟨Ω, mΩ, μ, hμ, X, r, hX, hbad⟩ := hn τ d hd hτ0 hτ
  have hmeas := lossBad_meas h.h1 hn'.2.1 hd D g δ ε
  have hpre : (sampleLaw f n).real (lossBad f d D g δ ε) = μ.real (X ⁻¹' lossBad f d D g δ ε) := by
    change (iidLaw (densLaw f) n).real _ = _
    unfold Measure.real
    rw [hX.measure_preimage hmeas.nullMeasurableSet]
  rw [hpre]
  refine (measureReal_mono ?_).trans hbad
  intro ω hω hN
  obtain ⟨k, hk, hlt⟩ := hω
  exact absurd hlt (not_lt.mpr (hN k hk _ (hg k hk)).1)

/-- The losses settle at one function D of k w. -/
theorem loss_family (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {ι : Type} [Finite ι] {w : ι → ℕ → ℝ}
    (hw : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w i n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ (D : ℝ → ℝ) (κ ρ : ℝ), 0 < κ ∧ 0 < ρ ∧ ∀ i, ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w i n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w i n) τ d → 0 ≤ τ →
      n*w i n*τ ≤ κ → ∀ g : Numbers (w i n) → ℝ, (∀ k : Numbers (w i n), δ ≤ k*w i n → |g k - k*w i n| ≤ ρ) →
        (sampleLaw f n).real (lossBad f d D g δ ε) ≤ ε := by
  obtain ⟨D, -, κ, ρ, hκ, hρ, -, H⟩ := loss_dual h hne hc hw hδ hε one_pos le_rfl
  exact ⟨D, κ, ρ, hκ, hρ, H⟩

/-- Two sets of small probability do not cover the samples. -/
theorem exists_good (h : H1Density f) {A B : Set (Fin n → ℝ)} {a b : ℝ}
    (hA : (sampleLaw f n).real A ≤ a) (hB : (sampleLaw f n).real B ≤ b) (hab : a + b < 1) :
    ∃ X, X ∉ A ∧ X ∉ B := by
  by_contra! hno
  have := sampleLaw_prob h n
  have e : (univ : Set (Fin n → ℝ)) ⊆ A ∪ B := fun X _ => by
    by_cases hX : X ∈ A
    · exact .inl hX
    · exact .inr (hno X hX)
  have h1 := (measureReal_mono (μ := sampleLaw f n) e).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith

/-- **The loss of all fits with nearly the largest number of bins** is close to that of equal bins
of width w, that is to 1 + c³/12 ∫ f'^2 in units of 1/(n w). The number ρ does not depend on the
probability η. -/
theorem top_loss (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ n in atTop, ∀ (τ : ℝ) (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ),
      Fits (w n) τ d → 0 ≤ τ → n*w n*τ ≤ κ → (sampleLaw f n).real
        (lossBad f d (fun _ => packedLoss f c) (fun k => k*w n) (1-ρ) ε) ≤ η := by
  have H := h.h1
  have := fun n => sampleLaw_prob H n
  have hwin := fun r (hr : 0 < r) => width_window hc hr hw
  have up : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*upWidth (w n)) atTop (𝓝 c) :=
    close_width hc hw ((hwin (1/2) (by norm_num)).mono fun n hn =>
      (up_facts hn.2.1 hn.2.2.1).2.2.1)
  let u : Bool → ℕ → ℝ := fun b n => cond b (w n) (upWidth (w n))
  have hu : ∀ b, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*u b n) atTop (𝓝 c) := fun b => by
    cases b <;> assumption
  let e := min (ε/8) (1/8)
  have he : 0 < e := by positivity
  have he1 : e ≤ ε/8 := min_le_left _ _
  have he2 : e ≤ 1/8 := min_le_right _ _
  obtain ⟨D, κ, ρ, hκ, hρ, hD⟩ := loss_family h hne hc hu (show (0:ℝ) < 1/2 by norm_num) he
  -- the value at one
  have T1 : ∀ᶠ n in atTop, (⌊1/w n⌋₊:ℝ)*upWidth (w n) = 1 :=
    (hwin (1/2) (by norm_num)).mono fun n hn => (up_facts hn.2.1 hn.2.2.1).2.2.2.1
  have one : |D 1 - packedLoss f c| ≤ 2*e := by
    obtain ⟨n, h1, h2, h3, h4⟩ := ((hD false).and ((even_top h hc up T1 he).and
      (T1.and (width_window hc one_pos up)))).exists
    obtain ⟨n2, hpos, hle, -⟩ := h4
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp only [u, cond] at h1
    have hτ : 0 < κ/(n*upWidth (w n)) := by positivity
    choose d hd hd' using fun k : Numbers (upWidth (w n)) =>
      exists_nearBest n hpos k.2.1 k.2.2 hτ
    have h5 := h1 _ d ⟨hd, hd'⟩ hτ.le (by field_simp; exact le_rfl) (fun k => k*upWidth (w n))
      fun k _ => by rw [sub_self, abs_zero]; exact hρ.le
    obtain ⟨X, hX1, hX2⟩ := exists_good H h5 h2 (by linarith)
    have T0 : 0 < ⌊1/w n⌋₊ := by
      rcases Nat.eq_zero_or_pos ⌊1/w n⌋₊ with h | h
      · rw [h] at h3; simp at h3
      · exact h
    let l : Numbers (upWidth (w n)) := ⟨⌊1/w n⌋₊, T0, h3.le⟩
    have el : d l X = evenCuts ⌊1/w n⌋₊ := even_unique (k := ⌊1/w n⌋₊) T0 h3 (hd' l X).wide
    have a1 : |n*upWidth (w n)*histLoss f X (cutBins (evenCuts ⌊1/w n⌋₊)) - D 1| ≤ e := by
      by_contra hlt
      refine hX1 ⟨l, ?_, ?_⟩
      · change 1/2 ≤ (⌊1/w n⌋₊:ℝ)*upWidth (w n); rw [h3]; norm_num
      · change e < |n*upWidth (w n)*histLoss f X (cutBins (d l X)) -
          D ((⌊1/w n⌋₊:ℝ)*upWidth (w n))|
        rw [el, h3]; exact not_le.mp hlt
    have a2 : |n*upWidth (w n)*histLoss f X (cutBins (evenCuts ⌊1/w n⌋₊)) - packedLoss f c| ≤ e :=
      (not_le.mp hX2).le
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  let ρ' := min (ρ/2) (1/2)
  have hρ' : 0 < ρ' := by positivity
  have r1 : ρ' ≤ ρ/2 := min_le_left _ _
  have r2 : ρ' ≤ 1/2 := min_le_right _ _
  refine ⟨ρ', hρ', r2, fun η hη => ?_⟩
  let e' := min e η
  have he' : 0 < e' := by positivity
  have he1' : e' ≤ e := min_le_left _ _
  obtain ⟨D', κ', σ, hκ', hσ, hD'⟩ := loss_family h hne hc (ι := Unit) (fun _ => hw)
    (show (0:ℝ) < 1/2 by norm_num) he'
  refine ⟨κ', hκ', ?_⟩
  -- the two limits agree near one
  filter_upwards [hD true, hD' (), hwin (min (ρ/2) 1) (by positivity)]
    with n h1 h2 h3 τ d hd hτ0 hτ
  obtain ⟨n2, hpos, hle, hone, -⟩ := h3
  dsimp only [u, cond] at h1
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hσ' : 0 < min κ κ'/(n*w n) := by positivity
  choose d₀ hd₀ hd₀' using fun k : Numbers (w n) => exists_nearBest n hpos k.2.1 k.2.2 hσ'
  have h4 := h1 _ d₀ ⟨hd₀, hd₀'⟩ hσ'.le (by field_simp; exact min_le_left _ _)
  have zero : ∀ k : Numbers (w n), |(k:ℕ)*w n - k*w n| ≤ σ := fun k => by
    rw [sub_self, abs_zero]; exact hσ.le
  have h5 := h2 _ d₀ ⟨hd₀, hd₀'⟩ hσ'.le (by field_simp; exact min_le_right _ _) (fun k => k*w n)
    fun k _ => zero k
  have near : ∀ k : Numbers (w n), 1-ρ' ≤ k*w n → |(1:ℝ) - k*w n| ≤ ρ := fun k hk => by
    have := k.2.2
    rw [abs_of_nonneg (by linarith)]; linarith
  classical
  let g : Numbers (w n) → ℝ := fun k => if 1-ρ' ≤ k*w n then 1 else k*w n
  have h6 := h4 g fun k _ => by
    simp only [g]
    split_ifs with hk
    · exact near k hk
    · rw [sub_self, abs_zero]; exact hρ.le
  obtain ⟨X, hX1, hX2⟩ := exists_good H h6 h5 (by linarith)
  have agree : ∀ k : Numbers (w n), 1-ρ' ≤ k*w n → |D' (k*w n) - D 1| ≤ 2*e := fun k hk => by
    have hk2 : 1/2 ≤ k*w n := by linarith
    have b1 : |n*w n*listLoss f d₀ k X - D (g k)| ≤ e := by
      by_contra hlt; exact hX1 ⟨k, hk2, not_le.mp hlt⟩
    have b2 : |n*w n*listLoss f d₀ k X - D' (k*w n)| ≤ e' := by
      by_contra hlt; exact hX2 ⟨k, hk2, not_le.mp hlt⟩
    have eg : g k = 1 := ite_eq_left hk
    rw [eg] at b1
    rw [abs_le] at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((h2 τ d hd hτ0 hτ (fun k => k*w n) fun k _ => zero k).trans (min_le_right _ _))
  rintro Y ⟨k, hk, hlt⟩
  refine ⟨k, by linarith, ?_⟩
  by_contra hno
  have b3 := agree k hk
  have b4 := not_lt.mp hno
  refine absurd hlt (not_lt.mpr ?_)
  dsimp only at b4 ⊢
  rw [abs_le] at *
  constructor <;> linarith [b3.1, b3.2, b4.1, b4.2, one.1, one.2]

end OracleCount.CountCurve

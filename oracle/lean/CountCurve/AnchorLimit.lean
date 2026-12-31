import CountCurve.Anchor

/-! # The gaps settle at a known common term, for finitely many sequences of widths -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

/-- The inverses of the integers next to 1/w. -/
def upWidth (w : ℝ) : ℝ := 1/(⌊1/w⌋₊:ℝ)
def downWidth (w : ℝ) : ℝ := 1/(⌈1/w⌉₊:ℝ)

theorem up_facts {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1/2) : w ≤ upWidth w ∧ 1 - w ≤ w/upWidth w ∧
    |upWidth w - w| ≤ 2*w^2 ∧ ⌊1/w⌋₊*upWidth w = 1 ∧ ∀ k : ℕ, k*w ≤ 1 → k*upWidth w ≤ 1 := by
  have h1 := Nat.floor_le (show 0 ≤ 1/w by positivity)
  have h2 := Nat.lt_floor_add_one (1/w)
  have h3 : ∀ k : ℕ, k*w ≤ 1 → (k:ℝ) ≤ ⌊1/w⌋₊ := fun k hk => by
    exact_mod_cast Nat.le_floor ((le_div_iff₀ hw).mpr hk)
  have h4 : (0:ℝ) < ⌊1/w⌋₊ := zero_lt_one.trans_le (by exact_mod_cast h3 1 (by simp; linarith))
  unfold upWidth
  generalize (⌊1/w⌋₊:ℝ) = T at *
  rw [le_div_iff₀ hw] at h1
  rw [div_lt_iff₀ hw] at h2
  have e : w/(1/T) = w*T := by field_simp
  have h5 : w ≤ 1/T := by rw [le_div_iff₀ h4]; linarith
  refine ⟨h5, by rw [e]; linarith, ?_, by field_simp, fun k hk => ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    have h6 : 1/T ≤ 2*w := by rw [div_le_iff₀ h4]; nlinarith
    have h7 : 1/T - w = 1/T*(1 - T*w) := by field_simp
    rw [h7]
    calc _ ≤ 2*w*w := mul_le_mul h6 (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  · rw [mul_one_div, div_le_one h4]; exact h3 k hk

theorem down_facts {w : ℝ} (hw : 0 < w) : 0 < downWidth w ∧ downWidth w ≤ w ∧
    w/downWidth w ≤ 1 + w ∧ |downWidth w - w| ≤ 2*w^2 ∧ ⌈1/w⌉₊*downWidth w = 1 := by
  have h1 := Nat.le_ceil (1/w)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ 1/w by positivity)
  have h4 : (0:ℝ) < ⌈1/w⌉₊ := lt_of_lt_of_le (by positivity) h1
  unfold downWidth
  generalize (⌈1/w⌉₊:ℝ) = T at *
  rw [div_le_iff₀ hw] at h1
  have h3 : T*w < 1 + w := by
    have := mul_lt_mul_of_pos_right h2 hw
    rwa [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at this
  have h5 : 1/T ≤ w := by rw [div_le_iff₀ h4]; linarith
  refine ⟨by positivity, h5, ?_, ?_, by field_simp⟩
  · rw [show w/(1/T) = T*w by field_simp]; exact h3.le
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h7 : w - 1/T = 1/T*(T*w - 1) := by field_simp
    rw [h7]
    calc _ ≤ w*w := mul_le_mul h5 (by linarith) (by linarith) hw.le
      _ ≤ _ := by nlinarith

/-- The samples on which some gap is not near G. -/
def gapBad {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (G : ℝ → ℝ) (g : Numbers w → ℝ) (δ ε : ℝ) : Set (Fin n → ℝ) := {X | ∃ k : Numbers w, δ ≤ k*w ∧
  ε < |n*w*(gapOf f X (cutBins (c k X)) - 2*center f X) - G (g k)|}

/-- **The gaps settle, and the common term is the centred mean of f over the sample.** The limit is
read off the block curves of loss and score. The first part is the same for the losses. -/
theorem anchor_dual {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {ι : Type} [Finite ι] {w : ι → ℕ → ℝ}
    (hw : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w i n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) : ∃ (D S : ℝ → ℝ) (κ ρ : ℝ), 0 < κ ∧ 0 < ρ ∧
      Dual (sl f c) (ext f) D S 1 p₀ ε ∧ ∀ i, ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w i n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w i n) τ d → 0 ≤ τ →
      n*w i n*τ ≤ κ → ∀ g : Numbers (w i n) → ℝ, (∀ k, |g k - k*w i n| ≤ ρ) →
        (sampleLaw f n).real {X | ∃ k : Numbers (w i n), δ ≤ k*w i n ∧
          ε < |n*w i n*listLoss f d k X - D (g k)|} ≤ ε ∧
        (sampleLaw f n).real (gapBad f d (fun z => D z - (S z - S 1 + D 1 - 2)) g δ ε) ≤ ε := by
  have hwin := fun i r (hr : 0 < r) => width_window hc hr (hw i)
  have up : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*upWidth (w i n)) atTop (𝓝 c) := fun i =>
    close_width hc (hw i) ((hwin i (1/2) (by norm_num)).mono fun n hn =>
      (up_facts hn.2.1 hn.2.2.1).2.2.1)
  have down : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*downWidth (w i n)) atTop (𝓝 c) := fun i =>
    close_width hc (hw i) ((hwin i 1 one_pos).mono fun n hn => (down_facts hn.2.1).2.2.2.1)
  let W : ι × Option Bool → ℕ → ℝ := fun x n => match x.2 with
    | none => w x.1 n
    | some true => upWidth (w x.1 n)
    | some false => downWidth (w x.1 n)
  have hW : ∀ x, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*W x n) atTop (𝓝 c) := fun x => by
    rcases x with ⟨i, _ | _ | _⟩
    exacts [hw i, down i, up i]
  let δ' := min (δ/2) 1
  have hδ' : 0 < δ' := by positivity
  let e := ε/8
  have he : 0 < e := by positivity
  obtain ⟨D, S, κ, ρ, hκ, hρ, ⟨B, hB⟩, hdual, H⟩ := settle_pair h hne hc hW hδ' he hp₀
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  let B' := 2*B + |D 1| + 2
  let ρ' := min (ρ/2) 1
  refine ⟨D, S, min κ e, ρ', by positivity, by positivity,
    hdual.mono (by simp only [e]; linarith), fun i => ?_⟩
  filter_upwards [H (i, none), H (i, some true), H (i, some false), even_likely h hc (up i) hδ' he he,
    even_likely h hc (down i) hδ' he he, hwin i (min (min (1/2) (δ/2)) (min (ρ/2) (e/(B' + 3*e))))
      (by positivity)] with n H0 H1 H2 E1 E2 hsm τ d hd hτ0 hτ g hg
  obtain ⟨n2, hpos, hle, hone, -⟩ := hsm
  dsimp only [W] at H0 H1 H2
  obtain ⟨a1, a2⟩ := le_min_iff.mp hle
  obtain ⟨a1, a3⟩ := le_min_iff.mp a1
  obtain ⟨a2, a4⟩ := le_min_iff.mp a2
  rw [le_div_iff₀ (by positivity)] at a4
  obtain ⟨p1, p2, -, p4, p5⟩ := up_facts hpos a1
  obtain ⟨q0, q1, q2, -, q4⟩ := down_facts hpos
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  generalize upWidth (w i n) = v₁ at *
  generalize downWidth (w i n) = v₂ at *
  generalize w i n = w at *
  have hv₁ : 0 < v₁ := hpos.trans_le p1
  -- fits for the two neighbours of w
  let σ : ℝ → ℝ := fun v => min κ e/(n*v)
  have hσ : ∀ v, 0 < v → 0 < σ v ∧ n*v*σ v = min κ e := fun v hv => by
    refine ⟨by positivity, by simp only [σ]; field_simp⟩
  obtain ⟨hσ1, eσ1⟩ := hσ v₁ hv₁
  obtain ⟨hσ2, eσ2⟩ := hσ v₂ q0
  choose d₁ hd₁ hd₁' using fun k : Numbers v₁ => exists_nearBest n hv₁ k.2.1 k.2.2 hσ1
  choose d₂ hd₂ hd₂' using fun k : Numbers v₂ => exists_nearBest n q0 k.2.1 k.2.2 hσ2
  have F₁ : Fits v₁ (σ v₁) d₁ := ⟨hd₁, hd₁'⟩
  have F₂ : Fits v₂ (σ v₂) d₂ := ⟨hd₂, hd₂'⟩
  -- the points at which D and S are read off
  let ext' : ℕ → ℝ := fun k => if hk : 1 ≤ k ∧ k*w ≤ 1 then g ⟨k, hk⟩ else k*w
  have hext : ∀ k : Numbers w, ext' k = g k := fun k => by simp only [ext', dite_eq_left k.2]
  have hext' : ∀ k : ℕ, |ext' k - k*w| ≤ ρ/2 := fun k => by
    by_cases hk : 1 ≤ k ∧ k*w ≤ 1
    · simp only [ext', dite_eq_left hk]; exact (hg ⟨k, hk⟩).trans (min_le_left _ _)
    · simp only [ext', dite_eq_right hk, sub_self, abs_zero]; positivity
  have near₁ : ∀ k : Numbers v₁, |ext' k - k*v₁| ≤ ρ := fun k => by
    have h1 := abs_le.mp (hext' k)
    have h2 : (k:ℕ)*w ≤ (k:ℕ)*v₁ := by gcongr
    have h3 : (k:ℕ)*v₁*(1 - w/v₁) ≤ 1*w := mul_le_mul k.2.2 (by linarith)
      (by linarith [(div_le_one hv₁).mpr p1]) zero_le_one
    have h4 : (k:ℕ)*v₁*(1 - w/v₁) = (k:ℕ)*v₁ - (k:ℕ)*w := by field_simp
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have near₂ : ∀ k : Numbers v₂, |ext' k - k*v₂| ≤ ρ := fun k => by
    have h1 := abs_le.mp (hext' k)
    have h2 : (k:ℕ)*v₂ ≤ (k:ℕ)*w := by gcongr
    have h3 : (k:ℕ)*v₂*(w/v₂ - 1) ≤ 1*w := mul_le_mul k.2.2 (by linarith)
      (by linarith [(one_le_div q0).mpr q1]) zero_le_one
    have h4 : (k:ℕ)*v₂*(w/v₂ - 1) = (k:ℕ)*w - (k:ℕ)*v₂ := by field_simp
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have self : ∀ (v : ℝ) (k : ℕ), |k*v - k*v| ≤ ρ := fun v k => by
    rw [sub_self, abs_zero]; exact hρ.le
  have P0 := H0 τ d hd hτ0 (hτ.trans (min_le_left _ _)) g g
    (fun k => (hg k).trans ((min_le_left _ _).trans (by linarith)))
    (fun k => (hg k).trans ((min_le_left _ _).trans (by linarith)))
  have P1 := H1 _ d₁ F₁ hσ1.le (eσ1.le.trans (min_le_left _ _)) (fun k => ext' k) (fun k => k*v₁)
    near₁ (fun k => self v₁ k)
  have P2 := H2 _ d₂ F₂ hσ2.le (eσ2.le.trans (min_le_left _ _)) (fun k => ext' k) (fun k => k*v₂)
    near₂ (fun k => self v₂ k)
  have := sampleLaw_prob h.h1 n
  have loss : ∀ X ∉ pairBad f d D S g g δ' e, ∀ k : Numbers w, δ ≤ k*w →
      |n*w*histLoss f X (cutBins (d k X)) - D (g k)| ≤ e := fun X hX k hk => by
    by_contra hlt
    have hk1 : δ' ≤ k*w := (min_le_left _ _).trans (by linarith)
    exact hX ⟨k, k, ⟨hk1, hk1⟩, .inl (not_le.mp hlt)⟩
  refine ⟨(measureReal_mono ?_).trans (P0.trans (by simp only [e]; linarith)), ?_⟩
  · rintro X ⟨k, hk, hX⟩
    by_contra hno
    have h1 := loss X hno k hk
    change ε < |n*w*histLoss f X (cutBins (d k X)) - D (g k)| at hX
    simp only [e] at h1; linarith
  have hsub : gapBad f d (fun z => D z - (S z - S 1 + D 1 - 2)) g δ ε ⊆
      pairBad f d D S g g δ' e ∪ (pairBad f d₁ D S (fun k => ext' k) (fun k => k*v₁) δ' e ∪
        (pairBad f d₂ D S (fun k => ext' k) (fun k => k*v₂) δ' e ∪
          (evenBad f n v₁ δ' e ∪ evenBad f n v₂ δ' e))) := by
    rintro X ⟨k, hk, hX⟩
    by_contra hno
    obtain ⟨x0, x1⟩ := not_or.mp hno
    obtain ⟨x1, x2⟩ := not_or.mp x1
    obtain ⟨x2, x3⟩ := not_or.mp x2
    obtain ⟨x3, x4⟩ := not_or.mp x3
    have hk2 : δ/2 ≤ (k:ℕ)*v₂ := by
      have h1 : (k:ℕ)*w*(1 - v₂/w) ≤ 1*w := by
        refine mul_le_mul k.2.2 ?_ (by linarith [(div_le_one hpos).mpr q1]) zero_le_one
        have h5 : 1 - w ≤ v₂/w := by
          rw [le_div_iff₀ hpos]
          rw [div_le_iff₀ q0] at q2
          nlinarith
        linarith
      have h4 : (k:ℕ)*w*(1 - v₂/w) = (k:ℕ)*w - (k:ℕ)*v₂ := by field_simp
      linarith
    have r0 := loss X x0 k hk
    have hgk : |g k| ≤ 2 := by
      have h1 := abs_le.mp ((hg k).trans (min_le_right _ _))
      have h2 : 0 ≤ (k:ℕ)*w := by positivity
      have h3 := k.2.2
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    refine absurd hX (not_lt.mpr ?_)
    refine (anchor_row (D := D) (S := S) (G := fun z => D z - (S z - S 1 + D 1 - 2)) (g := g k)
      (B := B') (by omega) hpos q0 p1 q1 p5 p2 q2 hd F₁ F₂ he ?_ a4 (by linarith)
      (hτ.trans (min_le_right _ _)) (eσ2.le.trans (min_le_right _ _)) rfl r0 (fun l hl => ?_)
      fun l hl => ?_).trans (by simp only [e]; linarith)
    · have b1 := abs_le.mp (hB _ hgk)
      have b2 := abs_le.mp (hB 1 (by norm_num))
      have b3 := abs_le.mp (le_refl |D 1|)
      simp only [B']
      rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
    · have := unit_value (by omega) hv₁ p4 F₁ (D := D) (S := S) (g := fun k => ext' k)
        (g' := fun k => k*v₁) (fun k hk => by simp only [hk]; exact p4) (min_le_right _ _) x1 x3 l
        (by rw [hl]
            have : (k:ℕ)*w ≤ (k:ℕ)*v₁ := by gcongr
            exact (min_le_left _ _).trans (by linarith))
      have e9 : ext' (l:ℕ) = g k := (congrArg ext' hl).trans (hext k)
      simp only [e9] at this
      exact this
    · have := unit_value (by omega) q0 q4 F₂ (D := D) (S := S) (g := fun k => ext' k)
        (g' := fun k => k*v₂) (fun k hk => by simp only [hk]; exact q4) (min_le_right _ _) x2 x4 l
        (by rw [hl]; exact (min_le_left _ _).trans hk2)
      have e9 : ext' (l:ℕ) = g k := (congrArg ext' hl).trans (hext k)
      simp only [e9] at this
      exact this
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have u1 := (measureReal_union_le (μ := sampleLaw f n) _ _).trans (add_le_add P1
    ((measureReal_union_le _ _).trans (add_le_add P2 ((measureReal_union_le _ _).trans
      (add_le_add E1 E2)))))
  refine (add_le_add P0 u1).trans ?_
  simp only [e]; linarith

/-- The gaps settle at one function G of k w. -/
theorem anchor {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {ι : Type} [Finite ι] {w : ι → ℕ → ℝ}
    (hw : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w i n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ (G : ℝ → ℝ) (κ ρ : ℝ), 0 < κ ∧ 0 < ρ ∧ ∀ i, ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w i n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w i n) τ d → 0 ≤ τ →
      n*w i n*τ ≤ κ → ∀ g : Numbers (w i n) → ℝ, (∀ k, |g k - k*w i n| ≤ ρ) →
        (sampleLaw f n).real (gapBad f d G g δ ε) ≤ ε := by
  obtain ⟨D, S, κ, ρ, hκ, hρ, -, H⟩ := anchor_dual h hne hc hw hδ hε le_rfl
  exact ⟨_, κ, ρ, hκ, hρ, fun i => (H i).mono fun n hn τ d hd hτ0 hτ g hg => (hn τ d hd hτ0 hτ g hg).2⟩

end OracleCount.CountCurve

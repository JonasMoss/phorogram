module

public import TameBins.RestShort
public import TameBins.RestMain

/-!
# Compact windows

`windowClose`: in a compact window `[u,w]` inside of a curved piece the number of bins of a best
histogram is the count of the problem on `[u,w)`, up to `o(√n)` in mean square.

There are cuts at a distance of about `ℓ = n^(-1/4)` to the left and to the right of `u` and of `w`,
off an event of probability `C n^(1/2) exp (-c n^(1/24))` (`row_cuts`). They are knots of all best cores
(`cut_near`). Between the two inner cuts the number of bins of a best histogram and the count of the
problem agree up to 2 (`least_part`, `greatest_part`). What is left lies in four intervals of length at
most `6 ℓ`, and has a second moment of at most `C (n^(2/3) ℓ)^2 = C n^(5/6)` (`short_count`).
With this, `RestSmall` and the normal limit need the arms and the flat intervals only.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Rest
open OracleCount (Batch draw)
open OracleCount.CLT
open FreeCuts (Knot below upto bins)

variable {n : ℕ} {X : Fin n → ℝ} {f F : ℝ → ℝ} {D : Set ℝ} {s : List Knot}
  {a b c u w lo hi ℓ τ₀ τ₁ τ₂ τ₃ : ℝ} {k : ℕ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The bins on both sides of a knot. -/
theorem inside_add (h : Steps s) (hb : (b, k) ∈ s) (h1 : a ≤ b) (h2 : b ≤ c) :
    inside (Icc a c) s = inside (Icc a b) s + inside (Icc b c) s := by
  classical
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hb
  have h3 := List.pairwise_append.1 (steps_iff.1 h)
  have hu : ∀ z ∈ u, z.1 < b := fun z hz => (h3.2.2 z hz (b, k) (by simp)).1
  have hv : ∀ z ∈ v, b < z.1 := fun z hz => ((List.pairwise_cons.1 h3.2.1).1 z hz).1
  have e1 : u.filter (fun z => decide (z.1 ∈ Icc a c)) = u.filter fun z => decide (z.1 ∈ Icc a b) :=
    List.filter_congr fun z hz => by simp [(hu z hz).le, (hu z hz).le.trans h2]
  have e2 : v.filter (fun z => decide (z.1 ∈ Icc a c)) = v.filter fun z => decide (z.1 ∈ Icc b c) :=
    List.filter_congr fun z hz => by simp [(hv z hz).le, h1.trans (hv z hz).le]
  have e3 : v.filter (fun z => decide (z.1 ∈ Icc a b)) = [] :=
    List.filter_eq_nil_iff.2 fun z hz => by simp [hv z hz]
  have e4 : u.filter (fun z => decide (z.1 ∈ Icc b c)) = [] :=
    List.filter_eq_nil_iff.2 fun z hz => by simp [hu z hz]
  have k1 : decide (b ∈ Icc a c) = true := by simp [h1, h2]
  have k2 : decide (b ∈ Icc a b) = true := by simp [h1]
  have k3 : decide (b ∈ Icc b c) = true := by simp [h2]
  rw [inside_filter ordConnected_Icc _ h, inside_filter ordConnected_Icc _ h,
    inside_filter ordConnected_Icc _ h, inside_univ, inside_univ, inside_univ]
  simp only [List.filter_append, List.filter_cons, k1, k2, k3, e1, e2, e3, e4, ite_true,
    List.nil_append]
  exact FreeCuts.bins_append _ _ _

/-- The bins of a best core between two of its knots with left counts. -/
theorem inside_le_hi (hF : Continuous F) (h : ∀ x ∈ Icc lo hi, f x = F x) (hI : Icc lo hi ⊆ D)
    (hn : 0 < n) (hX : Function.Injective X) (hc : Counted f n (draw n X) lo hi)
    (hs : Gap.IsBest f D X s) (h1 : lo ≤ a) (hab : a < b) (h2 : b ≤ hi) (ha : (a, below X a) ∈ s)
    (hb : (b, below X b) ∈ s) : (inside (Icc a b) s : ℝ) ≤ winHi f n a b (draw n X) := by
  have hsub : Icc a b ⊆ Icc lo hi := Icc_subset_Icc h1 h2
  exact Nat.cast_le.2 (le_csSup (hc a b h1 hab h2).2
    (part_near hF (fun x hx => h x (hsub hx)) (hsub.trans hI) hn hX hab hs ha hb).1)

/-- **The comparison for one sample**, with cuts on both sides of `u` and of `w`. -/
theorem window_sample (hF : Continuous F) (h : ∀ x ∈ Icc lo hi, f x = F x) (hI : Icc lo hi ⊆ D)
    (hn : 0 < n) (hX : Function.Injective X) (hc : Counted f n (draw n X) lo hi) (hW : IsWin win)
    (hs : Gap.IsBest f D X s) (hlo : lo ≤ u - 3 * ℓ) (huw : u + 3 * ℓ ≤ w - 3 * ℓ)
    (hhi : w + 3 * ℓ ≤ hi)
    (m₀ : τ₀ ∈ Ioo (u - 2 * ℓ) (u - ℓ)) (m₁ : τ₁ ∈ Ioo (u + ℓ) (u + 2 * ℓ))
    (m₂ : τ₂ ∈ Ioo (w - 2 * ℓ) (w - ℓ)) (m₃ : τ₃ ∈ Ioo (w + ℓ) (w + 2 * ℓ))
    (a₀ : Adds f n (draw n X) lo hi (u - 2 * ℓ) (u - ℓ) τ₀)
    (a₁ : Adds f n (draw n X) lo hi (u + ℓ) (u + 2 * ℓ) τ₁)
    (a₂ : Adds f n (draw n X) lo hi (w - 2 * ℓ) (w - ℓ) τ₂)
    (a₃ : Adds f n (draw n X) lo hi (w + ℓ) (w + 2 * ℓ) τ₃)
    (k₀ : (τ₀, below X τ₀) ∈ s) (k₁ : (τ₁, below X τ₁) ∈ s) (k₂ : (τ₂, below X τ₂) ∈ s)
    (k₃ : (τ₃, below X τ₃) ∈ s)
    (hmid : |(inside (Icc τ₁ τ₂) s : ℝ) - win f n τ₁ τ₂ (draw n X)| ≤ 2) :
    |(inside (Icc u w) s : ℝ) - win f n u w (draw n X)| ≤
      2 + winHi f n (u - 3 * ℓ) (u + 3 * ℓ) (draw n X) + winHi f n (w - 3 * ℓ) (w + 3 * ℓ) (draw n X) +
        winHi f n u (u + 3 * ℓ) (draw n X) + winHi f n (w - 3 * ℓ) w (draw n X) := by
  set W := draw n X
  obtain ⟨m₀, m₀'⟩ := m₀
  obtain ⟨m₁, m₁'⟩ := m₁
  obtain ⟨m₂, m₂'⟩ := m₂
  obtain ⟨m₃, m₃'⟩ := m₃
  have hHi : IsWin winHi := Or.inr rfl
  have pos := fun a b => win_nonneg hHi f n a b W
  have pos' := fun a b => win_nonneg hW f n a b W
  have hst := core_steps hs.1
  -- the bins of the histogram
  have i1 : inside (Icc τ₁ τ₂) s ≤ inside (Icc u w) s :=
    inside_mono (Icc_subset_Icc (by linarith) (by linarith)) s
  have i2 : inside (Icc u w) s ≤ inside (Icc τ₀ τ₃) s :=
    inside_mono (Icc_subset_Icc (by linarith) (by linarith)) s
  rw [inside_add hst k₁ (by linarith) (by linarith : τ₁ ≤ τ₃),
    inside_add hst k₂ (by linarith) (by linarith : τ₂ ≤ τ₃)] at i2
  have i1' : (inside (Icc τ₁ τ₂) s : ℝ) ≤ inside (Icc u w) s := by exact_mod_cast i1
  have i2' : (inside (Icc u w) s : ℝ) ≤ inside (Icc τ₀ τ₁) s + (inside (Icc τ₁ τ₂) s +
    inside (Icc τ₂ τ₃) s) := by exact_mod_cast i2
  have j1 := inside_le_hi hF h hI hn hX hc hs (by linarith) (by linarith : τ₀ < τ₁) (by linarith) k₀ k₁
  have j2 := inside_le_hi hF h hI hn hX hc hs (by linarith) (by linarith : τ₂ < τ₃) (by linarith) k₂ k₃
  -- the counts of the problems
  have b1 := win_add hc hHi (a := u - 3 * ℓ) (b := u + 3 * ℓ) (by linarith) (by linarith) (by linarith)
    (by linarith) (a₀ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have b2 := win_add hc hHi (a := τ₀) (b := u + 3 * ℓ) (by linarith) (by linarith) (by linarith)
    (by linarith) (a₁ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have b3 := win_add hc hHi (a := w - 3 * ℓ) (b := w + 3 * ℓ) (by linarith) (by linarith) (by linarith)
    (by linarith) (a₂ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have b4 := win_add hc hHi (a := τ₂) (b := w + 3 * ℓ) (by linarith) (by linarith) (by linarith)
    (by linarith) (a₃ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have b5 := win_add hc hHi (a := u) (b := u + 3 * ℓ) (by linarith) (by linarith) (by linarith)
    (by linarith) (a₁ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have b6 := win_add hc hHi (a := w - 3 * ℓ) (b := w) (by linarith) (by linarith) (by linarith)
    (by linarith) (a₂ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have c1 := win_add hc hW (a := u) (b := w) (by linarith) (by linarith) (by linarith)
    (by linarith) (a₁ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have c2 := win_add hc hW (a := τ₁) (b := w) (by linarith) (by linarith) (by linarith)
    (by linarith) (a₂ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have d1 := win_le_hi hc hW (a := u) (b := τ₁) (by linarith) (by linarith) (by linarith)
  have d2 := win_le_hi hc hW (a := τ₂) (b := w) (by linarith) (by linarith) (by linarith)
  obtain ⟨h1, h2⟩ := abs_le.1 hmid
  rw [abs_le]
  constructor
  · linarith [pos τ₁ (u + 3 * ℓ), pos (w - 3 * ℓ) τ₂, pos (u - 3 * ℓ) (u + 3 * ℓ),
      pos (w - 3 * ℓ) (w + 3 * ℓ)]
  · linarith [pos (u - 3 * ℓ) τ₀, pos τ₁ (u + 3 * ℓ), pos (w - 3 * ℓ) τ₂, pos τ₃ (w + 3 * ℓ),
      pos u (u + 3 * ℓ), pos (w - 3 * ℓ) w, pos' u τ₁, pos' τ₂ w]

/-! ### Rates -/

theorem rates {A C₁ C c₁ c δ : ℝ} (hC₁ : 0 ≤ C₁) (hC : 0 ≤ C) (h₁ : 0 < c₁)
    (h₂ : 0 < c) (hδ : 0 < δ) : ∀ᶠ y : ℝ in atTop,
      6 * (4 + A * y ^ 20 + y ^ 48 * (C₁ * Real.exp (-(c₁ * y ^ 24)) +
        4 * (C * y ^ 12 * Real.exp (-(c * y))))) ≤ δ * y ^ 24 := by
  have k1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 48 c₁ h₁
  have k2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 60 c h₂
  filter_upwards [k1.eventually_le_const one_pos, k2.eventually_le_const one_pos,
    eventually_ge_atTop 1, eventually_ge_atTop (6 * (4 + A + C₁ + 4 * C) / δ)] with y h1 h2 hy hy'
  have e1 : y ^ (48 : ℝ) = y ^ 48 := by exact_mod_cast Real.rpow_natCast y 48
  have e2 : y ^ (60 : ℝ) = y ^ 60 := by exact_mod_cast Real.rpow_natCast y 60
  rw [e1] at h1
  rw [e2] at h2
  have h0 : 0 < y := by linarith
  have h3 : Real.exp (-(c₁ * y ^ 24)) ≤ Real.exp (-c₁ * y) := by
    refine Real.exp_le_exp.2 ?_
    have := le_self_pow₀ hy (by norm_num : 24 ≠ 0)
    nlinarith
  have h4 : y ^ 48 * (C₁ * Real.exp (-(c₁ * y ^ 24))) ≤ C₁ := by
    calc _ = C₁ * (y ^ 48 * Real.exp (-(c₁ * y ^ 24))) := by ring
      _ ≤ C₁ * (y ^ 48 * Real.exp (-c₁ * y)) := by gcongr
      _ ≤ C₁ * 1 := by gcongr
      _ = _ := mul_one _
  have h5 : y ^ 48 * (4 * (C * y ^ 12 * Real.exp (-(c * y)))) ≤ 4 * C := by
    calc _ = 4 * C * (y ^ 60 * Real.exp (-c * y)) := by rw [neg_mul]; ring
      _ ≤ 4 * C * 1 := by gcongr
      _ = _ := mul_one _
  have h6 : 1 ≤ y ^ 20 := one_le_pow₀ hy
  have h7 : y ≤ y ^ 4 := le_self_pow₀ hy (by norm_num)
  rw [div_le_iff₀ hδ] at hy'
  have hK : 0 ≤ 4 + C₁ + 4 * C := by positivity
  calc _ ≤ 6 * (4 + A * y ^ 20 + (C₁ + 4 * C)) := by linarith
    _ ≤ 6 * (4 + A + C₁ + 4 * C) * y ^ 20 := by nlinarith
    _ ≤ y ^ 4 * δ * y ^ 20 := mul_le_mul_of_nonneg_right
        (hy'.trans (mul_le_mul_of_nonneg_right h7 hδ.le)) (by positivity)
    _ = _ := by ring

/-! ### The error in mean square -/

theorem sq_six (x : ℝ) (t₁ t₂ t₃ t₄ i : ℝ) : (x + t₁ + t₂ + t₃ + t₄ + i) ^ 2 ≤
    6 * (x ^ 2 + t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 + i ^ 2) := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := ![x, t₁, t₂, t₃, t₄, i])
  simp only [Fin.sum_univ_six, Finset.card_univ, Fintype.card_fin] at this
  simpa using this

theorem error_sq {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {T₁ T₂ T₃ T₄ : (Fin n → ℝ) → ℝ}
    {V : ℝ} (h₁ : MemLp T₁ 2 μ ∧ ∫ X, T₁ X ^ 2 ∂μ ≤ V) (h₂ : MemLp T₂ 2 μ ∧ ∫ X, T₂ X ^ 2 ∂μ ≤ V)
    (h₃ : MemLp T₃ 2 μ ∧ ∫ X, T₃ X ^ 2 ∂μ ≤ V) (h₄ : MemLp T₄ 2 μ ∧ ∫ X, T₄ X ^ 2 ∂μ ≤ V)
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    MemLp (fun X => 2 + T₁ X + T₂ X + T₃ X + T₄ X + B.indicator (fun _ => (n : ℝ)) X) 2 μ ∧
      ∫ X, (2 + T₁ X + T₂ X + T₃ X + T₄ X + B.indicator (fun _ => (n : ℝ)) X) ^ 2 ∂μ ≤
        6 * (4 + 4 * V + n ^ 2 * μ.real B) := by
  have hi : MemLp (B.indicator fun _ => (n : ℝ)) 2 μ := (memLp_const _).indicator hB.nullMeasurableSet
  have hE := ((((memLp_const (2 : ℝ)).add h₁.1).add h₂.1).add h₃.1).add h₄.1 |>.add hi
  refine ⟨hE, ?_⟩
  have i₁ := h₁.1.integrable_sq
  have i₂ := h₂.1.integrable_sq
  have i₃ := h₃.1.integrable_sq
  have i₄ := h₄.1.integrable_sq
  have i₅ := hi.integrable_sq
  have e5 : ∫ X, B.indicator (fun _ => (n : ℝ)) X ^ 2 ∂μ = n ^ 2 * μ.real B := by
    have : (fun X => B.indicator (fun _ => (n : ℝ)) X ^ 2) = B.indicator fun _ => (n : ℝ) ^ 2 := by
      funext X; by_cases h : X ∈ B <;> simp [h]
    rw [this, integral_indicator_const _ hB, smul_eq_mul, mul_comm]
  have i0 : Integrable (fun _ : Fin n → ℝ => (2 : ℝ) ^ 2) μ := integrable_const _
  have j₁ : Integrable (fun X => (2 : ℝ) ^ 2 + T₁ X ^ 2) μ := i0.add i₁
  have j₂ : Integrable (fun X => (2 : ℝ) ^ 2 + T₁ X ^ 2 + T₂ X ^ 2) μ := j₁.add i₂
  have j₃ : Integrable (fun X => (2 : ℝ) ^ 2 + T₁ X ^ 2 + T₂ X ^ 2 + T₃ X ^ 2) μ := j₂.add i₃
  have j₄ : Integrable (fun X => (2 : ℝ) ^ 2 + T₁ X ^ 2 + T₂ X ^ 2 + T₃ X ^ 2 + T₄ X ^ 2) μ :=
    j₃.add i₄
  calc _ ≤ ∫ X, 6 * (2 ^ 2 + T₁ X ^ 2 + T₂ X ^ 2 + T₃ X ^ 2 + T₄ X ^ 2 +
        B.indicator (fun _ => (n : ℝ)) X ^ 2) ∂μ :=
        integral_mono hE.integrable_sq ((j₄.add i₅).const_mul 6)
          fun X => sq_six _ _ _ _ _ _
    _ = 6 * (4 + ∫ X, T₁ X ^ 2 ∂μ + ∫ X, T₂ X ^ 2 ∂μ + ∫ X, T₃ X ^ 2 ∂μ + ∫ X, T₄ X ^ 2 ∂μ +
        n ^ 2 * μ.real B) := by
        rw [integral_const_mul, integral_add j₄ i₅, integral_add j₃ i₄, integral_add j₂ i₃,
          integral_add j₁ i₂, integral_add i0 i₁, e5]
        simp only [integral_const, probReal_univ, one_smul]; norm_num
    _ ≤ _ := by linarith [h₁.2, h₂.2, h₃.2, h₄.2]

theorem Tight.mono {ε ε' : ℝ} (h : Tight f ε X) (hε : ε ≤ ε') : Tight f ε' X :=
  fun l r hlr => (h l r hlr).trans hε

/-- **One of the two counts in a window.** -/
theorem window_one (hf : Density f) (hD : IsDomain f D) (hcv : Curved f a b) (ha : a < u)
    (huw : u < w) (hb : w < b) {count : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hW : IsWin win)
    (hmid : ∀ (n : ℕ) (X : Fin n → ℝ) (s : List Knot) (τ₁ τ₂ : ℝ), 0 < n → Function.Injective X →
      a < τ₁ → τ₁ < τ₂ → τ₂ < b → Gap.IsBest f D X s → (Gap.cells n s).length = count n X →
      (τ₁, below X τ₁) ∈ s → (τ₂, below X τ₂) ∈ s →
        |(inside (Icc τ₁ τ₂) s : ℝ) - win f n τ₁ τ₂ (draw n X)| ≤ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Close f D count (Icc u w) δ n fun X => win f n u w (draw n X) := by
  have wd {p q : ℝ} (h1 : a < p) (h2 : p < q) (h3 : q < b) : IsWindow f p q := by
    refine ⟨h2, min (p - a) (b - q), lt_min (by linarith) (by linarith), ?_⟩
    have : Ioo (p - min (p - a) (b - q)) (q + min (p - a) (b - q)) ⊆ Ioo a b :=
      Ioo_subset_Ioo (by linarith [min_le_left (p - a) (b - q)])
        (by linarith [min_le_right (p - a) (b - q)])
    exact ⟨(hcv.smooth.mono this).of_le (by norm_num), fun y hy => ⟨hcv.pos y (this hy), hcv.slope y (this hy)⟩⟩
  set lo := (a + u) / 2 with hlo
  set hi := (w + b) / 2 with hhi
  have hwin : IsWindow f lo hi := wd (by linarith) (by linarith) (by linarith)
  have hsub : Icc lo hi ⊆ Ioo a b := Icc_subset_Ioo (by linarith) (by linarith)
  have hDsub : Icc lo hi ⊆ D := fun y hy => hD.mem (hcv.pos y (hsub hy)).ne'
  obtain ⟨F, hF, hfF⟩ := hwin.exists_cont
  obtain ⟨g, t, σ, hg, -, -, -, hsc, -⟩ := Normal.exists_unit hf hwin
  obtain ⟨d₁, ε₁, hd₁, hε₁, s₁, H₁⟩ := cut_near hf hD hcv (x := u) ⟨ha, huw.trans hb⟩
    (Ioo_mem_nhds (show lo < u by linarith) (show u < hi by linarith))
  obtain ⟨d₂, ε₂, hd₂, hε₂, s₂, H₂⟩ := cut_near hf hD hcv (x := w) ⟨ha.trans huw, hb⟩
    (Ioo_mem_nhds (show lo < w by linarith) (show w < hi by linarith))
  have q1 := (s₁ (left_mem_Icc.2 (by linarith))).1.1
  have q2 := (s₁ (right_mem_Icc.2 (by linarith))).1.2
  have q3 := (s₂ (left_mem_Icc.2 (by linarith))).1.1
  have q4 := (s₂ (right_mem_Icc.2 (by linarith))).1.2
  obtain ⟨C₁, c₁, hC₁, hc₁, hT⟩ := tight_likely hf (lt_min hε₁ hε₂)
  obtain ⟨b₀, C, c, hb₀, hC, hc, hrow⟩ := row_cuts hf hwin hDsub
  obtain ⟨b₁, M, hb₁, hM, hsh⟩ := short_count hf hwin
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/24 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  set κ := min (min (d₁ / 8) (d₂ / 8)) (min ((u - lo) / 3) (min ((hi - w) / 3) ((w - u) / 6))) with hκ
  have hκ0 : 0 < κ := by
    refine lt_min (lt_min (by positivity) (by positivity)) (lt_min ?_ (lt_min ?_ ?_)) <;> linarith
  filter_upwards [hrow, hsh, eventually_gt_atTop 0,
    hy.eventually (rates (A := 144 * M) hC₁ hC hc₁ hc hδ), hy.eventually_ge_atTop 1,
    hy.eventually_ge_atTop (1 / κ),
    hy.eventually_ge_atTop b₀, hy.eventually_ge_atTop b₁] with n hrow hsh hn hrate y1 yκ yb₀ yb₁
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set y := (n : ℝ) ^ (1/24 : ℝ) with hydef
  have y0 : 0 < y := by linarith
  have pw (k : ℕ) : y ^ k = (n : ℝ) ^ ((k : ℝ) / 24) := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; ring_nf
  have e24 : y ^ 24 = n := by rw [pw]; norm_num
  have e8 : (n : ℝ) ^ (1/3 : ℝ) = y ^ 8 := by rw [pw]; norm_num
  have e16 : (n : ℝ) ^ (2/3 : ℝ) = y ^ 16 := by rw [pw]; norm_num
  have e12 : √(n : ℝ) = y ^ 12 := by rw [pw, Real.sqrt_eq_rpow]; norm_num
  set ℓ := (y ^ 6)⁻¹ with hℓ
  have ℓ0 : 0 < ℓ := by positivity
  have ℓκ : ℓ ≤ κ := by
    have h1 : 1 / κ ≤ y ^ 6 := yκ.trans (le_self_pow₀ y1 (by norm_num))
    rw [hℓ, inv_le_comm₀ (by positivity) hκ0, ← one_div]; exact h1
  have l1 : 8 * ℓ ≤ d₁ := by
    linarith [ℓκ.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have l2 : 8 * ℓ ≤ d₂ := by
    linarith [ℓκ.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have l3 : 3 * ℓ ≤ u - lo := by
    linarith [ℓκ.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have l4 : 3 * ℓ ≤ hi - w := by
    linarith [ℓκ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
  have l5 : 6 * ℓ ≤ w - u := by
    linarith [ℓκ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))]
  have e2 : y ^ 8 * ℓ = y ^ 2 := by rw [hℓ]; field_simp
  have e10 : y ^ 16 * ℓ = y ^ 10 := by rw [hℓ]; field_simp
  have y2 : y ≤ y ^ 2 := le_self_pow₀ y1 (by norm_num)
  have := hf.prob
  have hprob : IsProbabilityMeasure (samples f n) := hf.prob_samples n
  -- cuts
  have cut (p : ℝ) (h1 : lo ≤ p) (h2 : p + ℓ ≤ hi) :
      (samples f n).real {X | ¬ ∃ τ, Gap.Cuts f D X lo hi p (p + ℓ) τ ∧
        Adds f n (draw n X) lo hi p (p + ℓ) τ} ≤ C * y ^ 12 * Real.exp (-(c * y)) := by
    have h3 := hrow p (p + ℓ) h1 h2 (by rw [e8, add_sub_cancel_left, e2]; linarith)
    rwa [e8, add_sub_cancel_left, e2, Real.sqrt_sq y0.le, e12] at h3
  -- short counts
  have cnt (x z : ℝ) (h1 : lo ≤ x) (h2 : z ≤ hi) (h3 : ℓ ≤ z - x) (h4 : z - x ≤ 6 * ℓ) :
      MemLp (fun X => winHi f n x z (draw n X)) 2 (samples f n) ∧
        ∫ X, winHi f n x z (draw n X) ^ 2 ∂samples f n ≤ 36 * M * y ^ 20 := by
    have h5 : y ^ 8 * ℓ ≤ y ^ 8 * (z - x) := by gcongr
    obtain ⟨h6, h7⟩ := hsh x z h1 h2 (by rw [e8]; linarith)
    refine ⟨h6, h7.trans ?_⟩
    rw [e16]
    calc M * (y ^ 16 * (z - x)) ^ 2 ≤ M * (y ^ 16 * (6 * ℓ)) ^ 2 := by
          have : 0 ≤ z - x := by linarith
          gcongr
      _ = 36 * M * (y ^ 16 * ℓ) ^ 2 := by ring
      _ = _ := by rw [e10]; ring
  set μ := samples f n
  set B₀ : Set (Fin n → ℝ) := {X | ¬ Tight f (min ε₁ ε₂) X}
  set A : ℝ → Set (Fin n → ℝ) := fun p => {X | ¬ ∃ τ, Gap.Cuts f D X lo hi p (p + ℓ) τ ∧
    Adds f n (draw n X) lo hi p (p + ℓ) τ} with hA
  set Bad := B₀ ∪ (A (u - 2 * ℓ) ∪ (A (u + ℓ) ∪ (A (w - 2 * ℓ) ∪ A (w + ℓ)))) with hBad
  set B := toMeasurable μ Bad with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBr : μ.real B ≤ C₁ * Real.exp (-(c₁ * y ^ 24)) + 4 * (C * y ^ 12 * Real.exp (-(c * y))) := by
    have h0 : μ.real B = μ.real Bad := by
      rw [measureReal_def, measureReal_def, hB, measure_toMeasurable]
    have h1 := hT n hn
    rw [← e24] at h1
    have a1 := cut (u - 2 * ℓ) (by linarith) (by linarith)
    have a2 := cut (u + ℓ) (by linarith) (by linarith)
    have a3 := cut (w - 2 * ℓ) (by linarith) (by linarith)
    have a4 := cut (w + ℓ) (by linarith) (by linarith)
    have u1 := measureReal_union_le (μ := μ) B₀
      (A (u - 2 * ℓ) ∪ (A (u + ℓ) ∪ (A (w - 2 * ℓ) ∪ A (w + ℓ))))
    have u2 := measureReal_union_le (μ := μ) (A (u - 2 * ℓ)) (A (u + ℓ) ∪ (A (w - 2 * ℓ) ∪ A (w + ℓ)))
    have u3 := measureReal_union_le (μ := μ) (A (u + ℓ)) (A (w - 2 * ℓ) ∪ A (w + ℓ))
    have u4 := measureReal_union_le (μ := μ) (A (w - 2 * ℓ)) (A (w + ℓ))
    rw [h0]
    linarith
  obtain ⟨hE, hE2⟩ := error_sq (cnt (u - 3 * ℓ) (u + 3 * ℓ) (by linarith) (by linarith) (by linarith)
      (by linarith)) (cnt (w - 3 * ℓ) (w + 3 * ℓ) (by linarith) (by linarith) (by linarith)
      (by linarith)) (cnt u (u + 3 * ℓ) (by linarith) (by linarith) (by linarith) (by linarith))
    (cnt (w - 3 * ℓ) w (by linarith) (by linarith) (by linarith) (by linarith)) hBm
  refine ⟨_, hE, hE2.trans ?_, ?_⟩
  · calc _ ≤ 6 * (4 + 4 * (36 * M * y ^ 20) + n ^ 2 * (C₁ * Real.exp (-(c₁ * y ^ 24)) +
          4 * (C * y ^ 12 * Real.exp (-(c * y))))) := by gcongr
      _ = 6 * (4 + 144 * M * y ^ 20 + y ^ 48 * (C₁ * Real.exp (-(c₁ * y ^ 24)) +
          4 * (C * y ^ 12 * Real.exp (-(c * y))))) := by rw [← e24]; ring
      _ ≤ δ * y ^ 24 := hrate
      _ = _ := by rw [e24]
  · filter_upwards [ae_injective f n, Gap.common_knots hf hD.interval n] with X hX hC s hs hcs
    have hHi : IsWin winHi := Or.inr rfl
    have pos := fun a b => win_nonneg hHi f n a b (draw n X)
    by_cases hXB : X ∈ B
    · rw [indicator_of_mem hXB]
      have h1 : (inside (Icc u w) s : ℝ) ≤ n := by
        have := best_length (hs.mem_best hf)
        exact_mod_cast (inside_mono (subset_univ _) s).trans ((cells_length n s).1.trans this)
      have h2 : win f n u w (draw n X) ≤ n := ((wd ha huw hb).facts hW).le n hn (draw n X)
      have h3 := win_nonneg hW f n u w (draw n X)
      have h4 : (0 : ℝ) ≤ inside (Icc u w) s := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith [pos (u - 3 * ℓ) (u + 3 * ℓ), pos (w - 3 * ℓ) (w + 3 * ℓ),
        pos u (u + 3 * ℓ), pos (w - 3 * ℓ) w]
    · rw [indicator_of_notMem hXB, add_zero]
      have h1 : X ∉ Bad := fun h => hXB (subset_toMeasurable _ _ h)
      simp only [hBad, hA, B₀, mem_union, mem_ofPred_eq, not_or, not_not] at h1
      obtain ⟨hT, ⟨τ₀, r₀, a₀⟩, ⟨τ₁, r₁, a₁⟩, ⟨τ₂, r₂, a₂⟩, ⟨τ₃, r₃, a₃⟩⟩ := h1
      have v0 : u - 2 * ℓ + ℓ = u - ℓ := by ring
      have v1 : u + ℓ + ℓ = u + 2 * ℓ := by ring
      have v2 : w - 2 * ℓ + ℓ = w - ℓ := by ring
      have v3 : w + ℓ + ℓ = w + 2 * ℓ := by ring
      rw [v0] at r₀ a₀
      rw [v1] at r₁ a₁
      rw [v2] at r₂ a₂
      rw [v3] at r₃ a₃
      have k1 := H₁ n X hn hX hC (hT.mono (min_le_left _ _))
      have k2 := H₂ n X hn hX hC (hT.mono (min_le_right _ _))
      have z₀ := k1 _ (cuts_mono r₀ q1.le q2.le (by linarith) (by linarith)) s hs
      have z₁ := k1 _ (cuts_mono r₁ q1.le q2.le (by linarith) (by linarith)) s hs
      have z₂ := k2 _ (cuts_mono r₂ q3.le q4.le (by linarith) (by linarith)) s hs
      have z₃ := k2 _ (cuts_mono r₃ q3.le q4.le (by linarith) (by linarith)) s hs
      exact window_sample hF hfF hDsub hn hX (counted hsc hg hn _) hW hs (by linarith) (by linarith)
        (by linarith) r₀.1 r₁.1 r₂.1 r₃.1 a₀ a₁ a₂ a₃ z₀ z₁ z₂ z₃
        (hmid n X s τ₁ τ₂ hn hX (by linarith [r₁.1.1]) (by linarith [r₁.1.2, r₂.1.1])
          (by linarith [r₂.1.2]) hs hcs z₁ z₂)

/-- A continuous function that is `f` on a compact part of a curved piece. -/
theorem curved_exists_cont (h : Curved f a b) (h1 : a < τ₁) (h2 : τ₁ < τ₂) (h3 : τ₂ < b) :
    ∃ F, Continuous F ∧ ∀ x ∈ Icc τ₁ τ₂, f x = F x := by
  have h4 : ContinuousOn f (Icc τ₁ τ₂) := h.smooth.continuousOn.mono (Icc_subset_Ioo h1 h3)
  exact ⟨IccExtend h2.le (domRestrict (Icc τ₁ τ₂) f),
    (continuousOn_iff_continuous_domRestrict.mp h4).Icc_extend', fun x hx => by
      rw [IccExtend_of_mem h2.le _ hx]; rfl⟩

/-- **The interface for windows holds.** -/
theorem windowClose : WindowClose := by
  intro f D hf hD a b u w hcv ha huw hb δ hδ
  have sub {τ₁ τ₂ : ℝ} (h1 : a < τ₁) (h3 : τ₂ < b) : Icc τ₁ τ₂ ⊆ D := fun y hy =>
    hD.mem (hcv.pos y (Icc_subset_Ioo h1 h3 hy)).ne'
  refine (window_one hf hD hcv ha huw hb (Or.inl rfl) (fun n X s τ₁ τ₂ hn hX h1 h2 h3 hs hc k1 k2 => ?_)
    hδ).and (window_one hf hD hcv ha huw hb (Or.inr rfl)
      (fun n X s τ₁ τ₂ hn hX h1 h2 h3 hs hc k1 k2 => ?_) hδ)
  · obtain ⟨F, hF, hfF⟩ := curved_exists_cont hcv h1 h2 h3
    exact least_part hF hfF (sub h1 h3) hn hX hf h2 hs hc k1 k2
  · obtain ⟨F, hF, hfF⟩ := curved_exists_cont hcv h1 h2 h3
    exact greatest_part hF hfF (sub h1 h3) hn hX hf h2 hs hc k1 k2

/-! ### What is left -/

/-- **`RestSmall`** from the arms and the comparison on flat intervals. -/
theorem restSmall_of_arms (hA : ArmSmall) (hF : FlatCompare) : RestSmall :=
  restSmall_of_parts hA windowClose (flatClose_of_compare hF)

/-- **The normal limit** from the arms and the comparison on flat intervals. -/
theorem normalLimit_of_arms_flat (hA : ArmSmall) (hF : FlatCompare) : NormalLimit :=
  normalLimit_of_rest (restSmall_of_arms hA hF)

end TameBins.Rest

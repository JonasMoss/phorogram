module

public import VarLower.Twin
public import VarLower.Edge
import Mathlib.Tactic

/-!
# Resampling one window

Let `[u,w]` be a compact window of a density `f` on which nothing else is assumed. If two typical
samples agree outside of `[u,w)`, then the numbers of bins of their best histograms differ by the
difference of the counts of the problem on `[u,w)`, up to `ε √n` (`twin_likely`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Rest
open TameBins.Gap (IsCore IsBest Cuts Common cells)
open OracleCount (Batch draw countIn)
open OracleCount.CLT
open OracleCount.LineCount (LWHP)
open FreeCuts (Knot below upto)

variable {n : ℕ} {X X' : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ}
  {a b lo hi u w x ε : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- Smaller windows are windows. -/
theorem window_mono (h : IsWindow f lo hi) (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi) :
    IsWindow f a b := by
  obtain ⟨ρ, hρ, h4, h5⟩ := h.room
  have hs : Ioo (a - ρ) (b + ρ) ⊆ Ioo (lo - ρ) (hi + ρ) := Ioo_subset_Ioo (by linarith) (by linarith)
  exact ⟨h2, ρ, hρ, h4.mono hs, fun x hx => h5 x (hs hx)⟩

theorem window_wide (h : IsWindow f u w) : ∃ lo hi, lo < u ∧ w < hi ∧ IsWindow f lo hi := by
  obtain ⟨ρ, hρ, h4, h5⟩ := h.room
  have hs : Ioo (u - ρ / 2 - ρ / 2) (w + ρ / 2 + ρ / 2) ⊆ Ioo (u - ρ) (w + ρ) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  exact ⟨u - ρ / 2, w + ρ / 2, by linarith, by linarith, by linarith [h.lt], ρ / 2, by positivity,
    h4.mono hs, fun x hx => h5 x (hs hx)⟩

/-- Each window contains an interval on which `f` is convex or concave. -/
theorem exists_curved (h : IsWindow f lo hi) : ∃ a b, lo ≤ a ∧ a < b ∧ b ≤ hi ∧ Curved f a b := by
  obtain ⟨ρ, hρ, h4, h5⟩ := h.room
  have hs : Ioo lo hi ⊆ Ioo (lo - ρ) (hi + ρ) := Ioo_subset_Ioo (by linarith) (by linarith)
  have h6 : ContDiffOn ℝ 2 f (Ioo lo hi) := h4.mono hs
  have d1 : DifferentiableOn ℝ f (Ioo lo hi) := h6.differentiableOn (by norm_num)
  have s1 : ContDiffOn ℝ 1 (deriv f) (Ioo lo hi) := h6.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have d2 : DifferentiableOn ℝ (deriv f) (Ioo lo hi) := s1.differentiableOn (by norm_num)
  have c2 : ContinuousOn (deriv (deriv f)) (Ioo lo hi) :=
    s1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have mk {a b : ℝ} (h1 : lo ≤ a) (h3 : b ≤ hi) (hc : ConvexOn ℝ (Ioo a b) f ∨
      ConcaveOn ℝ (Ioo a b) f) : Curved f a b := by
    have hs' : Ioo a b ⊆ Ioo lo hi := Ioo_subset_Ioo h1 h3
    exact ⟨fun x hx => (h5 x (hs (hs' hx))).1, h6.mono hs', fun x hx => (h5 x (hs (hs' hx))).2, hc⟩
  by_cases h0 : ∃ x ∈ Ioo lo hi, 0 < deriv (deriv f) x
  · obtain ⟨x, hx, hp⟩ := h0
    have hn : ∀ᶠ y in 𝓝 x, y ∈ Ioo lo hi ∧ 0 < deriv (deriv f) y :=
      (isOpen_Ioo.mem_nhds hx |> fun k => (show ∀ᶠ y in 𝓝 x, y ∈ Ioo lo hi from k)).and
        ((c2.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually (lt_mem_nhds hp))
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hn
    have hs' : Ioo a b ⊆ Ioo lo hi := fun y hy => (hsub hy).1
    have hlt := hab.1.trans hab.2
    have h7 := (Ioo_subset_Ioo_iff hlt).1 hs'
    refine ⟨a, b, h7.1, hlt, h7.2, mk h7.1 h7.2 (.inl ?_)⟩
    exact convexOn_of_deriv2_nonneg' (convex_Ioo a b) (d1.mono hs') (d2.mono hs')
      fun y hy => (hsub hy).2.le
  · push Not at h0
    exact ⟨lo, hi, le_rfl, h.lt, le_rfl, mk le_rfl le_rfl
      (.inr (concaveOn_of_deriv2_nonpos' (convex_Ioo lo hi) d1 d2 h0))⟩

open Classical in
/-- A set that does not meet the window has as many observations in both samples. -/
theorem Twin.countIn (h : Twin u w X X') {S : Set ℝ} (hS : Disjoint S (Ico u w)) :
    countIn S (draw n X) = countIn S (draw n X') := by
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if X i ∈ S then 1 else 0) = if X' i ∈ S then 1 else 0
  rcases h i with e | ⟨h1, h2⟩
  · rw [e]
  · rw [ite_eq_right fun k => disjoint_left.1 hS k h1, ite_eq_right fun k => disjoint_left.1 hS k h2]

/-- The counts of a problem away from the window agree. -/
theorem Twin.win_eq (h : Twin u w X X') (hw : IsWindow f lo hi) (hW : IsWin win) (hn : 0 < n)
    (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi) (h4 : Disjoint (Ico a b) (Ico u w)) :
    win f n a b (draw n X) = win f n a b (draw n X') :=
  (field_congr (((window_mono hw h1 h2 h3).facts hW).meas n hn) fun _ _ hS =>
    (h.countIn (h4.mono_left hS)).symm).symm

theorem tight_lwhp (hf : Density f) (hε : 0 < ε) : LWHP f fun _ X => Tight f ε X := by
  obtain ⟨C, c, hC, hc, h⟩ := tight_likely hf hε
  have h1 : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h2 := ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C)
  rw [mul_zero, ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := hf.prob_samples n
  change samples f n _ ≤ _
  rw [← ofReal_measureReal (μ := samples f n)]
  exact ENNReal.ofReal_le_ofReal (h n hn)

/-- **A place with a cut**: in each window all best histograms of a typical sample have a knot, and
the event depends on the data near the knot only. -/
theorem exists_place (hf : Density f) (hD : IsDomain f D) (h : IsWindow f lo hi) :
    ∃ l r p q : ℝ, lo < l ∧ l < p ∧ p < q ∧ q < r ∧ r < hi ∧
      (LWHP f fun _ X => ∃ τ, Cuts f D X l r p q τ) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (X : Fin n → ℝ), 0 < n → Function.Injective X → Common f D X → Tight f ε X →
        ∀ τ, Cuts f D X l r p q τ → ∀ s, IsBest f D X s → (τ, below X τ) ∈ s := by
  obtain ⟨a, b, h1, h2, h3, hc⟩ := exists_curved h
  have hx : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨δ, ε, hδ, hε, hs, H⟩ := cut_near hf hD hc hx (Ioo_mem_nhds hx.1 hx.2)
  set x := (a + b) / 2
  have m1 := (hs (left_mem_Icc.2 (by linarith : x - δ ≤ x + δ))).1
  have m2 := (hs (right_mem_Icc.2 (by linarith : x - δ ≤ x + δ))).1
  have hw := window_mono h (a := x - δ) (b := x + δ) (by linarith [m1.1]) (by linarith)
    (by linarith [m2.2])
  refine ⟨x - δ, x + δ, x - δ / 4, x + δ / 4, by linarith [m1.1], by linarith, by linarith,
    by linarith, by linarith [m2.2], ?_, ε, hε, H⟩
  exact Gap.cuts_likely hf hw (by linarith) (by linarith) (by linarith) fun y hy =>
    hD.mem (hc.pos y (hs hy).2).ne'

/-- **Resampling one window.** -/
theorem twin_likely (hf : Density f) (hD : IsDomain f D) (h : IsWindow f u w) (hε : 0 < ε) :
    ∃ G : ∀ n : ℕ, (Fin n → ℝ) → Prop, LWHP f G ∧ ∀ᶠ n : ℕ in atTop, ∀ X X' : Fin n → ℝ,
      Twin u w X X' → G n X → G n X' →
        |((least f D X : ℝ) - winLo f n u w (draw n X)) -
          (least f D X' - winLo f n u w (draw n X'))| ≤ ε * √n ∧
        |((greatest f D X : ℝ) - winHi f n u w (draw n X)) -
          (greatest f D X' - winHi f n u w (draw n X'))| ≤ ε * √n := by
  obtain ⟨lo, hi, hlo, hhi, hw⟩ := window_wide h
  have huw := h.lt
  obtain ⟨l, r, p, q, l1, l2, l3, l4, l5, L1, ε₁, hε₁, H₁⟩ :=
    exists_place hf hD (window_mono hw le_rfl hlo (by linarith))
  obtain ⟨l', r', p', q', r1, r2, r3, r4, r5, L2, ε₂, hε₂, H₂⟩ :=
    exists_place hf hD (window_mono hw (by linarith) hhi le_rfl)
  obtain ⟨F, hF, hfF⟩ := hw.exists_cont
  have hpos : ∀ y ∈ Icc lo hi, f y ≠ 0 := fun y hy => by
    obtain ⟨ρ, hρ, -, h5⟩ := hw.room
    exact (h5 y ⟨by linarith [hy.1], by linarith [hy.2]⟩).1.ne'
  have hDs : Icc lo hi ⊆ D := fun y hy => hD.mem (hpos y hy)
  set η := ε / 5 with hη
  have hη0 : 0 < η := by positivity
  have S1 := split_likely (x := u) hf hw hDs (a₀ := q) (b₀ := w) (by linarith) (by linarith)
    huw hhi.le hη0
  have S2 := split_likely (x := w) hf hw hDs (a₀ := u) (b₀ := p') hlo.le huw (by linarith)
    (by linarith) hη0
  have T := tight_lwhp hf (lt_min hε₁ hε₂)
  have A := LWHP.of_ae (f := f) (P := fun n X => Function.Injective X ∧ Common f D X ∧
      (0 < n → (∃ s, IsBest f D X s ∧ (cells n s).length = least f D X) ∧
        ∃ s, IsBest f D X s ∧ (cells n s).length = greatest f D X)) fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ((ae_injective f 0).and (Gap.common_knots hf hD.interval 0)).mono
        fun X hX => ⟨hX.1, hX.2, fun h => absurd h (lt_irrefl 0)⟩
    · exact ((ae_injective f n).and ((Gap.common_knots hf hD.interval n).and
        (exists_cores hf hD hn))).mono fun X hX => ⟨hX.1, hX.2.1, fun _ => hX.2.2⟩
  refine ⟨_, ((L1.and L2).and (S1.and S2)).and (T.and A), ?_⟩
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hsq.eventually_ge_atTop (8 / η)] with n hn hbig
  rintro X X' ht ⟨⟨⟨⟨τ, c1⟩, τ', c2⟩, s1, s2⟩, t, i1, i2, i3⟩ ⟨⟨-, s1', s2'⟩, t', i1', i2', i3'⟩
  have hbig' : 8 ≤ η * √n := by rwa [div_le_iff₀' hη0] at hbig
  have c1' := ht.cuts (fun t ht => .inl (by linarith [ht.2])) c1
  have c2' := ht.cuts (fun t ht => .inr (by linarith [ht.1])) c2
  have k1 := c1.1
  have k2 := c2.1
  have a1 : lo ≤ τ := by linarith [k1.1]
  have a2 : τ < u := by linarith [k1.2]
  have a3 : w < τ' := by linarith [k2.1]
  have a4 : τ' ≤ hi := by linarith [k2.2]
  have Tm {Y : Fin n → ℝ} (h : Tight f (min ε₁ ε₂) Y) {e : ℝ} (he : min ε₁ ε₂ ≤ e) : Tight f e Y :=
    fun l r hlr => (h l r hlr).trans he
  have sh : Shared f D X τ τ' := ⟨i1, fun s hs => ⟨H₁ n X hn i1 i2 (Tm t (min_le_left _ _)) τ c1 s hs,
    H₂ n X hn i1 i2 (Tm t (min_le_right _ _)) τ' c2 s hs⟩, (i3 hn).1, (i3 hn).2⟩
  have sh' : Shared f D X' τ τ' :=
    ⟨i1', fun s hs => ⟨H₁ n X' hn i1' i2' (Tm t' (min_le_left _ _)) τ c1' s hs,
      H₂ n X' hn i1' i2' (Tm t' (min_le_right _ _)) τ' c2' s hs⟩, (i3' hn).1, (i3' hn).2⟩
  have hab : τ < τ' := by linarith
  have he : ∀ x ∈ Icc τ τ', f x = F x := fun x hx => hfF x ⟨a1.trans hx.1, hx.2.trans a4⟩
  have hI : Icc τ τ' ⊆ D := (Icc_subset_Icc a1 a4).trans hDs
  -- the counts between the shared knots
  have key {win} (hW : IsWin win) : |(win f n τ τ' (draw n X) - win f n u w (draw n X)) -
      (win f n τ τ' (draw n X') - win f n u w (draw n X'))| ≤ 4 * (η * √n) := by
    have e1 := ht.win_eq hw hW hn a1 a2 (by linarith) (by
      rw [Ico_disjoint_Ico]; exact (min_le_left _ _).trans (le_max_right _ _))
    have e2 := ht.win_eq hw hW hn (a := w) (b := τ') (by linarith) a3 a4 (by
      rw [Ico_disjoint_Ico]; exact (min_le_right _ _).trans (le_max_left _ _))
    have q1 := abs_le.1 (s1 win hW τ τ' a1 k1.2.le a3.le a4)
    have q2 := abs_le.1 (s2 win hW u τ' hlo.le le_rfl k2.1.le a4)
    have q3 := abs_le.1 (s1' win hW τ τ' a1 k1.2.le a3.le a4)
    have q4 := abs_le.1 (s2' win hW u τ' hlo.le le_rfl k2.1.le a4)
    rw [abs_le]
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
  have e5 : 5 * (η * √(n:ℝ)) = ε * √n := by rw [hη]; ring
  constructor
  · have m1 := ht.least_le hf hF he hI hn a2 a3.le hab sh sh'
    have m2 := ht.symm.least_le hf hF he hI hn a2 a3.le hab sh' sh
    have m3 := abs_le.1 (key (Or.inl rfl))
    rw [abs_le]
    constructor <;> linarith [m3.1, m3.2]
  · have m1 := ht.le_greatest hf hF he hI hn a2 a3.le hab sh sh'
    have m2 := ht.symm.le_greatest hf hF he hI hn a2 a3.le hab sh' sh
    have m3 := abs_le.1 (key (Or.inr rfl))
    rw [abs_le]
    constructor <;> linarith [m3.1, m3.2]

end VarLower

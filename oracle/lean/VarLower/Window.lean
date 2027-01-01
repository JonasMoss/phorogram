module

public import VarLower.Twin
public import VarLower.Edge
public import VarLower.CutIn
public import VarLower.Few
import Mathlib.Tactic

/-!
# Resampling one window

Let `[u,w]` be a compact window of a density `f` on which nothing else is assumed. If two typical
samples agree outside of `[u,w)`, then the extreme numbers of bins of their best histograms differ by
the difference of the counts of the problem on `[u,w)`, up to `ε √n` (`twin_likely`).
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
open FreeCuts (Knot below upto bins)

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

/-- What is used of a sample near the point `x`. -/
structure Fine (f : ℝ → ℝ) (D : Set ℝ) (κ x e : ℝ) (X : Fin n → ℝ) : Prop where
  tight : Tight f (κ * (ell n / 32) ^ 2) X
  few : ∀ s, IsBest f D X s → (inside (Icc (x - ell n) (x + ell n)) s : ℝ) ≤ e

/-- **A place with a cut**: typical samples have a cut near the middle of a window, and they are
fine there. -/
theorem exists_place (hf : Density f) (hw : IsWindow f lo hi) (hD : Icc lo hi ⊆ D) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ Slant f κ lo hi ∧ LWHP f fun n X =>
      (∃ τ, Cuts f D X lo hi ((lo + hi) / 2 - ell n / 4) ((lo + hi) / 2 + ell n / 4) τ) ∧
        Fine f D κ ((lo + hi) / 2) (ε * √n) X := by
  obtain ⟨κ, S, hκ, -, h1, -⟩ := window_slope hw
  have hlt := hw.lt
  refine ⟨κ, hκ, h1, LWHP.and ?_ ?_⟩
  · obtain ⟨b, C, c, hb, hC, hc, h⟩ := row_cuts hf hw hD
    have lim : Tendsto (fun n : ℕ => C * (tick n ^ 12 * Real.exp (-(c / 2 * tick n)))) atTop
        (𝓝 0) := by
      have k := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 12 (c / 2) (by positivity)).comp
        tick_top).const_mul C
      rw [mul_zero] at k
      refine k.congr fun n => ?_
      have e1 : tick n ^ (12 : ℝ) = tick n ^ 12 := by exact_mod_cast Real.rpow_natCast (tick n) 12
      simp only [Function.comp, e1, neg_mul]
    refine lwhp_of_le hf lim ?_
    filter_upwards [h, eventually_gt_atTop 0, tick_top.eventually_ge_atTop 1,
      tick_top.eventually_ge_atTop (2 * b),
      ell_lim.eventually_le_const (show 0 < hi - lo by linarith)] with n h hn hy yb hs
    have hℓ := ell_pos hn
    have := hf.prob_samples n
    set y := tick n with hydef
    have y0 : 0 < y := by linarith
    have y3 : y ≤ y ^ 3 := le_self_pow₀ hy (by norm_num)
    have e : (n : ℝ) ^ (1/3 : ℝ) * ((lo + hi) / 2 + ell n / 4 - ((lo + hi) / 2 - ell n / 4)) =
        y ^ 3 / 2 := by
      rw [tick_third, ell, ← hydef]; field_simp; ring
    have k := h ((lo + hi) / 2 - ell n / 4) ((lo + hi) / 2 + ell n / 4) (by linarith) (by linarith)
      (by rw [e]; linarith)
    rw [e, tick_sqrt, ← hydef] at k
    have k2 : y / 2 ≤ √(y ^ 3 / 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ hy (by norm_num)
      have := sq_nonneg y
      rw [div_pow]; linarith
    have hsub : {X : Fin n → ℝ | ¬ ∃ τ, Cuts f D X lo hi ((lo + hi) / 2 - ell n / 4)
        ((lo + hi) / 2 + ell n / 4) τ} ⊆ {X | ¬ ∃ τ, Cuts f D X lo hi ((lo + hi) / 2 - ell n / 4)
          ((lo + hi) / 2 + ell n / 4) τ ∧ Adds f n (draw n X) lo hi ((lo + hi) / 2 - ell n / 4)
            ((lo + hi) / 2 + ell n / 4) τ} := fun X hX hX' => hX (hX'.imp fun _ h => h.1)
    refine (measureReal_mono hsub).trans (k.trans ?_)
    · rw [mul_assoc]
      have : Real.exp (-(c * √(y ^ 3 / 2))) ≤ Real.exp (-(c / 2 * y)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        calc c / 2 * y = c * (y / 2) := by ring
          _ ≤ _ := by gcongr
      gcongr
  · have t := tight_small hf (c := κ / 1024) (by positivity)
    have g := few_near (x := (lo + hi) / 2) hf hw hD ⟨by linarith, by linarith⟩ hε
    refine (t.and g).transfer (.of_forall fun n X hX => ⟨?_, hX.2⟩)
    have : κ * (ell n / 32) ^ 2 = κ / 1024 * ell n ^ 2 := by ring
    rw [this]; exact hX.1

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
  have hpos : ∀ y ∈ Icc lo hi, f y ≠ 0 := fun y hy => by
    obtain ⟨ρ, hρ, -, h5⟩ := hw.room
    exact (h5 y ⟨by linarith [hy.1], by linarith [hy.2]⟩).1.ne'
  have hDs : Icc lo hi ⊆ D := fun y hy => hD.mem (hpos y hy)
  obtain ⟨F, hF, hfF⟩ := hw.exists_cont
  set η := ε / 10 with hη
  have hη0 : 0 < η := by positivity
  -- a window on each side
  set r := (lo + u) / 2 with hr
  set l' := (w + hi) / 2 with hl'
  have sub₁ : Icc lo r ⊆ Icc lo hi := Icc_subset_Icc le_rfl (by linarith)
  have sub₂ : Icc l' hi ⊆ Icc lo hi := Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨κ₁, hκ₁, H₁, L1⟩ := exists_place hf (window_mono hw le_rfl (show lo < r by linarith)
    (by linarith)) (sub₁.trans hDs) hη0
  obtain ⟨κ₂, hκ₂, H₂, L2⟩ := exists_place hf (window_mono hw (by linarith)
    (show l' < hi by linarith) le_rfl) (sub₂.trans hDs) hη0
  set x₁ := (lo + r) / 2 with hx₁
  set x₂ := (l' + hi) / 2 with hx₂
  have S1 := split_likely (x := u) hf hw hDs (a₀ := r) (b₀ := w) (by linarith) (by linarith)
    huw hhi.le hη0
  have S2 := split_likely (x := w) hf hw hDs (a₀ := u) (b₀ := l') hlo.le huw (by linarith)
    (by linarith) hη0
  have A := LWHP.of_ae (f := f) (P := fun n X => Function.Injective X ∧
      (0 < n → (∃ s, IsBest f D X s ∧ (cells n s).length = least f D X) ∧
        ∃ s, IsBest f D X s ∧ (cells n s).length = greatest f D X)) fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (ae_injective f 0).mono fun X hX => ⟨hX, fun h => absurd h (lt_irrefl 0)⟩
    · exact ((ae_injective f n).and (exists_cores hf hD hn)).mono fun X hX => ⟨hX.1, fun _ => hX.2⟩
  refine ⟨_, ((L1.and L2).and (S1.and S2)).and A, ?_⟩
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have small (b : ℝ) (hb : 0 < b) : ∀ᶠ n in atTop, ell n < b := ell_lim.eventually_lt_const hb
  filter_upwards [eventually_gt_atTop 0, hsq.eventually_ge_atTop (6 / η),
    small (x₁ - lo) (by linarith), small (hi - x₂) (by linarith)] with n hn hbig b1 b2
  have hℓ := ell_pos hn
  rintro X X' ht ⟨⟨⟨⟨⟨τ, c1⟩, g1⟩, ⟨τ', c2⟩, g2⟩, s1, s2⟩, i1, i3⟩
    ⟨⟨⟨⟨-, g1'⟩, -, g2'⟩, s1', s2'⟩, i1', i3'⟩
  have hbig' : 6 ≤ η * √n := by rwa [div_le_iff₀' hη0] at hbig
  have c1' := ht.cuts (fun t ht => .inl (by linarith [ht.2])) c1
  have c2' := ht.cuts (fun t ht => .inr (by linarith [ht.1])) c2
  have k1 := c1.1
  have k2 := c2.1
  have a1 : lo ≤ τ := by linarith [k1.1]
  have a2' : τ ≤ r := by linarith [k1.2]
  have a2 : τ < u := by linarith
  have a3' : l' ≤ τ' := by linarith [k2.1]
  have a3 : w < τ' := by linarith
  have a4 : τ' ≤ hi := by linarith [k2.2]
  -- a best histogram with both cuts
  have both {Y : Fin n → ℝ} (hY : Function.Injective Y) (g1 : Fine f D κ₁ x₁ (η * √n) Y)
      (g2 : Fine f D κ₂ x₂ (η * √n) Y)
      (c1 : Cuts f D Y lo r (x₁ - ell n / 4) (x₁ + ell n / 4) τ)
      (c2 : Cuts f D Y l' hi (x₂ - ell n / 4) (x₂ + ell n / 4) τ') {s : List Knot}
      (hs : IsBest f D Y s) : ∃ t, IsBest f D Y t ∧ (τ, below Y τ) ∈ t ∧ (τ', below Y τ') ∈ t ∧
        (bins t : ℝ) ≤ bins s + 2 * (η * √n) ∧ (bins s : ℝ) ≤ bins t + 2 * (η * √n) := by
    obtain ⟨t, t1, t2, -, t4, t5⟩ := with_cut hf hD.closed hn hY H₁ hκ₁ hℓ g1.tight
      (sub₁.trans hDs) (by linarith) (by linarith) g1.few c1 hs
    obtain ⟨t', r1, r2, r3, r4, r5⟩ := with_cut hf hD.closed hn hY H₂ hκ₂ hℓ g2.tight
      (sub₂.trans hDs) (by linarith) (by linarith) g2.few c2 t1
    exact ⟨t', r1, r3 _ t2 fun hm => by simp only at hm; linarith [hm.1], r2, by linarith,
      by linarith⟩
  have shared {Y : Fin n → ℝ} (hY : Function.Injective Y) (g1 : Fine f D κ₁ x₁ (η * √n) Y)
      (g2 : Fine f D κ₂ x₂ (η * √n) Y)
      (c1 : Cuts f D Y lo r (x₁ - ell n / 4) (x₁ + ell n / 4) τ)
      (c2 : Cuts f D Y l' hi (x₂ - ell n / 4) (x₂ + ell n / 4) τ')
      (i : (∃ s, IsBest f D Y s ∧ (cells n s).length = least f D Y) ∧
        ∃ s, IsBest f D Y s ∧ (cells n s).length = greatest f D Y) :
      Shared f D Y τ τ' (2 * (η * √n) + 2) := by
    obtain ⟨⟨s, hs, e⟩, s', hs', e'⟩ := i
    obtain ⟨t, t1, t2, t3, t4, -⟩ := both hY g1 g2 c1 c2 hs
    obtain ⟨t', r1, r2, r3, -, r4⟩ := both hY g1 g2 c1 c2 hs'
    have q := (cells_length n s).1
    have q' := (cells_length n s').2
    rw [inside_univ, e] at q
    rw [inside_univ, e'] at q'
    have q1 : (bins s : ℝ) ≤ least f D Y := by exact_mod_cast q
    have q2 : (greatest f D Y : ℝ) ≤ bins s' + 2 := by exact_mod_cast q'
    exact ⟨hY, ⟨t, t1, t2, t3, by linarith⟩, t', r1, r2, r3, by linarith⟩
  have sh := shared i1 g1 g2 c1 c2 (i3 hn)
  have sh' := shared i1' g1' g2' c1' c2' (i3' hn)
  have hab : τ < τ' := by linarith
  have he : ∀ x ∈ Icc τ τ', f x = F x := fun x hx => hfF x ⟨a1.trans hx.1, hx.2.trans a4⟩
  have hI : Icc τ τ' ⊆ D := (Icc_subset_Icc a1 a4).trans hDs
  -- the counts between the two knots
  have key {win} (hW : IsWin win) : |(win f n τ τ' (draw n X) - win f n u w (draw n X)) -
      (win f n τ τ' (draw n X') - win f n u w (draw n X'))| ≤ 4 * (η * √n) := by
    have e1 := ht.win_eq hw hW hn a1 a2 (by linarith) (by
      rw [Ico_disjoint_Ico]; exact (min_le_left _ _).trans (le_max_right _ _))
    have e2 := ht.win_eq hw hW hn (a := w) (b := τ') (by linarith) a3 a4 (by
      rw [Ico_disjoint_Ico]; exact (min_le_right _ _).trans (le_max_left _ _))
    have q1 := abs_le.1 (s1 win hW τ τ' a1 a2' a3.le a4)
    have q2 := abs_le.1 (s2 win hW u τ' hlo.le le_rfl a3' a4)
    have q3 := abs_le.1 (s1' win hW τ τ' a1 a2' a3.le a4)
    have q4 := abs_le.1 (s2' win hW u τ' hlo.le le_rfl a3' a4)
    rw [abs_le]
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
  have e5 : 10 * (η * √(n:ℝ)) = ε * √n := by rw [hη]; ring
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

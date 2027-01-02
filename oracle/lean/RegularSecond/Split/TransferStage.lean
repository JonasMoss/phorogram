module
public import RegularSecond.Split.Defs

/-! # Transferring a split stage to the exact risks

At one common stage, a rough risk error of at most e times the stage scale
preserves the separated boxes. The broad family also has many boxes within
4e times that scale of the best exact risk. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split

open LineFormula LineValues
open Formula (lev lev_nonneg)
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {e d : ℝ} {n N : ℕ} {A B : Family}

namespace Transfer

def factor (f v : ℝ → ℝ) := (∫ x, v x ^ 2) * √(∫ x, f x ^ 2)

theorem factor_pos (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) : 0 < factor f v := by
  have := hf.slope_pos hΩ
  have := hf.sq_pos
  unfold factor
  positivity

structure Ready (Ω : Set ℝ) (f v : ℝ → ℝ) (A : Family) (n : ℕ) : Prop where
  mem : A ∈ lineFamilies Ω
  window : ∀ h a, Fits Ω h a → risk f n h a ≤ bestRisk A f n + 2 * lineScale f v n →
    |1 / h - lineCount v n| ≤ 1 / 20 * lineCount v n
  cap : ∀ t ≥ (0:ℝ), 2 ≤ t → lev (lineCount v n) (lineLevel A f v n t) ≤ t
  val : ∀ t ≥ (0:ℝ), lev (lineCount v n) (lineLevel A f v n t) - t ≤ lineValue A f v n
  nonneg : 0 ≤ lineValue A f v n

theorem eventually_ready (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hA : A ∈ lineFamilies Ω) :
    ∀ᶠ n in atTop, Ready Ω f v A n := by
  filter_upwards [hf.level_window hΩ hA (show (0:ℝ) < 1 / 20 by norm_num) 2 two_pos.le,
    hf.level_le hΩ hA one_pos, hf.value_facts hΩ hA one_pos] with n hw hl hv
  exact ⟨hA, hw, fun t ht => (hl t ht).2, hv.2.1, hv.2.2.1⟩

structure Stage (Ω : Set ℝ) (f v : ℝ → ℝ) (e d : ℝ) (N n : ℕ) : Prop where
  domain : Ω ∈ lineDomains
  density : LineH1 Ω f v
  data : At Ω f v f e N n
  pos : 0 < d
  small : d ≤ e
  one : e ≤ 1

/-- The value contributed by a level containing N^p boxes. -/
def height (v : ℝ → ℝ) (n N : ℕ) (p : ℝ) := √(4 / 3 * (p * log N / log (lineCount v n)))

namespace Stage
variable (s : Stage Ω f v e d N n)
include s

theorem big : (10:ℝ) ≤ N := by exact_mod_cast s.data.ten

theorem scale_gt : 0 < LineValues.scale N :=
  LineValues.scale_pos ((show 2 ≤ 10 by decide).trans s.data.ten)

theorem log_gt : 0 < log (lineCount v n) := by
  have : 0 < log (N:ℝ) := log_pos (by linarith [s.big])
  linarith [s.data.log_lower]

theorem gamma_gt : 0 < lineScale f v n := by
  have := factor_pos s.domain s.density
  have := s.scale_gt
  refine lt_of_lt_of_le ?_ s.data.lower
  change 0 < factor f v / 24 * LineValues.scale N
  positivity

theorem core (r : Ready Ω f v A n) {G : ℝ × ℝ} (hG : G ∈ A)
    (h : risk f n G.1 G.2 ≤ bestRisk A f n + 2 * lineScale f v n) : Core N G := by
  have hfit := fits_of_mem r.mem hG
  exact s.data.win hfit.1 (r.window _ _ hfit h)

theorem sep {C : ℝ} (hc : 0 < C) (hd : d ≤ 1 / C) :
    C * LineValues.scale N ≤ LineValues.scale N / d := by
  rw [le_div_iff₀ hc] at hd
  rw [le_div_iff₀ s.pos]
  nlinarith [mul_le_mul_of_nonneg_right hd s.scale_gt.le]

private theorem upper (r : Ready Ω f v A n) {p : ℝ} (hp : 0 ≤ p)
    {G : ℝ × ℝ} (hG : G ∈ A) {S : Finset ℕ} (hS : log S.card ≤ p * log N)
    (hsep : ∀ F ∈ A, Core N F → (∀ m ∈ S, ¬ ((m:ℝ) ≤ 1/F.1 ∧ 1/F.1 < m+1)) →
      LineValues.rough f n G.1 G.2 + (2 * factor f v + 3) * LineValues.scale N ≤
        LineValues.rough f n F.1 F.2) :
    lineValue A f v n ≤ height v n N p := by
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine ciSup_le fun ⟨t, ht⟩ => ?_
  change lev (lineCount v n) (lineLevel A f v n t) - t ≤ _
  rcases le_or_gt 2 t with h2 | h2
  · exact (sub_nonpos.mpr (r.cap t ht h2)).trans (sqrt_nonneg _)
  obtain ⟨T, hT, hc⟩ := s.density.level_set s.domain r.mem s.data.pos t
  have hsub : T ⊆ S := by
    intro m hm
    obtain ⟨F, hF, m0, m1, h3⟩ := (hT m).mp hm
    have hγ : t * lineScale f v n ≤ 2 * lineScale f v n :=
      mul_le_mul_of_nonneg_right h2.le s.gamma_gt.le
    have hw := s.core r hF (h3.trans (by linarith))
    by_contra hne
    have k1 := hsep F hF hw fun m' hm' ⟨q1, q2⟩ => hne (by
      have e1 : m < m' + 1 := by exact_mod_cast m0.trans_lt q2
      have e2 : m' < m + 1 := by exact_mod_cast q1.trans_lt m1
      rwa [show m = m' by omega])
    have k2 := (abs_le.mp (s.data.risk _ _ (fits_of_mem r.mem hF))).1
    have k3 := (abs_le.mp (s.data.risk _ _ (fits_of_mem r.mem hG))).2
    have k4 := bestRisk_le f n hG
    have hup : lineScale f v n ≤ factor f v * LineValues.scale N := s.data.upper
    linarith [mul_le_mul_of_nonneg_right s.one s.scale_gt.le, s.scale_gt]
  refine (sub_le_self _ ht).trans ?_
  have lb := s.log_gt
  unfold lev height
  gcongr
  have h3 := Finset.card_le_card hsub
  rw [hc] at h3
  rcases Nat.eq_zero_or_pos (lineLevel A f v n t) with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]
    exact mul_nonneg hp (log_nonneg (by linarith [s.big]))
  exact (log_le_log (by exact_mod_cast h0) (by exact_mod_cast h3)).trans hS

theorem peak (r : Ready Ω f v A n) (h : Peak A (LineValues.rough f n) d N)
    (hd : d ≤ 1 / (2 * factor f v + 5)) :
    lineValue A f v n ≤ height v n N d := by
  obtain ⟨G, hG, _, S, hS, H⟩ := h
  have := factor_pos s.domain s.density
  have hs := s.sep (by positivity) hd
  refine s.upper r s.pos.le hG hS fun F hF hw hm => ?_
  linarith [H F hF hw hm, s.scale_gt]

theorem broad_upper (r : Ready Ω f v A n) (h : Broad A (LineValues.rough f n) d N)
    (hd : d ≤ 1 / (2 * factor f v + 5)) :
    lineValue A f v n ≤ height v n N (3 / 4 + d) := by
  obtain ⟨l, _, ⟨T, ht, H⟩, S, hc, L⟩ := h
  have hN : 1 ≤ (N:ℝ) := by linarith [s.big]
  have hN0 : 0 < (N:ℝ) := by linarith
  have ht0 : 0 < (T.card:ℝ) := lt_of_lt_of_le (by positivity) ht
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (show 0 < T.card by exact_mod_cast ht0)
  obtain ⟨G, hG, _, _, _, hR⟩ := H m hm
  have := s.pos
  have hp : 0 ≤ 3 / 4 + d := by positivity
  have hS : log S.card ≤ (3 / 4 + d) * log N := by
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [h0, Nat.cast_zero, log_zero]
      exact mul_nonneg hp (log_nonneg hN)
    rw [← log_rpow hN0]
    exact log_le_log (by exact_mod_cast h0) hc
  have := factor_pos s.domain s.density
  have hs := s.sep (by positivity) hd
  refine s.upper r hp hG hS fun F hF hw hm => ?_
  linarith [L F hF hw hm, mul_le_mul_of_nonneg_right (s.small.trans s.one) s.scale_gt.le,
    s.scale_gt]

theorem broad_lower (r : Ready Ω f v A n) (h : Broad A (LineValues.rough f n) d N) :
    height v n N (3 / 4 - d) - 96 / factor f v * e ≤ lineValue A f v n := by
  obtain ⟨l, hL, ⟨T, hc, hT⟩, _⟩ := h
  have hK := factor_pos s.domain s.density
  have he := s.pos.trans_le s.small
  have hγ := s.gamma_gt
  have hd := mul_le_mul_of_nonneg_right s.small s.scale_gt.le
  have hbest : l - (∫ x, f x ^ 2) / n - 2 * e * LineValues.scale N ≤ bestRisk A f n := by
    refine le_of_forall_pos_le_add fun x hx => ?_
    obtain ⟨G, hG, hR⟩ := LineH1.exists_risk r.mem f n
      (show 0 < min x (2 * lineScale f v n) by positivity)
    have hw := s.core r hG (hR.trans (by linarith [min_le_right x (2 * lineScale f v n)]))
    have k1 := hL G hG hw
    have k2 := (abs_le.mp (s.data.risk _ _ (fits_of_mem r.mem hG))).1
    linarith [min_le_left x (2 * lineScale f v n)]
  set t := 96 / factor f v * e
  have ht : 0 ≤ t := by positivity
  have hscale : 4 * (e * LineValues.scale N) ≤ t * lineScale f v n := by
    calc _ = t * (factor f v / 24 * LineValues.scale N) := by
              dsimp [t]; field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left s.data.lower ht
  have hcount : (N:ℝ) ^ (3 / 4 - d) ≤ lineLevel A f v n t := by
    obtain ⟨S, hS, hcard⟩ := s.density.level_set s.domain r.mem s.data.pos t
    rw [← hcard]
    refine hc.trans ?_
    exact_mod_cast Finset.card_le_card fun m hm => by
      obtain ⟨G, hG, _, m0, m1, hR⟩ := hT m hm
      refine (hS m).mpr ⟨G, hG, m0, m1, ?_⟩
      have k := (abs_le.mp (s.data.risk _ _ (fits_of_mem r.mem hG))).2
      linarith
  refine le_trans ?_ (r.val t ht)
  refine sub_le_sub ?_ le_rfl
  have hN : 0 < (N:ℝ) := by linarith [s.big]
  have lb := s.log_gt
  unfold height lev
  gcongr
  rw [← log_rpow hN]
  exact log_le_log (by positivity) hcount

theorem cost (r : Ready Ω f v integerGrids n) (hB : B ∈ lineFamilies Ω)
    (h : Gap B (LineValues.rough f n) d N) {M : ℝ} (hm : 0 ≤ M)
    (hd : d ≤ 1 / (M * factor f v + 3)) :
    M ≤ menuCost integerGrids B f v n := by
  obtain ⟨G, hG, _, hgap⟩ := h
  have hK := factor_pos s.domain s.density
  have hs := s.sep (by positivity) hd
  have hγ := s.gamma_gt
  rw [menuCost, le_div_iff₀ hγ, le_sub_iff_add_le]
  refine le_of_forall_pos_le_add fun x hx => ?_
  obtain ⟨F, hF, hR⟩ := LineH1.exists_risk r.mem f n
    (show 0 < min x (2 * lineScale f v n) by positivity)
  have hw := s.core r hF (hR.trans (by linarith [min_le_right x (2 * lineScale f v n)]))
  have k1 := hgap F hF hw
  have k2 := (abs_le.mp (s.data.risk _ _ (fits_of_mem r.mem hF))).1
  have k3 := (abs_le.mp (s.data.risk _ _ (fits_of_mem hB hG))).2
  have hup : lineScale f v n ≤ factor f v * LineValues.scale N := s.data.upper
  linarith [bestRisk_le f n hG, min_le_left x (2 * lineScale f v n),
    mul_le_mul_of_nonneg_left hup hm, mul_le_mul_of_nonneg_right s.one s.scale_gt.le,
    s.scale_gt]

end Stage
end Transfer
end OracleCount.RegularSecond.Split

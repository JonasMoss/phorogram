module
public import RegularSecond.Split.TransferStage

/-! # Joint subsequences for the integer and continuous menus

Choose a common sequence of stages for both families. The logarithm of the
reference width count is asymptotic to log N, so exponents 0 and 3/4 in
the box counts give values 0 and 1. The gap in the leading risks forces
the cost in hindsight units to diverge on this same sequence. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split

open LineFormula LineValues
open Formula (lev lev_nonneg)
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {e d : ℝ} {n N : ℕ} {A B : Family}

namespace Transfer

private theorem log_ratio {u k : ℕ → ℕ} {ε δ : ℕ → ℝ}
    (s : ∀ i, Stage Ω f v (ε i) (δ i) (k i) (u i)) (hu : Tendsto u atTop atTop) :
    Tendsto (fun i => log (k i) / log (lineCount v (u i))) atTop (𝓝 1) := by
  have hb := (s 0).density.count_tendsto (s 0).domain
  have hl : Tendsto (fun i => 1 / log (lineCount v (u i))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp (hb.comp hu))
  have lo : Tendsto (fun i => 1 - 1 / log (lineCount v (u i))) atTop (𝓝 1) := by
    simpa using hl.const_sub 1
  have hi : Tendsto (fun i => 1 + 1 / log (lineCount v (u i))) atTop (𝓝 1) := by
    simpa using hl.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun i => ?_) (fun i => ?_)
  · dsimp only
    rw [le_div_iff₀ (s i).log_gt, sub_mul, div_mul_cancel₀ _ (s i).log_gt.ne']
    linarith [(s i).data.log_upper]
  · dsimp only
    have hN : 0 < (k i : ℝ) := by linarith [(s i).big]
    have hpos := (s i).density.count_pos (s i).domain (s i).data.pos
    have hcmp : (k i:ℝ) ≤ 2 * lineCount v (u i) :=
      by linarith [(abs_le.mp (s i).data.near).1]
    have h := log_le_log hN hcmp
    rw [log_mul two_ne_zero hpos.ne'] at h
    rw [div_le_iff₀ (s i).log_gt, add_mul, div_mul_cancel₀ _ (s i).log_gt.ne']
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem height_limit {u k : ℕ → ℕ} {ε δ p : ℕ → ℝ} {a : ℝ}
    (s : ∀ i, Stage Ω f v (ε i) (δ i) (k i) (u i)) (hu : Tendsto u atTop atTop)
    (hp : Tendsto p atTop (𝓝 a)) :
    Tendsto (fun i => height v (u i) (k i) (p i)) atTop (𝓝 (√(4 / 3 * a))) := by
  simpa only [height, mul_div_assoc, mul_one] using
    ((hp.mul (log_ratio s hu)).const_mul (4/3)).sqrt

end Transfer

open Transfer

/-- Transfer the peak, broad level and risk gap simultaneously. -/
theorem of_both {rev : Bool} {B : Family} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hB : B ∈ lineFamilies Ω) (hs : LineValues.Swings f v (Both rev B)) : Result rev B f v := by
  let P := if rev then integerGrids else B
  let D := if rev then B else integerGrids
  have hI : integerGrids ∈ lineFamilies Ω := Or.inr (Or.inr rfl)
  have hP : P ∈ lineFamilies Ω := by unfold P; split <;> assumption
  have hD : D ∈ lineFamilies Ω := by unfold D; split <;> assumption
  let ε (i : ℕ) := 1 / ((i:ℝ) + 4)
  have he : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i : ℕ => (show (i:ℝ) ≤ (i:ℝ) + 4 by linarith)) tendsto_natCast_atTop_atTop)
  have pick (i : ℕ) : ∃ n N : ℕ, ∃ d : ℝ, i ≤ n ∧ Stage Ω f v (ε i) d N n ∧
      Ready Ω f v integerGrids n ∧ Ready Ω f v P n ∧ Ready Ω f v D n ∧
      Both rev B (LineValues.rough f n) d N := by
    obtain ⟨N, n, ⟨hi, h1, h2, h3⟩, h, d, hd, hd', hb⟩ := hs.pick hΩ hf (fun _ _ _ => rfl)
      (show 0 < ε i by unfold ε; positivity)
      ((eventually_ge_atTop i).and ((eventually_ready hΩ hf hI).and
        ((eventually_ready hΩ hf hP).and (eventually_ready hΩ hf hD))))
    have hε : ε i ≤ 1 := by
      unfold ε
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    exact ⟨n, N, d, hi, ⟨hΩ, hf, h, hd, hd', hε⟩, h1, h2, h3, hb⟩
  choose u k δ hmin s ri rp rd both using pick
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono hmin tendsto_id
  have hd : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun i => (s i).pos.le) (fun i => (s i).small) he
  have hK := factor_pos hΩ hf
  have hsmall := hd.eventually_le_const (show 0 < 1 / (2 * factor f v + 5) by positivity)
  have hp : Tendsto (fun i => lineValue P f v (u i)) atTop (𝓝 0) := by
    have hlim := height_limit s hu hd
    rw [mul_zero, sqrt_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun i => (rp i).nonneg) ?_
    filter_upwards [hsmall] with i hi
    exact (s i).peak (rp i) (both i).2.1 hi
  have hb : Tendsto (fun i => lineValue D f v (u i)) atTop (𝓝 1) := by
    have hi := height_limit s hu (hd.const_add (3/4))
    have lo := (height_limit s hu (hd.const_sub (3/4))).sub (he.const_mul (96 / factor f v))
    norm_num at hi lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
      (Eventually.of_forall fun i => (s i).broad_lower (rd i) (both i).2.2) ?_
    filter_upwards [hsmall] with i h
    exact (s i).broad_upper (rd i) (both i).2.2 h
  have hc : Tendsto (fun i => menuCost integerGrids B f v (u i)) atTop atTop := by
    refine tendsto_atTop.mpr fun x => ?_
    have hm := le_max_right x 0
    filter_upwards [hd.eventually_le_const
      (show 0 < 1 / (max x 0 * factor f v + 3) by positivity)] with i hi
    exact (le_max_left x 0).trans ((s i).cost (ri i) hB (both i).1 hm hi)
  obtain ⟨φ, hφ, huφ⟩ := strictMono_subseq_of_id_le hmin
  exact ⟨u ∘ φ, huφ, hp.comp hφ.tendsto_atTop, hb.comp hφ.tendsto_atTop,
    hc.comp hφ.tendsto_atTop⟩

/-- With a quarter-log moment the expected loss difference also diverges,
in hindsight units, on the same subsequence as the two limiting values. -/
theorem Result.expected {rev : Bool} (h : Result rev B f v)
    (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hB : B ∈ lineFamilies Ω)
    (hm : LogMoment f (1/4)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun i => lineValue (if rev then integerGrids else B) f v (u i)) atTop (𝓝 0) ∧
      Tendsto (fun i => lineValue (if rev then B else integerGrids) f v (u i)) atTop (𝓝 1) ∧
      Tendsto (fun i => menuCost integerGrids B f v (u i)) atTop atTop ∧
      Tendsto (fun i => ((∫ X, bestLoss integerGrids f X ∂sampleLaw f (u i)) -
        ∫ X, bestLoss B f X ∂sampleLaw f (u i)) / lineScale f v (u i)) atTop atTop := by
  obtain ⟨u, hu, hp, hb, hc⟩ := h
  refine ⟨u, hu, hp, hb, hc, tendsto_atTop.mpr fun x => ?_⟩
  have hi : integerGrids ∈ lineFamilies Ω := Or.inr (Or.inr rfl)
  have ht := hu.tendsto_atTop
  have herr := (menu_comparison hΩ hf hi hB hm).comp ht
  filter_upwards [hc.eventually_ge_atTop (x + 2 / √3 + 2),
    ht.eventually (hf.value_facts hΩ hi one_pos), ht.eventually (hf.value_facts hΩ hB one_pos),
    herr.eventually_const_le (show (-1:ℝ) < 0 by norm_num)] with i hcost hU hL he
  dsimp only [Function.comp_apply] at he
  linarith only [hcost, hU.2.2.2, hL.2.2.1, he]

end OracleCount.RegularSecond.Split

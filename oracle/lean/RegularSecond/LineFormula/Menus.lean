module

public import RegularSecond.LineFormula.Hindsight

/-! # Comparing nested menus on the line and half-line

Theorem 4(a,b) of `regular-formula-line.md`. The deterministic inequality allows arbitrary
nonempty subfamilies, varying with n. The expected comparison uses the formula for both
families. Under (S) the integer menu and continuous families have asymptotically equal risks
and values, and under the quarter-log moment they have equal expected hindsight up to o(γₙ).
-/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula
open Formula (lev lev_mono)

variable {Ω : Set ℝ} {f f' : ℝ → ℝ} {A B C : Set (ℝ × ℝ)} {n : ℕ}

/-- Deterministic cost of restricting B to A, measured in units of γₙ. -/
def menuCost (A B : Set (ℝ × ℝ)) (f f' : ℝ → ℝ) (n : ℕ) : ℝ :=
  (bestRisk A f n - bestRisk B f n) / lineScale f f' n

private theorem cost_nonneg (ha : A.Nonempty) (hab : A ⊆ B)
    (hp : 0 < lineScale f f' n) : 0 ≤ menuCost A B f f' n := by
  have : Nonempty A := ha.to_subtype
  exact div_nonneg (sub_nonneg.mpr (le_ciInf fun G : A => bestRisk_le f n (hab G.2))) hp.le

variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- Moving the threshold by the cost preserves all occupied unit intervals of inverse widths. -/
private theorem shift (hab : A ⊆ B) (hb : B ⊆ freeGrids)
    (hn : 0 < n) (hc : 1 < lineCount f' n) (hp : 0 < lineScale f f' n) (t : ℝ) :
    lev (lineCount f' n) (lineLevel A f f' n t) - t ≤
      lev (lineCount f' n) (lineLevel B f f' n (t + menuCost A B f f' n)) -
        (t + menuCost A B f f' n) + menuCost A B f f' n := by
  let b := menuCost A B f f' n
  have he : bestRisk B f n + (t + b) * lineScale f f' n =
      bestRisk A f n + t * lineScale f f' n := by
    unfold b menuCost
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    ring
  have hcount : lineLevel A f f' n t ≤ lineLevel B f f' n (t + b) := by
    unfold lineLevel
    have mono (P Q : ℕ → Prop) (hs : {m | P m} ⊆ {m | Q m}) (ht : {m | Q m}.Finite) :
        Nat.card {m // P m} ≤ Nat.card {m // Q m} := by
      have := Set.ncard_le_ncard hs ht
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
      exact this
    apply mono
    · rintro m ⟨G, hG, h₁, h₂, h₃⟩
      exact ⟨G, hab hG, h₁, h₂, he.symm ▸ h₃⟩
    · refine (finite_Iic ⌊(bestRisk A f n + t * lineScale f f' n) * n + ∫ x, f x ^ 2⌋₊).subset ?_
      rintro m ⟨G, hG, h₁, _, h₃⟩
      rw [he] at h₃
      have h := (hf.le_risk hΩ (show 0 < G.1 from hb hG) hn).trans h₃
      rw [div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)] at h
      exact Nat.le_floor (by linarith)
  rw [sub_add_eq_sub_sub, sub_add_cancel]
  refine sub_le_sub ?_ le_rfl
  rcases Nat.eq_zero_or_pos (lineLevel A f f' n t) with h | h
  · rw [h, Nat.cast_zero]
    simp [lev]
  · exact lev_mono (log_pos hc) (by exact_mod_cast h) (by exact_mod_cast hcount)

/-- The supremum defining the value is finite even for a varying subfamily. -/
theorem bounded_submenu (hC : C ∈ lineFamilies Ω) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Set (ℝ × ℝ), B.Nonempty → B ⊆ C →
      BddAbove (range fun t : {t : ℝ // 0 ≤ t} =>
        lev (lineCount f' n) (lineLevel B f f' n t) - t) := by
  filter_upwards [hf.scale_facts hΩ 1, hf.value_facts hΩ hC one_pos] with
    n ⟨hn, hc, _, _, hp⟩ ⟨_, hv, _⟩ B hb hbc
  have hcf : C ⊆ freeGrids := fun _ h => (fits_of_mem hC h).1
  have he := cost_nonneg hb hbc hp
  refine ⟨lineValue C f f' n + menuCost B C f f' n, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (shift hΩ hf hbc hcf hn hc hp t).trans
    (add_le_add_left (hv _ (add_nonneg t.2 he)) _)

/-- Theorem 4(a), deterministic part. The eventual threshold is uniform in the subfamilies. -/
theorem nested_menu_value (hC : C ∈ lineFamilies Ω) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : Set (ℝ × ℝ), A.Nonempty → A ⊆ B → B ⊆ C →
      0 ≤ menuCost A B f f' n ∧
      lineValue A f f' n ≤ lineValue B f f' n + menuCost A B f f' n := by
  filter_upwards [hf.scale_facts hΩ 1, hf.value_facts hΩ hC one_pos, bounded_submenu hΩ hf hC] with
    n ⟨hn, hc, _, _, hp⟩ ⟨_, hv, _⟩ bdd
  intro A B ha hab hbc
  have hcf : C ⊆ freeGrids := fun _ h => (fits_of_mem hC h).1
  have hd := cost_nonneg ha hab hp
  have hbd := bdd B (ha.mono hab) hbc
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine ⟨hd, ciSup_le fun t => ?_⟩
  exact (shift hΩ hf hab (hbc.trans hcf) hn hc hp t).trans
    (add_le_add_left (le_ciSup hbd ⟨t + menuCost A B f f' n, add_nonneg t.2 hd⟩) _)

omit hΩ hf in
/-- Theorem 4(a), expected comparison for any two sequences of families satisfying
the gain formula. The difference identity itself does not require nesting. -/
theorem menu_comparison_of_formula (U V : ℕ → Set (ℝ × ℝ))
    (hu : Tendsto (fun n => gain (U n) f n / lineScale f f' n - lineValue (U n) f f' n)
      atTop (𝓝 0))
    (hv : Tendsto (fun n => gain (V n) f n / lineScale f f' n - lineValue (V n) f f' n)
      atTop (𝓝 0)) :
    Tendsto (fun n => ((∫ X, bestLoss (U n) f X ∂sampleLaw f n) -
      ∫ X, bestLoss (V n) f X ∂sampleLaw f n) / lineScale f f' n -
        (menuCost (U n) (V n) f f' n + lineValue (V n) f f' n - lineValue (U n) f f' n))
      atTop (𝓝 0) := by
  have ht := hv.sub hu
  rw [sub_zero] at ht
  exact ht.congr fun n => by unfold menuCost gain; ring

/-- Theorem 4(a) under (T), for the integer, fixed-origin and free-origin families. -/
theorem menu_comparison (ha : A ∈ lineFamilies Ω) (hb : B ∈ lineFamilies Ω)
    (hm : LogMoment f (1/4)) :
    Tendsto (fun n => ((∫ X, bestLoss A f X ∂sampleLaw f n) -
      ∫ X, bestLoss B f X ∂sampleLaw f n) / lineScale f f' n -
        (menuCost A B f f' n + lineValue B f f' n - lineValue A f f' n))
      atTop (𝓝 0) :=
  menu_comparison_of_formula (fun _ => A) (fun _ => B)
    (gainValue_of_formula formula_line Ω hΩ f f' hf A ha (.inl hm))
    (gainValue_of_formula formula_line Ω hΩ f f' hf B hb (.inl hm))

/-- The cost of restricting the continuous oracle to integer reciprocal widths
vanishes at the hindsight scale. No tail hypothesis is needed. -/
theorem integer_menu_cost (hs : HalfSmooth Ω f') (hb : B ∈ lineFamilies Ω) :
    Tendsto (menuCost integerGrids B f f') atTop (𝓝 0) := by
  have hi : integerGrids ∈ lineFamilies Ω := Or.inr (Or.inr rfl)
  obtain ⟨U, _, hu⟩ := hf.best_half hΩ hi hs
  obtain ⟨V, _, hv⟩ := hf.best_half hΩ hb hs
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hu, hv, hf.err_small hΩ (U + V) (half_pos he), hf.scale_facts hΩ 1]
    with n h₁ h₂ h₃ ⟨_, _, _, _, hp⟩
  rw [Real.dist_eq, sub_zero, menuCost, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have h₄ := h₃.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp)
  exact lt_of_le_of_lt (abs_sub_le _ (3 / 2 * (lineCount f' n / n)) _) (by
    rw [abs_sub_comm _ (bestRisk B f n)]
    linarith)

/-- The deterministic formula value under (S), independent of any tail assumption. -/
theorem menu_value_one (hs : HalfSmooth Ω f') (hb : B ∈ lineFamilies Ω) :
    Tendsto (lineValue B f f') atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf.value_half_low hΩ hb hs (half_pos hε),
    hf.value_half_up hΩ hb hs (show 0 < min 1 (ε / 2) by positivity) (min_le_left _ _)]
    with n h₁ h₂
  have := min_le_right 1 (ε / 2)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Theorem 4(b). On either unbounded domain the integer menu loses o(γₙ)
in expected hindsight against every allowed continuous family. -/
theorem integer_menu_hindsight (hs : HalfSmooth Ω f') (hb : B ∈ lineFamilies Ω)
    (hm : LogMoment f (1/4)) :
    Tendsto (fun n => ((∫ X, bestLoss integerGrids f X ∂sampleLaw f n) -
      ∫ X, bestLoss B f X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 0) := by
  have hi : integerGrids ∈ lineFamilies Ω := Or.inr (Or.inr rfl)
  have ht := ((integer_menu_cost hΩ hf hs hb).add (menu_value_one hΩ hf hs hb)).sub
    (menu_value_one hΩ hf hs hi)
  simpa using (menu_comparison hΩ hf hi hb hm).add ht

end OracleCount.RegularSecond.LineFormula

module

public import RegularSecond.Modulus.Value

/-! # The deterministic formula for arbitrary varying menus

First-order coverage of the optimal risk localizes small levels. Their
smooth risks then lie in a narrow band, whose location need not match
the minimum of the smooth approximation. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Modulus

open Formula LineFormula
variable {Ω : Set ℝ} {f v : ℝ → ℝ} {α ε : ℝ} {B : Set (ℝ × ℝ)}
  {G : ℕ → Set (ℝ × ℝ)} {M : ℕ → ℝ}

/-- The deterministic optimum over the menu attains the benchmark to first order. -/
def CoversRisk (G : ℕ → Set (ℝ × ℝ)) (f : ℝ → ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, bestRisk (G n) f n ≤ (1+ε) * M n

private theorem large_level {b t : ℝ} {S : Finset ℕ} (hb : 1 < b)
    (hl : 6 ≤ log b) (ht : 2 ≤ t) (hc : (S.card:ℝ) ≤ b * (5+t)) :
    lev b S.card ≤ t := by
  have hb₀ : 0 < b := by linarith
  have h : log S.card ≤ log b + (4+t) := by
    rcases Nat.eq_zero_or_pos S.card with hs | hs
    · rw [hs,Nat.cast_zero,log_zero]; linarith
    · refine (log_le_log (by exact_mod_cast hs : (0:ℝ) < S.card) hc).trans ?_
      rw [log_mul hb₀.ne' (by linarith)]
      linarith [log_le_sub_one_of_pos (show 0 < 5+t by linarith)]
  refine lev_le (log_pos hb) (by linarith) ?_
  have h₁ : (4/3:ℝ) + 2*t/3 ≤ t^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h₁ (log_pos hb).le]

private theorem menu_upper (hu : α ≤ 1/2)
    (hB : Tendsto (lineCount v) atTop atTop)
    (hγ : ∀ c > (0:ℝ), ∀ᶠ n in atTop, lineScale f v n ≤ c * (lineCount v n / n))
    (hM : ∀ᶠ n in atTop, M n ≤ 2 * (lineCount v n / n))
    (hG : CoversRisk G f M)
    (hl : ∀ n : ℕ, 0 < n → ∀ g ∈ G n,
      (1 / g.1 - (∫ x, f x ^ 2)) / n ≤ risk f n g.1 g.2)
    (hgap : ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ g ∈ G n, lineCount v n / 2 < |1/g.1 - lineCount v n| →
      M n + c * (lineCount v n / n) ≤ risk f n g.1 g.2)
    (hR : ∃ W > (0:ℝ), ∀ n : ℕ, 0 < n → 2 ≤ lineCount v n → ∀ g ∈ G n,
      |1/g.1 - lineCount v n| ≤ lineCount v n / 2 →
      |risk f n g.1 g.2 - smooth (lineCount v n) n (1/g.1)| ≤ W * (lineCount v n ^ (1-α) / n))
    (he : 0 < ε) : ∀ᶠ n in atTop, lineValue (G n) f v n ≤ √(4/3 * (1-α/2)) + ε := by
  obtain ⟨c,hc,hgap⟩ := hgap
  obtain ⟨W,hW,hR⟩ := hR
  have hL := hB.eventually (level hu hW (√(∫ x, f x ^ 2)) he)
  filter_upwards [hL,hM,hgap,hG _ (show 0 < c/8 by positivity),
    hG _ (show (0:ℝ) < 1/2 by norm_num),hγ 1 one_pos,hγ _ (show 0 < c/8 by positivity),
    hB.eventually_ge_atTop (∫ x, f x ^ 2),hB.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp hB).eventually_ge_atTop 6,eventually_gt_atTop 0]
    with n h₁ hm h₂ h₃ h₄ h₅ h₆ hq hb hlb hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let b := lineCount v n
  have hb₁ : 1 < b := by unfold b; linarith
  have hb₀ : 0 < b := by linarith
  have hp : 0 ≤ lineScale f v n := by unfold lineScale; positivity
  have hmax : bestRisk (G n) f n ≤ 3 * (b / n) := by unfold b; linarith
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0,le_rfl⟩⟩
  refine ciSup_le fun ⟨t,ht⟩ => ?_
  change lev b (lineLevel (G n) f v n t) - t ≤ _
  let S : Set ℕ := {m | ∃ g ∈ G n, (m:ℝ) ≤ 1/g.1 ∧ 1/g.1 < m+1 ∧
    risk f n g.1 g.2 ≤ bestRisk (G n) f n + t * lineScale f v n}
  have hsub : S ⊆ {m | m ≤ ⌊b * (4+t)⌋₊} := by
    rintro i ⟨g,hg,hi,-,hcost⟩
    have h' : (1/g.1 - (∫ x, f x ^ 2)) / n ≤ (3*b + t*b) / n :=
      calc _ ≤ _ := (hl n hn g hg).trans hcost
        _ ≤ 3*(b/n) + t*(1*(b/n)) := by gcongr
        _ = _ := by ring
    rw [div_le_div_iff_of_pos_right hn'] at h'
    exact Nat.le_floor (by unfold b at *; linarith)
  have hfin : S.Finite := (finite_Iic _).subset hsub
  have hcard : lineLevel (G n) f v n t = hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]; rfl
  rw [hcard]
  rcases le_or_gt 2 t with ht' | ht'
  · have hs : hfin.toFinset ⊆ Finset.range (⌊b * (4+t)⌋₊ + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub (hfin.mem_toFinset.mp hi)))
    have hc₀ := Finset.card_le_card hs
    rw [Finset.card_range] at hc₀
    have hc₁ : (hfin.toFinset.card:ℝ) ≤ ⌊b * (4+t)⌋₊ + 1 := by exact_mod_cast hc₀
    have hc₂ : (hfin.toFinset.card:ℝ) ≤ b * (5+t) := by
      linarith [Nat.floor_le (show 0 ≤ b * (4+t) by positivity)]
    exact (sub_nonpos.mpr (large_level hb₁ hlb ht' hc₂)).trans (by positivity)
  refine (sub_le_self _ ht).trans (h₁ n hn hfin.toFinset (bestRisk (G n) f n) ?_)
  intro i hi
  obtain ⟨g,hg,hx,hy,hcost⟩ := hfin.mem_toFinset.mp hi
  have hr := hcost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht'.le hp))
  have hw : |1/g.1 - lineCount v n| ≤ lineCount v n / 2 := by
    by_contra! hw
    have hlow := h₂ _ hg hw
    have hhigh := mul_le_mul_of_nonneg_left hm (show 0 ≤ c/8 by positivity)
    have ht₀ : 0 < c * (lineCount v n / n) := by positivity
    linarith
  exact ⟨1/g.1,risk f n g.1 g.2,hx,hy,hw,hR n hn hb g hg hw,bestRisk_le f n hg,hr⟩

/-- Corollary (b) applies to varying menus on either unbounded domain
under only the deterministic first-order coverage requirement. -/
theorem menus_line (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hB : B ∈ lineFamilies Ω) (hfit : ∀ n, ∀ g ∈ G n, Fits Ω g.1 g.2)
    (hG : CoversRisk G f (bestRisk B f)) (hα : 0 < α) (hu : α ≤ 1/2)
    (hs : Shift Ω v α) (he : 0 < ε) :
    ∀ᶠ n in atTop, lineValue (G n) f v n ≤ √(4/3 * (1-α/2)) + ε := by
  refine menu_upper hu (hf.count_tendsto hΩ) (fun _ => hf.scale_small hΩ)
    (hf.best_two hΩ hB) hG (fun n hn g hg => hf.le_risk hΩ (hfit n g hg).1 hn) ?_ ?_ he
  · obtain ⟨c,hc,gap⟩ := hf.risk_gap hΩ hB (show (0:ℝ) < 1/2 by norm_num)
    refine ⟨c,hc,?_⟩
    filter_upwards [gap] with n hg g hmem h
    have h₀ := (hfit n g hmem).1
    refine le_trans ?_ (hg _ _ (hfit n g hmem) (by linarith))
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · obtain ⟨W,hW,hR⟩ := approx_line hΩ hf hα hu hs
    exact ⟨W,hW,fun n hn hb g hg => hR n hn hb _ _ (hfit _ _ hg)⟩

/-- In the common varying-menu notation the slope is stored as zero
off [0,1]. Its modulus is still computed intrinsically. -/
theorem menus_unit (hf : UnitH1 f v) (hfit : ∀ n, G n ⊆ integerGrids)
    (hG : CoversRisk G f (unitRisk f)) (hα : 0 < α) (hu : α ≤ 1/2)
    (hs : Shift (Icc (0:ℝ) 1) v α) (he : 0 < ε) :
    ∀ᶠ n in atTop, lineValue (G n) f ((Icc (0:ℝ) 1).indicator v) n ≤
      √(4/3 * (1-α/2)) + ε := by
  let u := (Icc (0:ℝ) 1).indicator v
  have heq : lineCount u = bestCount v := by
    have h₁ : (∫ x, u x ^ 2) = slopeEnergy v := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0:ℝ) 1)
        (fun x hx => by simp [u,hx]),slopeEnergy,intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun x hx => by simp [u,hx]
    funext n
    rw [lineCount,bestCount,h₁]
  have hγ : lineScale f u = unitScale f v := by
    funext n
    rw [lineScale,unitScale,heq,hf.integral_eq (g := fun x => f x ^ 2) (fun x hx => by simp [hx])]
  refine menu_upper (v := u) hu ?_ ?_ ?_ hG ?_ ?_ ?_ he
  · rw [heq]
    exact tendsto_bestCount hf.nonuniform
  · rw [heq,hγ]
    exact fun _ => scale_small hf
  · rw [heq]
    filter_upwards [unitRisk_upper hf (show (0:ℝ) < 1/2 by norm_num)] with n hn
    rw [floorRisk,mul_div_assoc] at hn
    linarith
  · intro n hn g hg
    obtain ⟨m,hm,rfl⟩ := hfit n hg
    simp only [one_div_one_div]
    exact le_riskAt hf hm hn
  · rw [heq]
    obtain ⟨c,hc,hgap⟩ := risk_gap hf (1/2) (by norm_num)
    refine ⟨c,hc,?_⟩
    filter_upwards [hgap] with n hn g hg h
    obtain ⟨m,hm,rfl⟩ := hfit n hg
    simp only [one_div_one_div] at h
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg m)) (by positivity))
      hc.le)) (hn m hm (by linarith))
  · rw [heq]
    obtain ⟨W,hW,hR⟩ := approx_unit hf hα hu hs
    refine ⟨W,hW,?_⟩
    intro n hn hb g hg
    obtain ⟨m,hm,rfl⟩ := hfit n hg
    simp only [one_div_one_div]
    exact hR n hn hb m hm

private theorem limsup_menus {L : ℝ}
    (hu : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, lineValue (G n) f v n ≤ L + ε) :
    limsup (fun n => lineValue (G n) f v n) atTop ≤ L := by
  have h₀ : ∀ᶠ n : ℕ in atTop, 0 ≤ lineValue (G n) f v n := by
    refine .of_forall fun n => ?_
    let g (t : {t : ℝ // 0 ≤ t}) := lev (lineCount v n) (lineLevel (G n) f v n t) - t
    change 0 ≤ ⨆ t, g t
    by_cases h : BddAbove (range g)
    · refine le_trans ?_ (le_ciSup h ⟨0,le_rfl⟩)
      change 0 ≤ lev _ _ - 0
      rw [sub_zero]
      exact lev_nonneg _ _
    rw [Real.iSup_of_not_bddAbove h]
  refine le_of_forall_pos_le_add fun ε he => ?_
  exact limsup_le_of_le (isBoundedUnder_of_eventually_ge h₀).isCoboundedUnder_le (hu ε he)

/-- The limsup statement of Corollary (b) on arbitrary varying line or half-line menus. -/
theorem limsup_line (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hB : B ∈ lineFamilies Ω) (hfit : ∀ n, ∀ g ∈ G n, Fits Ω g.1 g.2)
    (hG : CoversRisk G f (bestRisk B f)) (hα : 0 < α) (hu : α ≤ 1/2)
    (hs : Shift Ω v α) :
    limsup (fun n => lineValue (G n) f v n) atTop ≤ √(4/3 * (1-α/2)) :=
  limsup_menus fun _ => menus_line hΩ hf hB hfit hG hα hu hs

/-- The same deterministic limsup statement for arbitrary subsets of integer counts. -/
theorem limsup_unit (hf : UnitH1 f v) (hfit : ∀ n, G n ⊆ integerGrids)
    (hG : CoversRisk G f (unitRisk f)) (hα : 0 < α) (hu : α ≤ 1/2)
    (hs : Shift (Icc (0:ℝ) 1) v α) :
    limsup (fun n => lineValue (G n) f ((Icc (0:ℝ) 1).indicator v) n) atTop ≤
      √(4/3 * (1-α/2)) :=
  limsup_menus fun _ => menus_unit hf hfit hG hα hu hs

end OracleCount.RegularSecond.Modulus

module

public import TameBins.ArmPlainNum
public import TameBins.ArmPlainSq
import Mathlib.Tactic

/-!
# The bins of one cell

A cell (`IsCell`) is a part of a dyadic shell on which `f` and `|f'|` are known up to a factor 2, or
the part where `|f'|` is small. The number of bins of a best histogram in it is a statistic `Y` with a
small variance, up to an error with a mean square of at most `C n √(φ T) θ^(2κ)` (`cell_ok`). `Y` is
the count of the problem on the cell if the cell has many units, and `Y = 0` otherwise.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Zone.Cell
open OracleCount (Batch draw poissonSample)
open OracleCount.CLT (countField)
open Rest (inside Close)
open Parts (Err obs)

variable {f : ℝ → ℝ} {D : Set ℝ} {n κ : ℕ} {φ T a b C C₁ C₂ C₃ K₀ : ℝ}
  {count : ∀ n : ℕ, (Fin n → ℝ) → ℕ} {win : ℝ → ℝ → Batch → ℝ}

structure IsCell (f : ℝ → ℝ) (n : ℕ) (φ T : ℝ) (κ : ℕ) (a b : ℝ) : Prop where
  lt : a < b
  len : b - a ≤ T
  T_pos : 0 < T
  pos : 0 < φ
  small : φ * T ≤ 2
  low : ∀ x ∈ Icc a b, φ / 2 ≤ f x
  top : ∀ x ∈ Icc a b, f x ≤ φ
  slope : (κ = 0 ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ slo n φ T 0 * |x - y|) ∨
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → slo n φ T κ * (y - x) ≤ f y - f x ∧
      f y - f x ≤ 2 * slo n φ T κ * (y - x)) ∨
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → slo n φ T κ * (y - x) ≤ f x - f y ∧
      f x - f y ≤ 2 * slo n φ T κ * (y - x)

/-- The size of the root of the mean square of the error. -/
def root (n : ℕ) (φ T : ℝ) (κ : ℕ) : ℝ := √n * (φ * T) ^ (1 / 4 : ℝ) * tht ^ κ

/-- What `ZoneCompare` says for one `n`, one density and one of the two counts. -/
def Compares (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ)
    (win : ℝ → ℝ → Batch → ℝ) (C K₀ : ℝ) : Prop :=
  ∀ φ s a b, IsZone f φ s a b → (law f).real (Icc a b) ≤ 1 / 2 → K₀ ≤ units n φ s a b →
    Close f D count (Icc a b) (C * fuzz n φ s a b) n fun X => win a b (draw n X)

/-- What `ZoneEnvelope` says about the core, for one `n` and one density. -/
def Covers (f : ℝ → ℝ) (n : ℕ) (C : ℝ) : Prop := ∀ φ S a b : ℝ, a < b → 0 < φ → 0 < S →
  S * (b - a) ≤ 8 * φ → (∀ x ∈ Icc a b, φ / 4 ≤ f x ∧ f x ≤ φ) →
  (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ S * |x - y|) → (law f).real (Icc a b) ≤ 1 / 2 →
    ∃ Y : (Fin n → ℝ) → ℝ, MemLp Y 2 (samples f n) ∧
      ∫ X, Y X ^ 2 ∂samples f n ≤ C * (1 + units n φ S a b) * (n * φ * (b - a)) ∧
      ∀ᵐ X ∂samples f n, ∀ D : Set ℝ, Icc a b ⊆ D → ∀ s, Gap.IsBest f D X s →
        (inside (Icc a b) s : ℝ) ≤ Y X

/-- What `ZoneVariance` says for one `n` and one density. -/
def Varies (f : ℝ → ℝ) (n : ℕ) (win : ℝ → ℝ → Batch → ℝ) (C K₀ : ℝ) : Prop :=
  ∀ φ s a b, IsZone f φ s a b → K₀ ≤ units n φ s a b →
    Measurable[countField (Ico a b)] (win a b) ∧ MemLp (win a b) 2 (poissonSample (law f) n) ∧
    Var[win a b; poissonSample (law f) n] ≤ C * (law f).real (Icc a b) * n

/-- The bins in `[a,b]` are a statistic of the data there with a small variance, up to an error of
size `r`. The error also counts the bins that go over an end of `[a,b]`. -/
def Good (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (C r a b : ℝ) : Prop :=
  ∃ (Y : Batch → ℝ) (E : (Fin n → ℝ) → ℝ), Measurable[countField (Ico a b)] Y ∧
    MemLp Y 2 (poissonSample (law f) n) ∧
    Var[Y; poissonSample (law f) n] ≤ C * (law f).real (Icc a b) * n ∧ Err (samples f n) E r ∧
    ∀ᵐ X ∂samples f n, ∀ s, Gap.IsBest f D X s → (Gap.cells n s).length = count n X →
      |(inside (Icc a b) s : ℝ) - Y (draw n X)| + 2 * ((min 1 (obs X (Icc a b)) : ℕ) : ℝ) ≤ E X

/-- The bins in `[a,b]` of all best cores, with any number of bins, are at most an error of size `r`. -/
def Small (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (r a b : ℝ) : Prop :=
  ∃ E : (Fin n → ℝ) → ℝ, Err (samples f n) E r ∧ ∀ᵐ X ∂samples f n, ∀ s, Gap.IsBest f D X s →
    (inside (Icc a b) s : ℝ) + 2 * ((min 1 (obs X (Icc a b)) : ℕ) : ℝ) ≤ E X

theorem Small.mono {r r' : ℝ} (h : Small f D n r a b) (hr : r ≤ r') : Small f D n r' a b := by
  obtain ⟨E, h1, h2⟩ := h
  exact ⟨E, h1.mono hr, h2⟩

theorem law_le (hab : a ≤ b) (hφ : 0 ≤ φ) (h : ∀ x ∈ Icc a b, f x ≤ φ) :
    (law f).real (Icc a b) ≤ φ * (b - a) := by
  have h1 : law f (Icc a b) ≤ ENNReal.ofReal (φ * (b - a)) := by
    rw [law, withDensity_apply _ measurableSet_Icc]
    calc ∫⁻ x in Icc a b, ENNReal.ofReal (f x) ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal φ :=
          setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (h x hx)
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hφ]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (sub_nonneg.2 hab)) h1

/-- A core is a list of knots with admissible counts. -/
theorem core_facts {X : Fin n → ℝ} {s : List FreeCuts.Knot} (h : Gap.IsCore D X s) :
    Steps s ∧ Parts.Fits X s := by
  cases s with
  | nil => exact h.elim
  | cons p t => exact ⟨h.1.chain, h.1.count⟩

/-- The case `Y = 0`. -/
theorem Small.good {r : ℝ} (h : Small f D n r a b) (hC : 0 ≤ C) : Good f D n count C r a b := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨fun _ => 0, E, @measurable_const _ _ _ (countField _) _, MemLp.zero, ?_, hE, ?_⟩
  · have h1 : Var[fun _ => (0 : ℝ); poissonSample (law f) n] = 0 := variance_zero _
    rw [h1]; positivity
  · filter_upwards [h] with X hX s hs _
    rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hX s hs

theorem root_nonneg (h : 0 ≤ φ * T) : 0 ≤ root n φ T κ := by
  have := tht_pos; unfold root; positivity

/-- A bound for the root. -/
theorem sqrt_root {B x : ℝ} (hq : 0 < φ * T) (hB : 0 ≤ B)
    (h : x ≤ B ^ 2 * (n * √(φ * T) * tht ^ (2 * κ))) : √x ≤ B * root n φ T κ := by
  have := tht_pos
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hB (root_nonneg hq.le), h.trans (le_of_eq ?_)⟩
  rw [root, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), fourth_sq hq, ← pow_mul,
    mul_comm κ]

theorem two_pow_le (κ : ℕ) : ((1 : ℝ) / 2) ^ κ ≤ tht ^ (2 * κ) := by
  rw [← tht_eight, ← pow_mul]
  exact pow_le_pow_of_le_one tht_pos.le tht_lt.le (by omega)

theorem eta_pow_le (κ : ℕ) : eta ^ (4 * κ) ≤ tht ^ (2 * κ) := by
  refine (pow_le_pow_of_le_one eta_pos.le eta_lt.le (show 3 * κ ≤ 4 * κ by omega)).trans ?_
  rw [pow_mul, eta_three, ← pow_mul]
  exact pow_le_pow_of_le_one tht_pos.le tht_lt.le (by omega)

theorem q_le (h : 0 < φ * T) (h2 : φ * T ≤ 2) : φ * T ≤ 2 * √(φ * T) := by
  nth_rw 1 [← Real.mul_self_sqrt h.le]
  gcongr
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

/-- The slope times the length. -/
theorem IsCell.slope_le (h : IsCell f n φ T κ a b)
    (hs : (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → slo n φ T κ * (y - x) ≤ f y - f x ∧
        f y - f x ≤ 2 * slo n φ T κ * (y - x)) ∨
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → slo n φ T κ * (y - x) ≤ f x - f y ∧
        f x - f y ≤ 2 * slo n φ T κ * (y - x)) : slo n φ T κ * (b - a) ≤ φ := by
  have ha := left_mem_Icc.2 h.lt.le
  have hb := right_mem_Icc.2 h.lt.le
  have := h.low a ha; have := h.low b hb; have := h.top a ha; have := h.top b hb
  have := h.pos
  rcases hs with k | k <;> linarith [(k a ha b hb h.lt.le).1]

/-- Cells with less than one expected observation in the shell: count the observations. -/
theorem cell_few (hf : Density f) (hn : 0 < n) (h : IsCell f n φ T κ a b)
    (hν : n * (φ * T) < 1) : Small f D n (6 * root n φ T κ) a b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ := h.pos
  have hT := h.T_pos
  have hq : 0 < φ * T := mul_pos hφ hT
  have hlen : b - a ≤ T * (1 / 2) ^ κ := by
    rcases h.slope with ⟨rfl, -⟩ | hs
    · simpa using h.len
    · have h1 := h.slope_le hs
      have h2 := slo_mul hn hφ hT κ
      have h3 : √(n * (φ * T)) ≤ 1 := Real.sqrt_le_one.2 hν.le
      have h4 := slo_pos hn hφ hT κ
      have h5 : 2 ^ κ * φ ≤ slo n φ T κ * T := by
        rw [← h2]; exact mul_le_of_le_one_right (by positivity) h3
      refine le_of_mul_le_mul_left ?_ h4
      refine h1.trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 ^ κ by positivity))
      refine h5.trans (le_of_eq ?_)
      rw [one_div_pow]; field_simp
  set ν := n * (φ * (T * (1 / 2) ^ κ))
  have hm : n * (law f).real (Icc a b) ≤ ν := by
    have := law_le h.lt.le hφ.le h.top
    simp only [ν]; gcongr; exact this.trans (by gcongr)
  have hν1 : ν ≤ 1 := by
    refine le_trans ?_ hν.le
    simp only [ν]; gcongr
    exact mul_le_of_le_one_right hT.le (pow_le_one₀ (by norm_num) (by norm_num))
  have h1 := (Parts.obs_few (n := n) hf (measurableSet_Icc (a := a) (b := b)) hm hν1).const_mul
    (show (0 : ℝ) ≤ 3 by norm_num)
  refine ⟨_, h1.mono ?_, ?_⟩
  · have : √(2 * ν) ≤ 2 * root n φ T κ := by
      refine sqrt_root hq two_pos.le ?_
      calc 2 * ν = 2 * n * (φ * T) * (1 / 2) ^ κ := by simp only [ν]; ring
        _ ≤ 2 * n * (2 * √(φ * T)) * tht ^ (2 * κ) := by
            have := two_pow_le κ
            have := q_le hq h.small
            generalize φ * T = q at *
            gcongr
        _ = _ := by ring
    linarith
  · filter_upwards [ae_injective f n] with X hX s hs
    obtain ⟨c1, c2⟩ := core_facts hs.1
    have k1 : (inside (Icc a b) s : ℝ) ≤ obs X (Icc a b) := by
      exact_mod_cast Parts.inside_le_obs hX c1 c2 ordConnected_Icc
    have k2 : ((min 1 (obs X (Icc a b)) : ℕ) : ℝ) ≤ obs X (Icc a b) := by
      exact_mod_cast min_le_right _ _
    linarith

/-- Cells with few units: the envelope. -/
theorem cell_cover (hf : Density f) (hn : 0 < n) (hC₁ : 0 ≤ C₁) (hE : Covers f n C₁)
    (h : IsCell f n φ T κ a b) (hP : (law f).real (Icc a b) ≤ 1 / 2) (hD : Icc a b ⊆ D) {S L M : ℝ}
    (hS : 0 < S) (hS2 : S * (b - a) ≤ 8 * φ)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ S * |x - y|)
    (hL : units n φ S a b ≤ L) (hM : 0 ≤ M) (hlen : b - a ≤ M * (T * tht ^ (2 * κ))) :
    Small f D n ((√(2 * C₁ * (1 + L) * M) + 2 * √(2 * M)) * root n φ T κ) a b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ := h.pos
  have hT := h.T_pos
  have hq : 0 < φ * T := mul_pos hφ hT
  have hab := sub_pos.2 h.lt
  obtain ⟨Y, h1, h2, h3⟩ := hE φ S a b h.lt hφ hS hS2
    (fun x hx => ⟨by linarith [h.low x hx], h.top x hx⟩) hlip hP
  have hu : 0 ≤ units n φ S a b := div_nonneg hab.le (unit_pos hn hφ hS).le
  have hν : n * φ * (b - a) ≤ 2 * M * (n * √(φ * T) * tht ^ (2 * κ)) := by
    calc n * φ * (b - a) ≤ n * φ * (M * (T * tht ^ (2 * κ))) := by gcongr
      _ = n * (φ * T) * (M * tht ^ (2 * κ)) := by ring
      _ ≤ n * (2 * √(φ * T)) * (M * tht ^ (2 * κ)) := by
          have := tht_pos
          have := q_le hq h.small
          generalize φ * T = q at *
          gcongr
      _ = _ := by ring
  have e1 : Err (samples f n) Y (√(2 * C₁ * (1 + L) * M) * root n φ T κ) := by
    have h0 : 0 ≤ 2 * C₁ * (1 + L) * M := by have := hu.trans hL; positivity
    refine .of_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (root_nonneg hq.le)) ?_
    have h4 : C₁ * (1 + units n φ S a b) * (n * φ * (b - a)) ≤
        2 * C₁ * (1 + L) * M * (n * √(φ * T) * tht ^ (2 * κ)) := by
      calc _ ≤ C₁ * (1 + L) * (2 * M * (n * √(φ * T) * tht ^ (2 * κ))) := by
            have := hu.trans hL
            gcongr
        _ = _ := by ring
    refine h2.trans (h4.trans (le_of_eq ?_))
    rw [root, mul_pow, Real.sq_sqrt h0, mul_pow, mul_pow, Real.sq_sqrt hn'.le, fourth_sq hq,
      ← pow_mul, mul_comm κ]
  have hm : n * (law f).real (Icc a b) ≤ 2 * M * (n * √(φ * T) * tht ^ (2 * κ)) := by
    refine le_trans ?_ hν
    rw [mul_assoc]; gcongr
    exact law_le h.lt.le hφ.le h.top
  have e2 := (Parts.obs_one (n := n) hf (measurableSet_Icc (a := a) (b := b)) hm).const_mul
    (show (0 : ℝ) ≤ 2 by norm_num)
  have e3 : √(2 * M * (n * √(φ * T) * tht ^ (2 * κ))) ≤ √(2 * M) * root n φ T κ :=
    sqrt_root hq (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)])
  have hr := root_nonneg (n := n) (κ := κ) hq.le
  refine ⟨_, (e1.add e2 (by positivity) (by positivity)).mono ?_, ?_⟩
  · calc _ ≤ √(2 * C₁ * (1 + L) * M) * root n φ T κ + 2 * (√(2 * M) * root n φ T κ) := by gcongr
      _ = _ := by ring
  · filter_upwards [h3] with X hX s hs
    exact add_le_add (hX D hD s hs) le_rfl

/-- The error in `ZoneCompare`. -/
theorem fuzz_sq (hn : 0 < n) (h : IsCell f n φ T κ a b) (hC₂ : 0 ≤ C₂) :
    C₂ * fuzz n φ (slo n φ T κ) a b * n ≤ (√(24 * C₂) * root n φ T κ) ^ 2 := by
  have hq : 0 < φ * T := mul_pos h.pos h.T_pos
  have h1 := fuzz_le hn h.pos h.T_pos h.small h.lt.le h.len κ
  calc C₂ * fuzz n φ (slo n φ T κ) a b * n ≤ C₂ * (24 * √(φ * T) * tht ^ (2 * κ)) * n := by gcongr
    _ = _ := by
      rw [root, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), fourth_sq hq, ← pow_mul, mul_comm κ]
      ring

/-- A constant is an error of the right size in zones with at least one unit. -/
theorem one_le_root (hn : 0 < n) (h : IsCell f n φ T κ a b) (hZ : IsZone f φ (slo n φ T κ) a b)
    (hK : 1 ≤ units n φ (slo n φ T κ) a b) : 1 ≤ 2 * root n φ T κ := by
  have hq : 0 < φ * T := mul_pos h.pos h.T_pos
  have h1 := units_sq_le hn hZ
  rw [unit_slo hn h.pos h.T_pos] at h1
  have h2 : 1 ≤ units n φ (slo n φ T κ) a b ^ 2 := one_le_pow₀ hK
  have h3 : √1 ≤ 2 * root n φ T κ := by
    refine sqrt_root hq two_pos.le (h2.trans (h1.trans ?_))
    have := tht_pos
    calc n * φ * (T * eta ^ (4 * κ)) = n * (φ * T) * eta ^ (4 * κ) := by ring
      _ ≤ n * (2 * √(φ * T)) * tht ^ (2 * κ) := by
          have := eta_pow_le κ
          have := q_le hq h.small
          have := eta_pos
          generalize φ * T = q at *
          gcongr
      _ ≤ 2 * (n * (2 * √(φ * T)) * tht ^ (2 * κ)) := by
          have : 0 ≤ n * (2 * √(φ * T)) * tht ^ (2 * κ) := by positivity
          linarith
      _ = _ := by ring
  rwa [Real.sqrt_one] at h3

/-- Cells with many units. -/
theorem cell_zone (hf : Density f) (hn : 0 < n) (hC₂ : 0 ≤ C₂)
    (hV : Varies f n win C K₀) (hc : Compares f D n count win C₂ K₀)
    (h : IsCell f n φ T κ a b) (hP : (law f).real (Icc a b) ≤ 1 / 2)
    (hZ : IsZone f φ (slo n φ T κ) a b) (hK : K₀ ≤ units n φ (slo n φ T κ) a b)
    (hK1 : 1 ≤ units n φ (slo n φ T κ) a b) :
    Good f D n count C ((√(24 * C₂) + 4) * root n φ T κ) a b := by
  have := hf.prob_samples n
  have hr := root_nonneg (n := n) (κ := κ) (mul_pos h.pos h.T_pos).le
  obtain ⟨v1, v2, v3⟩ := hV φ _ a b hZ hK
  obtain ⟨E, e1, e2, e3⟩ := hc φ _ a b hZ hP hK
  have k1 : Err (samples f n) E (√(24 * C₂) * root n φ T κ) :=
    .of_sq e1 (by positivity) (e2.trans (fuzz_sq hn h hC₂))
  have k2 := one_le_root hn h hZ hK1
  have k3 : Err (samples f n) (fun _ => (2 : ℝ)) (4 * root n φ T κ) := by
    refine .of_sq (memLp_const 2) (by positivity) ?_
    simp only [integral_const, probReal_univ, one_smul]
    exact pow_le_pow_left₀ two_pos.le (by linarith) 2
  refine ⟨win a b, _, v1, v2, v3, (k1.add k3 (by positivity) (by positivity)).mono
    (le_of_eq (by ring)), ?_⟩
  filter_upwards [e3] with X hX s hs hl
  have h1 : ((min 1 (obs X (Icc a b)) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
  linarith [hX s hs hl]

/-- **The kinds of cells.** All best cores have few bins in the cell, or it is a zone with many
units. The constant depends on `C₁` and `K₀` only. -/
theorem cell_cases (hC₁ : 0 ≤ C₁) (hK₀ : 1 ≤ K₀) : ∃ B : ℝ, 0 < B ∧
    ∀ (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ), Density f → 0 < n → Covers f n C₁ → ∀ φ T κ a b,
      IsCell f n φ T κ a b → (law f).real (Icc a b) ≤ 1 / 2 → Icc a b ⊆ D →
        Small f D n (B * root n φ T κ) a b ∨
        IsZone f φ (slo n φ T κ) a b ∧ K₀ ≤ units n φ (slo n φ T κ) a b := by
  set B₁ := √(2 * C₁ * (1 + 1) * 1) + 2 * √(2 * 1)
  set B₂ := √(2 * C₁ * (1 + 2 * K₀) * K₀) + 2 * √(2 * K₀)
  have p1 : 0 ≤ B₁ := by positivity
  have p2 : 0 ≤ B₂ := by positivity
  refine ⟨6 + B₁ + B₂, by positivity, ?_⟩
  intro f D n hf hn hE φ T κ a b h hP hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ := h.pos
  have hT := h.T_pos
  have hr := root_nonneg (n := n) (κ := κ) (mul_pos hφ hT).le
  have up {B' : ℝ} (hB : B' ≤ 6 + B₁ + B₂) (hg : Small f D n (B' * root n φ T κ) a b) :
      Small f D n ((6 + B₁ + B₂) * root n φ T κ) a b := hg.mono (by gcongr)
  rcases lt_or_ge (n * (φ * T)) 1 with hν | hν
  · exact .inl <| up (by linarith) (cell_few hf hn h hν)
  have hab := sub_pos.2 h.lt
  rcases h.slope with ⟨rfl, hs⟩ | hs
  · have hs0 := slo_pos hn hφ hT 0
    refine .inl <| up (B' := B₁) (by linarith) (cell_cover hf hn hC₁ hE h hP hD hs0 ?_ hs ?_ zero_le_one ?_)
    · have h1 := slo_mul hn hφ hT 0
      have h2 : 1 ≤ √(n * (φ * T)) := Real.one_le_sqrt.2 hν
      have h3 : slo n φ T 0 * T ≤ φ := by
        rw [pow_zero, one_mul] at h1
        refine le_trans ?_ h1.le
        exact le_mul_of_one_le_right (by positivity) h2
      have : slo n φ T 0 * (b - a) ≤ slo n φ T 0 * T := by gcongr; exact h.len
      linarith
    · rw [units, unit_slo hn hφ hT, div_le_one (by simpa using hT)]
      simpa using h.len
    · simpa using h.len
  · have hs0 := slo_pos hn hφ hT κ
    have h1 := h.slope_le hs
    have hZ : IsZone f φ (slo n φ T κ) a b := by
      refine ⟨h.lt, hs0, fun x hx => by linarith [h.low x hx], h.top, hs.imp (fun k => ?_) fun k => ?_⟩
      all_goals
        intro x hx y hy hxy
        refine ⟨(k x hx y hy hxy).1, (k x hx y hy hxy).2.trans ?_⟩
        have := mul_nonneg hs0.le (sub_nonneg.2 hxy)
        nlinarith
    rcases lt_or_ge (units n φ (slo n φ T κ) a b) K₀ with hK | hK
    · refine .inl <| up (B' := B₂) (by linarith) (cell_cover (S := 2 * slo n φ T κ) hf hn hC₁ hE h hP hD
        (by positivity) (by nlinarith) ?_
        ((units_two hn hφ hs0 h.lt.le).trans (by linarith)) (by linarith) ?_)
      · have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
            |f x - f y| ≤ 2 * slo n φ T κ * (y - x) := by
          intro x hx y hy hxy
          have h2 := mul_nonneg hs0.le (sub_nonneg.2 hxy)
          rcases hs with k | k <;> obtain ⟨k1, k2⟩ := k x hx y hy hxy
          · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact k2
          · rw [abs_of_nonneg (by linarith)]; exact k2
        intro x hx y hy
        rcases le_total x y with hxy | hxy
        · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]; exact key x hx y hy hxy
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]; exact key y hy x hx hxy
      · have hu := unit_pos hn hφ hs0
        rw [units, div_lt_iff₀ hu, unit_slo hn hφ hT] at hK
        refine hK.le.trans ?_
        gcongr
        exact eta_pow_le κ
    · exact .inr ⟨hZ, hK⟩

/-- **One cell.** The constant depends on the constants in the hypotheses only. -/
theorem cell_ok (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK₀ : 1 ≤ K₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ)
      (win : ℝ → ℝ → Batch → ℝ), Density f → 0 < n → Covers f n C₁ → Varies f n win C K₀ →
      Compares f D n count win C₂ K₀ → ∀ φ T κ a b, IsCell f n φ T κ a b →
        (law f).real (Icc a b) ≤ 1 / 2 → Icc a b ⊆ D →
          Good f D n count C (B * root n φ T κ) a b := by
  obtain ⟨B, hB, H⟩ := cell_cases hC₁ hK₀
  refine ⟨B + (√(24 * C₂) + 4), by positivity, ?_⟩
  intro f D n count win hf hn hE hV hc φ T κ a b h hP hD
  have hr := root_nonneg (n := n) (κ := κ) (mul_pos h.pos h.T_pos).le
  rcases H f D n hf hn hE φ T κ a b h hP hD with h1 | ⟨hZ, hK⟩
  · refine (h1.mono ?_).good hC
    gcongr
    linarith [Real.sqrt_nonneg (24 * C₂)]
  · obtain ⟨Y, E, g1, g2, g3, g4, g5⟩ := cell_zone hf hn hC₂ hV hc h hP hZ hK (hK₀.trans hK)
    exact ⟨Y, E, g1, g2, g3, g4.mono (mul_le_mul_of_nonneg_right (by linarith) hr), g5⟩

end TameBins.Zone.Cell

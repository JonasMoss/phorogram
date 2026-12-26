module

public import CantorBins.SlowStep
public import CantorBins.SlowStable
import Mathlib.Tactic

/-!
# The next stage

A stage has a slope `h > 0`, a level `β` below which the slope will be changed, and a tolerance
`e`: all later densities are within `e` of `dens h`. The tolerance is chosen after the slope, so it
can serve any requirement `Q K`. The next slope is a step with a large `J`. Between the two stages
there is the slope `t`, which is zero on many short intervals. It has a tolerance and a requirement
`Q' K` of its own, chosen before the next level.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins

/-- A slope with finitely many pieces and a continuous derivative. -/
structure Nice (h : ℝ → ℝ) : Prop where
  slope : Slope h
  smooth : ContDiff ℝ 1 h
  germs : Germs h

/-- An interval in [0,1] on which the slope is zero is shorter than `r`. -/
def Short (r : ℝ) (t : ℝ → ℝ) : Prop :=
  ∀ b c : ℝ, 0 ≤ b → c ≤ 1 → (∀ x ∈ Icc b c, t x = 0) → c - b < r

/-- The slope, the level and the tolerance. -/
structure Stage where
  h : ℝ → ℝ
  β : ℝ
  e : ℝ

/-- What holds at the stage `K`. -/
structure Good (B : ℝ) (M : ℕ → ℝ) (Q : ℕ → (ℝ → ℝ) → Prop) (K : ℕ) (s : Stage) : Prop where
  smooth : ContDiff ℝ 1 s.h
  germs : Germs s.h
  pos : ∀ x, 0 < s.h x
  le : ∀ x, s.h x ≤ B * (1 - (1 / 2) ^ (K + 1))
  level : 0 < s.β
  level_le : s.β ≤ (1 / 2) ^ K
  level_wave : 2 * s.β * M K ≤ B * (1 / 2) ^ (K + 2)
  tol : 0 < s.e
  req : ∀ f, Around (dens s.h) s.e f → Q K f

/-- What holds between two stages. -/
structure Link (B : ℝ) (η r : ℕ → ℝ) (Q' : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop) (K : ℕ) (s s' : Stage)
    (t : ℝ → ℝ) (δ : ℝ) : Prop where
  change : ∀ x, |s'.h x - s.h x| ≤ B * (1 / 2) ^ (K + 2)
  prim_le : ∀ x ∈ Icc (0 : ℝ) 1, |prim s'.h x - prim s.h x| ≤ (s.e - s'.e) / 2
  tol_le : s'.e ≤ s.e
  frozen : ∀ x, 2 * s.β ≤ s.h x → s'.h x = s.h x
  level_le : s'.β ≤ s.β
  bad : volume.real {x ∈ Icc (0 : ℝ) 1 | s.h x ≤ s.β ∧ ¬ s'.h x ≤ s'.β} ≤ η K
  top : ∀ b c : ℝ, 0 ≤ b → c ≤ 1 → r K ≤ c - b → ∃ x ∈ Icc b c, 2 * s'.β ≤ s'.h x
  nice : Nice t
  short : Short (r K) t
  mid : ∀ x ∈ Icc (0 : ℝ) 1, |prim s'.h x - prim t x| + s'.e / 2 ≤ δ / 2
  req' : ∀ f, Around (dens t) δ f → Q' K t f
  zero : ∀ x, t x = 0 → s'.h x ≤ s'.β
  small : volume.real {x ∈ Icc (0 : ℝ) 1 | t x ≠ 0 ∧ s'.h x < 2 * s'.β} ≤ η K

theorem unit_fin {P : ℝ → Prop} : volume {x ∈ Icc (0 : ℝ) 1 | P x} ≠ ∞ :=
  ((measure_mono (sep_subset (Icc (0 : ℝ) 1) _)).trans_lt
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

theorem unit_mono {P P' : ℝ → Prop} (h : ∀ x ∈ Icc (0 : ℝ) 1, P x → P' x) :
    volume.real {x ∈ Icc (0 : ℝ) 1 | P x} ≤ volume.real {x ∈ Icc (0 : ℝ) 1 | P' x} :=
  measureReal_mono (fun x hx => ⟨hx.1, h x hx.1 hx.2⟩) unit_fin

/-- Small positive values are rare. -/
theorem small_level {t : ℝ → ℝ} (ht : Continuous t) (h0 : ∀ x, 0 ≤ t x) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ volume.real {x ∈ Icc (0 : ℝ) 1 | t x ≠ 0 ∧ t x < b} ≤ ε := by
  let A : ℕ → Set ℝ := fun j => {x ∈ Icc (0 : ℝ) 1 | t x ≠ 0 ∧ t x < 1 / ((j : ℝ) + 1)}
  have hA j : NullMeasurableSet (A j) volume := by
    have h1 : MeasurableSet {x | t x ≠ 0} := (isOpen_ne_fun ht continuous_const).measurableSet
    have h2 : MeasurableSet {x | t x < 1 / ((j : ℝ) + 1)} :=
      (isOpen_lt ht continuous_const).measurableSet
    exact ((measurableSet_Icc (a := (0 : ℝ)) (b := 1)).inter (h1.inter h2)).nullMeasurableSet
  have hm : Antitone A := fun i j hij x hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
          linarith))⟩
  have h1 := tendsto_measure_iInter_atTop hA hm ⟨0, unit_fin⟩
  have h2 : ⋂ j, A j = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h3 := fun j => mem_iInter.1 hx j
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt ((h0 x).lt_of_ne (h3 0).2.1.symm)
    exact lt_asymm hj (h3 j).2.2
  rw [h2, measure_empty] at h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h3
  obtain ⟨j, hj⟩ := (h3.eventually_le_const hε).exists
  exact ⟨1 / (j + 1), by positivity, hj⟩

theorem cut_eq_one {s : ℝ} (h : cut s = 1) : s ≤ 1 := by
  by_contra! h1
  have h2 : 0 < pos2 (s - 1) := by
    rw [pos2_of_nonneg (by linarith)]; exact pow_pos (by linarith) 2
  rw [cut] at h
  rcases le_total (1 - pos2 (s - 1)) 0 with h3 | h3
  · rw [pos2_of_nonpos h3] at h; exact zero_ne_one h
  · rw [pos2_of_nonneg h3] at h; nlinarith

variable {B : ℝ} {M η r : ℕ → ℝ} {Q : ℕ → (ℝ → ℝ) → Prop} {Q' : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop}
  {K : ℕ} {s : Stage}

/-- **The next stage exists.** -/
theorem next_stage (hB : 0 < B) (hB4 : B ≤ 1 / 4) (hη : ∀ K, 0 < η K) (hr : ∀ K, 0 < r K)
    {u : ℕ → ℝ → ℝ}
    (hu : ∀ K, Wave (η K) (u K) (M K))
    (hQ : ∀ K h, Nice h → (∀ x, 0 < h x) → ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around (dens h) δ f → Q K f)
    (hQ' : ∀ (K : ℕ) t, Nice t → Short (r K) t →
      ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around (dens t) δ f → Q' K t f)
    (hs : Good B M Q K s) : ∃ s' t δ, Good B M Q (K + 1) s' ∧ Link B η r Q' K s s' t δ := by
  obtain ⟨h, β, e⟩ := s
  obtain ⟨hd, hg, h0, hle, hβ, hβ1, hβM, he, -⟩ := hs
  simp only at hd hg h0 hle hβ hβ1 hβM he
  have h0' x := (h0 x).le
  have hM K : 0 ≤ M K := (abs_nonneg _).trans ((hu K).le 0)
  have two_step : B * (1 - (1 / 2) ^ (K + 1)) + B * (1 / 2) ^ (K + 2) =
      B * (1 - (1 / 2) ^ (K + 1 + 1)) := by ring
  -- the slope of any step is good
  have nice {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (J : ℕ) : Nice (step h β a (u K) J) ∧
      ∀ x, step h β a (u K) J x ≤ B * (1 - (1 / 2) ^ (K + 1 + 1)) := by
    have k1 x : step h β a (u K) J x ≤ B * (1 - (1 / 2) ^ (K + 1 + 1)) := by
      have := (abs_le.1 ((step_change (J := J) (hu K) hβ ha ha1 (h0' x)).trans hβM)).2
      linarith [hle x]
    refine ⟨⟨⟨(step_smooth (hu K) hd).continuous, fun x => ?_, fun x => (k1 x).trans ?_⟩,
      step_smooth (hu K) hd, step_germs (hu K) hg⟩, k1⟩
    · exact (mul_nonneg (by linarith) (h0' x)).trans (step_ge (hu K) ha (h0' x))
    · have : 0 < B * (1 / 2) ^ (K + 1 + 1) := by positivity
      linarith
  -- the wave length, the middle slope and its tolerance
  obtain ⟨J₀, hJ₀⟩ := step_prim (hu K) hd β (show 0 < e / 8 by linarith)
  obtain ⟨J₁, hJ₁⟩ := exists_nat_one_div_lt (hr K)
  set J := max J₀ (J₁ + 1)
  have hJ : 1 ≤ J := le_max_of_le_right (by omega)
  have hJK : 1 / (J : ℝ) ≤ r K := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast le_max_right J₀ (J₁ + 1))).trans hJ₁.le
  set t := step h β 1 (u K) J with ht
  have ht0 := (nice zero_le_one le_rfl J).1
  have hshort : Short (r K) t := fun b c _ _ hz => by
    by_contra! h1
    obtain ⟨x, hx, h2⟩ := exists_top (hu K) hJ (hJK.trans h1)
    exact ((h0 x).trans_le (step_up zero_le_one (h0' x) h2)).ne' (hz x hx)
  obtain ⟨δ, hδ, hreq⟩ := hQ' K t ht0 hshort
  -- the next level
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc (0 : ℝ) 1, m ≤ h x := by
    obtain ⟨x₀, -, h1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
      hd.continuous.continuousOn
    exact ⟨h x₀, h0 x₀, fun x hx => h1 hx⟩
  obtain ⟨b, hb, hbs⟩ := small_level ht0.slope.cont ht0.slope.nonneg (hη K)
  have hM1 := hM K
  have hM2 := hM (K + 1)
  obtain ⟨β', hβ', c1, c2, c3, c4, c5, c6⟩ : ∃ β' : ℝ, 0 < β' ∧ β' ≤ β ∧ β' ≤ m / 2 ∧
      β' ≤ (1 / 2) ^ (K + 1) ∧ β' ≤ B * (1 / 2) ^ (K + 1 + 2) / (2 * (M (K + 1) + 1)) ∧
      β' ≤ b / 2 ∧ β' ≤ δ / (16 * (M K + 1)) := by
    refine ⟨min β (min (m / 2) (min ((1 / 2) ^ (K + 1)) (min
      (B * (1 / 2) ^ (K + 1 + 2) / (2 * (M (K + 1) + 1))) (min (b / 2) (δ / (16 * (M K + 1))))))),
      by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  set ρ := β' / β
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one hβ).2 c1
  have hρβ : ρ * β = β' := div_mul_cancel₀ _ hβ.ne'
  set h' := step h β (1 - ρ) (u K) J with hh'
  obtain ⟨n1, n2⟩ := nice (a := 1 - ρ) (by linarith) (by linarith) J
  have p' x : 0 < h' x :=
    (mul_pos (by linarith) (h0 x)).trans_le (step_ge (hu K) (by linarith) (h0' x))
  obtain ⟨δ', hδ', hreq'⟩ := hQ (K + 1) h' n1 p'
  have hup {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h1 : 0 ≤ u K (J * x)) : 2 * β' ≤ h' x := by
    have := step_up (a := 1 - ρ) (β := β) (J := J) (by linarith) (h0' x) h1
    linarith [hmin x hx]
  refine ⟨⟨h', β', min (min (e / 2) (δ / 2)) δ'⟩, t, δ, ?_, ?_⟩
  · refine ⟨n1.smooth, n1.germs, p', n2, hβ', c3, ?_, by positivity,
      fun f hf => hreq' f (hf.mono (min_le_right _ _))⟩
    rw [le_div_iff₀ (by positivity)] at c4
    simp only
    linarith
  · have e1 : min (min (e / 2) (δ / 2)) δ' ≤ e / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : min (min (e / 2) (δ / 2)) δ' ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨fun x => ?_, fun x hx => ?_, ?_, fun x hx => step_frozen hβ hx, c1, ?_, ?_, ht0, hshort,
      fun x hx => ?_, hreq, fun x hx => ?_, ?_⟩
    · exact (step_change (hu K) hβ (by linarith) (by linarith) (h0' x)).trans hβM
    · have := hJ₀ J (le_max_left _ _) (1 - ρ) (by linarith) (by linarith) x hx
      simp only at this ⊢
      linarith
    · simp only; linarith
    · refine (measureReal_mono ?_ unit_fin).trans ((hu K).bad J hJ)
      rintro x ⟨hx, h1, h2⟩
      refine ⟨hx, fun h3 => h2 ?_⟩
      simp only
      rw [hh', step_low hβ h1 h3, ← hρβ]
      nlinarith
    · intro b c hb hc hbc
      obtain ⟨x, hx, h2⟩ := exists_top (hu K) hJ (hJK.trans hbc)
      exact ⟨x, hx, hup ⟨hb.trans hx.1, hx.2.trans hc⟩ h2⟩
    · have h1 := (step_two (J := J) (hu K) hd h0' hβ hρ.le).2 x hx
      have h2 : ρ * (2 * β * M K) = 2 * β' * M K := by rw [← hρβ]; ring
      rw [h2] at h1
      rw [le_div_iff₀ (by positivity)] at c6
      simp only
      linarith
    · -- a zero of the middle slope
      have h1 : cut (h x / β) * u K (J * x) = -1 := by
        have h2 := (mul_eq_zero.1 hx).resolve_left (h0 x).ne'
        linarith
      have h3 := (hu K).ge (J * x)
      have h4 := cut_nonneg (h x / β)
      have h5 := cut_le (h x / β)
      have h6 : cut (h x / β) = 1 := by nlinarith
      have h7 := (div_le_one hβ).1 (cut_eq_one h6)
      simp only
      rw [hh', step, h1, ← hρβ]
      nlinarith
    · refine (measureReal_mono ?_ unit_fin).trans hbs
      rintro x ⟨hx, h1, h2⟩
      refine ⟨hx, h1, ?_⟩
      simp only at h2
      by_cases h3 : 0 ≤ u K (J * x)
      · exact absurd (hup hx h3) (not_le.2 h2)
      · have h4 : 0 ≤ h x * (cut (h x / β) * -u K (J * x)) :=
          mul_nonneg (h0' x) (mul_nonneg (cut_nonneg _) (by linarith))
        have h5 : h' x = t x + ρ * (h x * (cut (h x / β) * -u K (J * x))) := by
          simp only [hh', ht, step]; ring
        have := mul_nonneg hρ.le h4
        linarith

/-- **The first stage** has a constant slope. -/
theorem first_stage (hB : 0 < B) (hB4 : B ≤ 1 / 4) (hM : 0 ≤ M 0)
    (hQ : ∀ K h, Nice h → (∀ x, 0 < h x) → ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around (dens h) δ f → Q K f) :
    ∃ s, Good B M Q 0 s ∧ ∀ x, s.h x ≤ s.β := by
  obtain ⟨β, hβ, c1, c2, c3⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ β ≤ B / 2 ∧
      β ≤ B / 4 / (2 * (M 0 + 1)) :=
    ⟨min 1 (min (B / 2) (B / 4 / (2 * (M 0 + 1)))), by positivity, by simp⟩
  obtain ⟨δ, hδ, h⟩ := hQ 0 (fun _ => β) ⟨⟨continuous_const, fun _ => hβ.le, fun _ => by linarith⟩,
    contDiff_const, germs_const β⟩ fun _ => hβ
  refine ⟨⟨fun _ => β, β, δ⟩, ⟨contDiff_const, germs_const β, fun _ => hβ, fun _ => ?_, hβ, ?_, ?_,
    hδ, h⟩, fun _ => le_rfl⟩
  · simp only; linarith
  · simpa using c1
  · rw [le_div_iff₀ (by positivity)] at c3
    simp only
    linarith

end CantorBins

module
public import GridCounts.JumpMoment
import Mathlib.Tactic

/-! # Mean and tail of the signed-price count difference

For oracle/notes/ratio-one-general.md §1, hypothesis (J). Keep the
natural length explicit in both directions of the comparison. The
stationary boundary term is independent of the length.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


variable {k : ℕ} {u h R ε : ℝ}

def lineBinsGap (k : ℕ) (u h : ℝ) (p : Path × Path) : ℝ :=
  (lineBins k u (-h) p:ℝ) - (lineBins k u h p:ℝ)

theorem lineBinsGap_nonneg (hk : 0 < k) (hu : 0 < u) (hh : 0 < h) (p : Path × Path) :
    0 ≤ lineBinsGap k u h p := by
  obtain ⟨x,hx,hx',hx''⟩ := lineBins_attained hk hu (-h) p
  obtain ⟨y,hy,hy',hy''⟩ := lineBins_attained hk hu h p
  have hp : linePrice u (-h) < linePrice u h :=
    mul_lt_mul_of_pos_right (neg_lt_self hh) (by positivity)
  exact sub_nonneg.mpr (Nat.cast_le.mpr
    (hx''.count_antitone hy'' (hx.trans hy.symm) (hx'.trans hy'.symm) hp))

theorem measurable_lineBinsGap (hk : 0 < k) (hu : 0 < u) (h : ℝ) :
    Measurable (lineBinsGap k u h) := by
  have hm (β) := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_lineBins hk hu β)
  exact (hm (-h)).sub (hm h)

theorem integrable_lineBinsGap (hk : 0 < k) (hu : 0 < u) (h : ℝ) :
    Integrable (lineBinsGap k u h) lineLaw :=
  (integrable_lineBins hk hu (-h)).sub (integrable_lineBins hk hu h)

theorem lineBinsGap_mean :
    ∃ D > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ h : ℝ, |h| ≤ 1 → ∀ k : ℕ, 0 < k →
      |(∫ p, lineBinsGap k u h p ∂lineLaw) - (k:ℝ)*u *
          ((u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h) - latticePsi (u^3) h)) *
            (1/u)^((1:ℝ)/5)| ≤ D * (1/u)^((1:ℝ)/5) := by
  obtain ⟨B,hB,hm⟩ := line_mean
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hm] with u hu hm h hh k hk
  change 0 < u at hu
  have hs : u * (u^3)^(-(4:ℝ)/15) * (1/u)^((1:ℝ)/5) = 1 := by
    rw [← rpow_natCast_mul hu.le,one_div,inv_rpow hu.le,← rpow_neg hu.le,
      mul_assoc,← rpow_add hu]
    norm_num [rpow_neg_one,hu.ne']
  have he (t : ℝ) :
      (k:ℝ)*u*((u^3)^(-(4:ℝ)/15)*t)*(1/u)^((1:ℝ)/5) = k*t := by
    calc
      _ = k*t*(u * (u^3)^(-(4:ℝ)/15) * (1/u)^((1:ℝ)/5)) := by ring
      _ = _ := by rw [hs,mul_one]
  unfold lineBinsGap
  rw [he,integral_sub (integrable_lineBins hk hu _) (integrable_lineBins hk hu _)]
  have hmn := abs_le.mp (hm (-h) (by rwa [abs_neg]) k hk)
  have hpl := abs_le.mp (hm h hh k hk)
  rw [abs_le]
  constructor <;> linarith only [hmn.1,hmn.2,hpl.1,hpl.2]

theorem lineBinsGap_markov (hk : 0 < k) (hu : 0 < u) (hh : 0 < h) (hR : 0 < R)
    (hε : 0 < ε) (hmean : (∫ p, lineBinsGap k u h p ∂lineLaw) ≤ ε*(ε*R*(1/u)^((1:ℝ)/5))) :
    lineLaw.real {p | ε*R*(1/u)^((1:ℝ)/5) < lineBinsGap k u h p} ≤ ε := by
  let t := ε*R*(1/u)^((1:ℝ)/5)
  let E := {p | t < lineBinsGap k u h p}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_lineBinsGap hk hu h)
  apply le_of_mul_le_mul_right _ (show 0 < t by unfold t; positivity)
  rw [← smul_eq_mul,← integral_indicator_const t hE]
  refine le_trans (integral_mono ((integrable_const t).indicator hE)
    (integrable_lineBinsGap hk hu h) ?_) hmean
  intro p
  by_cases hp : p ∈ E
  · rw [indicator_of_mem hp]
    exact le_of_lt hp
  rw [indicator_of_notMem hp]
  exact lineBinsGap_nonneg hk hu hh p

/-- The second moment of the cheaper path controls the first moment
lost on a rare event. The coefficient C is independent of R. -/
theorem lineBinsGap_control :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ h : ℝ, |h| ≤ 1 → ∀ R : ℝ, 1 ≤ R →
      ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ 2*R → ∀ ε : ℝ, 0 < ε →
      lineLaw.real {p | ε*R*(1/u)^((1:ℝ)/5) < lineBinsGap k u h p} ≤ ε →
      (∫ p, lineBinsGap k u h p ∂lineLaw) ≤ (ε + √ε*C)*R*(1/u)^((1:ℝ)/5) := by
  obtain ⟨B,hB,hm⟩ := jump_second_cells
  refine ⟨3*√B,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hm] with u hu hm h hh R hR k hk hku ε hε hp
  change 0 < u at hu
  let s := (1/u)^((1:ℝ)/5)
  have hs : 0 < s := by unfold s; positivity
  have hR' := zero_lt_one.trans_le hR
  let E := {p | ε*R*s < lineBinsGap k u h p}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_lineBinsGap hk hu h)
  let K := fun p => (lineBins k u (-h) p:ℝ)
  have hi : Integrable K lineLaw := integrable_lineBins hk hu _
  obtain ⟨hi',he⟩ := hm (-h) (by rwa [abs_neg]) k ⌈2*R⌉₊ hk (hku.trans (Nat.le_ceil _))
  have h₂ : (∫ p, (K p)^2 ∂lineLaw) ≤ (3*√B*R*s)^2 := by
    have hr : (⌈2*R⌉₊:ℝ) ≤ 3*R :=
      (Nat.ceil_lt_add_one (show 0 ≤ 2*R by positivity)).le.trans (by linarith only [hR])
    refine he.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2) hB.le)
        (sq_nonneg s)).trans_eq ?_)
    simp only [mul_pow,sq_sqrt hB.le]
    ring
  have hh₂ := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr hi'
  have ht : (∫ p, E.indicator K p ∂lineLaw) ≤ √ε*(3*√B*R*s) := by
    simpa using cell_moment (c := 0) (d := 0) (B := 3*√B*R*s) hε.le
      (by positivity) hE (by simpa [E,s] using hp) hh₂ h₂
  have hdom (p) : lineBinsGap k u h p ≤ ε*R*s + E.indicator K p := by
    by_cases hmem : p ∈ E
    · rw [indicator_of_mem hmem,add_comm]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    rw [indicator_of_notMem hmem,add_zero]
    exact le_of_not_gt hmem
  refine (integral_mono (integrable_lineBinsGap hk hu h)
    ((integrable_const _).add (hi.indicator hE)) hdom).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hi.indicator hE),integral_const,probReal_univ,one_smul]
  exact (add_le_add_right ht _).trans_eq (by unfold s; ring)

end OracleCount.GridCone

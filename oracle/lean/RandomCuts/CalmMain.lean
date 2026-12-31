import RandomCuts.CalmBound
import Mathlib.Tactic

/-! # One bound for greedy splitting with any number of candidates

`greedy_bounded` is part (b) of the theorem in oracle/notes/why-cart-fails.md for M random candidates.
`cart_mean` in `CartMain` is the contrast: with cuts chosen from the data the cost per length tends to
infinity with M, even with the best pruning. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
variable {m M : ℕ} {l : ℝ}

theorem calm_total (hl : 0 < l) (d : ℕ) : total (m+3) l ≤
    ENNReal.ofReal (1 + l/12 + (3/4)^d*(l^3/12) + rateC*(8*wave)*l) := by
  have K0 := rateC_nonneg
  have w0 := wave_nonneg
  have fm : Measurable fun q : Tree (Fin (m+3) → ℝ) × Path => ENNReal.ofReal (final q.2 q.1 0 l) :=
    (final_meas measurable_snd measurable_fst measurable_const measurable_const).ennreal_ofReal
  have sw : total (m+3) l = ∫⁻ W : Path, (∫⁻ V, ENNReal.ofReal (final W V 0 l) ∂cutLaw (m+3)) ∂wiener :=
    lintegral_lintegral_swap fm.aemeasurable
  have um : Measurable fun W : Path => upTo W 0 l (l-0) := by
    have h1 : Measurable fun q : Path × ℝ => ∫⁻ s : ℝ in Ioc (1/2) (l-0), rate q.1 q.2 s := rate_meas'.lintegral_prod_right'
    exact h1.lintegral_prod_right'
  have sq := inc_sq le_rfl hl
  have i : Integrable (fun W : Path => plain W ((3/4)^d) 0 l) wiener :=
    (sq.1.add (integrable_const ((l-0)/12))).add (integrable_const ((3/4)^d*((l-0)^3/12)))
  have e : ∫ W : Path, plain W ((3/4)^d) 0 l ∂wiener = 1 + l/12 + (3/4)^d*(l^3/12) := by
    have e1 : ∀ W : Path, plain W ((3/4)^d) 0 l = (W l - W 0)^2/(l-0) + (l/12 + (3/4)^d*(l^3/12)) := fun W => by
      unfold plain; rw [sub_zero]; ring
    simp only [e1]
    rw [integral_add sq.1 (integrable_const _), sq.2, integral_const, probReal_univ, one_smul]; ring
  rw [sw]
  calc _ ≤ ∫⁻ W : Path, (ENNReal.ofReal (plain W ((3/4)^d) 0 l) + ENNReal.ofReal rateC * upTo W 0 l (l-0)) ∂wiener := by
        refine lintegral_mono fun W => le_trans ?_ (rounds (m := m) W d le_rfl hl)
        refine lintegral_mono_ae (inside_ae.mono fun V hV => ENNReal.ofReal_le_ofReal ?_)
        exact ciInf_le (f := fun d => greedy W d V 0 l) ⟨0, by rintro _ ⟨d, rfl⟩; exact greedy_nonneg d hV hl⟩ d
    _ ≤ ENNReal.ofReal (1 + l/12 + (3/4)^d*(l^3/12)) + ENNReal.ofReal rateC * (ENNReal.ofReal (8*wave) * ENNReal.ofReal l) := by
        rw [lintegral_add_right _ (um.const_mul _), lintegral_const_mul _ um,
          ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun W => plain_nonneg (by positivity) hl), e]
        gcongr
        exact upTo_mean _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul K0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

theorem calm_mean (hl : 0 < l) : meanCost (m+3) l ≤ 1 + (1/12 + rateC*(8*wave))*l := by
  have K0 := rateC_nonneg
  have w0 := wave_nonneg
  have h (d : ℕ) : meanCost (m+3) l ≤ 1 + l/12 + (3/4)^d*(l^3/12) + rateC*(8*wave)*l := by
    rw [(mean_ok hl).1]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (calm_total hl d)
  have t : Tendsto (fun d : ℕ => 1 + l/12 + (3/4:ℝ)^d*(l^3/12) + rateC*(8*wave)*l) atTop
      (𝓝 (1 + l/12 + 0*(l^3/12) + rateC*(8*wave)*l)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).const_add _).add_const _
  exact (ge_of_tendsto' t h).trans_eq (by ring)

/-- One number of candidates. -/
theorem single_bounded (hM : 1 ≤ M) : ∃ C, ∀ l, 1 ≤ l → meanCost M l ≤ C*l := by
  obtain ⟨C, _, h⟩ := random_cuts_constant hM
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h.eventually_lt_const (lt_add_one C))
  refine ⟨max (C+1) (X^3/12+1), fun l hl => ?_⟩
  have l0 : 0 < l := by linarith
  rcases le_total X l with h1 | h1
  · exact ((div_lt_iff₀ l0).1 (hX l h1)).le.trans (by gcongr; exact le_max_left _ _)
  · have X0 : 0 < X := l0.trans_le h1
    have h2 : meanCost M l ≤ l^3/12+1 := by
      rw [(mean_ok l0).1]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_ok l0).2
    have h3 : l^3/12+1 ≤ X^3/12+1 := by gcongr
    calc _ ≤ (X^3/12+1)*1 := by linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Greedy splitting with known slope does not suffer from more cuts.** In the Brownian model with slope one
every bin gets M independent uniform candidate cuts, and greedy splitting uses the best of them as long as it
lowers the cost. One constant C bounds the mean cost per length for every M ≥ 1 and every length l ≥ 1. -/
theorem greedy_bounded : ∃ C, ∀ M, 1 ≤ M → ∀ l, 1 ≤ l → meanCost M l ≤ C*l := by
  obtain ⟨C1, h1⟩ := single_bounded le_rfl
  obtain ⟨C2, h2⟩ := single_bounded one_le_two
  set C3 := 1 + (1/12 + rateC*(8*wave))
  refine ⟨max C1 (max C2 C3), fun M hM l hl => ?_⟩
  have l0 : 0 ≤ l := by linarith
  rcases (show M = 1 ∨ M = 2 ∨ ∃ m, M = m+3 by
    rcases Nat.lt_or_ge M 3 with h | h
    · omega
    · exact .inr (.inr (Nat.exists_eq_add_of_le' h))) with rfl | rfl | ⟨m, rfl⟩
  · exact (h1 l hl).trans (by gcongr; exact le_max_left _ _)
  · exact (h2 l hl).trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · have h : meanCost (m+3) l ≤ C3*l := (calm_mean (by linarith)).trans (by simp only [C3]; nlinarith)
    exact h.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

/-- The limiting constants C_M of greedy splitting stay bounded as M → ∞. -/
theorem greedyConst_bounded : ∃ C, ∀ M, ∀ hM : 1 ≤ M, greedyConst M hM ≤ C := by
  obtain ⟨C, h⟩ := greedy_bounded
  refine ⟨C, fun M hM => le_of_tendsto (greedyConst_spec hM).2 ?_⟩
  filter_upwards [eventually_ge_atTop 1] with l hl
  exact (div_le_iff₀ (by linarith)).2 (h M hM l hl)

/-- Example: a million candidates in each bin on [0,1000], with the same constant as for one candidate. -/
example : ∃ C, meanCost 1 1000 ≤ C*1000 ∧ meanCost 1000000 1000 ≤ C*1000 := by
  obtain ⟨C, h⟩ := greedy_bounded
  exact ⟨C, h 1 le_rfl _ (by norm_num), h _ (by norm_num) _ (by norm_num)⟩
end OracleCount.RandomCuts

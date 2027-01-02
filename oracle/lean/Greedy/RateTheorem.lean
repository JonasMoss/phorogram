import Greedy.RateLower
import H1Counts.Public

/-!
# Theorem 1 of the greedy entry

`greedy_one_bin`: greedy splitting that knows a tame density f and starts from the single bin [0,1]
has expected loss of order n^(-2/3). The constant is the same for all ways of breaking ties. The lower
bound is the sharp constant of the best partition.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open OracleCount.GeneralPilot OracleCount.SharpRisk
open scoped Topology
noncomputable section
namespace GreedyStuck

variable {f : ℝ → ℝ} {n : ℕ}

/-- A choice of a greedy rule for every sample. The rule must be greedy for almost every sample, and its
loss must be measurable. The choice may depend on the whole sample. -/
structure Selection (f : ℝ → ℝ) (n : ℕ) (pick : ∀ X : Fin n → ℝ, Rule (List.ofFn X)) : Prop where
  greedy : ∀ᵐ X ∂sampleLaw f n, Greedy f (pick X)
  meas : AEStronglyMeasurable (fun X => treeLoss f (pick X)) (sampleLaw f n)

/-- For almost every sample no greedy tree has less than the least loss. -/
theorem oracle_le_tree (h : H1Density f) (hn : 0 < n) : ∀ᵐ X ∂sampleLaw f n,
    ∀ pick : Rule (List.ofFn X), Greedy f pick → oracleLoss f X ≤ treeLoss f pick := by
  filter_upwards [oracle_le h hn] with X hX pick hg
  exact le_ciInf fun d => hX _ (hg.cuts_ok d le_rfl zero_lt_one le_rfl)

/-- A bound for all rules bounds the mean loss of every selection. -/
theorem MeanBound.selection {v : ℝ} (h : MeanBound f n v)
    {pick : ∀ X : Fin n → ℝ, Rule (List.ofFn X)} (hp : Selection f n pick) :
    Integrable (fun X => treeLoss f (pick X)) (sampleLaw f n) ∧
      ∫ X, treeLoss f (pick X) ∂sampleLaw f n ≤ v := by
  obtain ⟨K, _, _, hi, hv, hK⟩ := h
  have hle : ∀ᵐ X ∂sampleLaw f n, treeLoss f (pick X) ≤ K X := by
    filter_upwards [hK, hp.greedy] with X h1 h2 using h1 _ h2
  have hI : Integrable (fun X => treeLoss f (pick X)) (sampleLaw f n) := by
    refine hi.mono' hp.meas ?_
    filter_upwards [hle] with X hX
    rwa [Real.norm_of_nonneg (treeLoss_nonneg f _)]
  exact ⟨hI, (integral_mono_ae hI hi hle).trans hv⟩

/-- **Greedy splitting from one bin has the usual rate.** Let f be tame. There is a constant C such
that every selection of greedy rules has mean loss at most C n^(-2/3). The mean loss is also at least
(c J - ε) n^(-2/3) for large n, where c is the constant of the best partition and J is the integral of
(f |f'|)^(2/3). -/
theorem greedy_one_bin (h : Tame f) : ∃ C : ℝ, 0 < C ∧
    ∀ pick : ∀ n, ∀ X : Fin n → ℝ, Rule (List.ofFn X), (∀ n, Selection f n (pick n)) →
      (∀ n : ℕ, 0 < n → Integrable (fun X => treeLoss f (pick n X)) (sampleLaw f n) ∧
        (n:ℝ)^(2/3:ℝ) * ∫ X, treeLoss f (pick n X) ∂sampleLaw f n ≤ C) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) - ε ≤
          (n:ℝ)^(2/3:ℝ) * ∫ X, treeLoss f (pick n X) ∂sampleLaw f n := by
  obtain ⟨C, hC, hb⟩ := greedy_rate h
  obtain ⟨L, _, _, _, _, _, _, _, hd, _⟩ := h.lipschitz
  have hf := hd.h1
  refine ⟨C, hC, fun pick hp => ⟨fun n hn => ?_, fun ε hε => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hb n hn).selection (hp n)
    refine ⟨h1, ?_⟩
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hn']
    norm_num
  · obtain ⟨_, _, hr⟩ := oracle_risk hf
    filter_upwards [oracle_lower hf hε, eventually_gt_atTop 0] with n h1 hn
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine integral_mono_ae (hr n hn).1 ((hb n hn).selection (hp n)).1 ?_
    filter_upwards [oracle_le_tree hf hn, (hp n).greedy] with X h2 h3 using h2 _ h3

/-- Every sample has a greedy rule for a tame density. -/
theorem Tame.exists_greedy (h : Tame f) (X : List ℝ) : ∃ pick : Rule X, Greedy f pick := by
  obtain ⟨L, _, _, _, _, _, _, _, hd, _⟩ := h.lipschitz
  obtain ⟨pick, hp⟩ := GreedyStuck.exists_greedy hd.h1.dens.cont X
  exact ⟨pick, hp.congr fun x hx => ext_eq hx⟩

/-- The density 1/2 + x is tame, with one piece. -/
theorem density_tame : Tame density := by
  have hd (x : ℝ) : HasDerivAt density 1 x := (hasDerivAt_id' x).const_add _
  have hd' : deriv density = fun _ => 1 := funext fun x => (hd x).deriv
  have hc : Continuous density := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hl (s : Set ℝ) (a : ℝ) (φ : ℝ → ℝ) :
      Tendsto (fun x => |deriv density x| / (φ x)^((1:ℝ)-1)) (𝓝[s] a) (𝓝 1) := by
    simpa [hd'] using tendsto_const_nhds
  refine ⟨hc.continuousOn, fun x hx => ?_, density_h1.mass, 1, fun i => (i:ℝ), by simp, by simp,
    fun i _ => by push_cast; linarith, fun i _ => .inr ⟨fun x _ => (hd x).differentiableAt, ?_,
      fun x _ => by simp [hd'], ⟨1, 1, one_pos, le_rfl, hl _ _ _⟩, 1, 1, one_pos, le_rfl, hl _ _ _⟩⟩
  · rw [density]; linarith [hx.1]
  · rw [hd']; exact continuousOn_const

/-- The rate for f(x) = 1/2 + x. -/
theorem density_rate : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    MeanBound density n (C * (n:ℝ)^(-(2/3):ℝ)) := greedy_rate density_tame

end GreedyStuck

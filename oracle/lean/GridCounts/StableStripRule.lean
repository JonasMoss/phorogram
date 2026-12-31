module
public import GridCounts.StableStripMany
import Mathlib.Tactic

/-! # A linear cutoff for the number of contacts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Multiply the strip height and count threshold by the same integer.
The exponential moment still gives the required conditional test,
even if the multiplier is chosen after the mesh.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {t u a A B r : ℝ} {N : ℕ}

theorem stripMany_rule (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hr : 0 ≤ r)
    (hr' : r*(16*A*√B) ≤ 1) (hN : 2 ≤ a*(1+r)^N) :
    SideRule a (stripMany hu (B/t^2) (A/t^4) N) := by
  refine ⟨measurableSet_stripMany hu _ _ _,fun hb hc => stripMany_trace hu _ _ _ hb hc,?_⟩
  intro l b c hl hbc F hF
  by_cases hw : c-b ≤ B/t^2
  · let I := stripGrid hu b c
    let E := {p | (slopeTrace l b p,linePath p c-linePath p b) ∈ F}
    let G := {p | p ∈ E ∧ stripMany hu (B/t^2) (A/t^4) N (linePath p) b c}
    have he : stripKnown l b c E := ⟨F,hF,rfl⟩
    have hg : MeasurableSet G := he.measurableSet.inter
      ((measurableSet_stripMany hu _ _ _ _ _).preimage (show Measurable linePath by
        unfold linePath; fun_prop))
    have hi {z} (hz : z ∈ I) := stripGrid_mem hu hz
    obtain ⟨h₁,h₂⟩ := he.moment ht hu hut hA hB hr hr' hl hw I le_rfl hbc
      (fun z hz v hv => lattice_sep 0 hu _ (hi hz).1 _ (hi hv).1)
      (fun z hz => by linarith only [(hi hz).2.1]) (fun z hz => by linarith only [(hi hz).2.2])
    apply le_of_mul_le_mul_right _ (show 0 < (1+r)^N by positivity)
    refine le_trans ?_ (h₂.trans (by
      rw [mul_assoc,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hN measureReal_nonneg))
    change lineLaw.real G * _ ≤ _
    rw [← smul_eq_mul,← integral_indicator_const _ hg]
    refine integral_mono ((integrable_const _).indicator hg) h₁ ?_
    intro p
    by_cases hp : p ∈ G
    · rw [Set.indicator_of_mem hp,stripWeight,Set.indicator_of_mem hp.1]
      exact pow_le_pow_right₀ (by linarith) hp.2.2
    rw [Set.indicator_of_notMem hp,stripWeight,Set.indicator]
    split <;> positivity
  · simp only [stripMany,hw,false_and,and_false,ofPred_false,measureReal_empty]
    exact mul_nonneg measureReal_nonneg ha.le

theorem stripMany_cutoff (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 0 < n → ∀ {u t : ℝ}, 0 < t → ∀ hu : 0 < u, u*t^5 = 1 →
      SideRule a (stripMany hu (B/t^2) (n*A/t^4) (n*M)) := by
  let r := 1/(16*A*√B)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2/a) (show 1 < 1+r by linarith)
  refine ⟨m+1,by omega,?_⟩
  intro n hn u t ht hu hut
  have hn' : 0 < (n:ℝ) := by positivity
  refine stripMany_rule ht hu hut (by positivity) hB ha
    (show 0 ≤ r/n by positivity) (le_of_eq (by unfold r; field_simp)) ?_
  have hb : 1+r ≤ (1+r/n)^n := by
    have h := one_add_mul_le_pow (show -2 ≤ r/n from
      (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) n
    rwa [mul_div_cancel₀ _ hn'.ne'] at h
  rw [pow_mul,← div_le_iff₀' ha]
  exact hm.le.trans ((pow_le_pow_right₀ (show 1 ≤ 1+r by linarith) (Nat.le_succ m)).trans
    (pow_le_pow_left₀ (by positivity) hb (m+1)))

end OracleCount.GridCone

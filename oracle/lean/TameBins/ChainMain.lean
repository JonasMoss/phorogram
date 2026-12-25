module

public import TameBins.ChainRoot
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.DiscreteSubset

/-!
# Chains with different counts have different left ends

`leftEnd lam cs e` is the left end of the chain with the counts `cs`, the right end `1` and the
energy `e` there. It is analytic in `e`. Its behaviour at `-∞` gives the count of the first bin, and
induction gives the whole list. So two different lists agree on a countable set of energies only.
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile

/-- The left end of the chain with right end 1 and energy `e` at 1. -/
def leftEnd (lam : ℝ) : List ℕ → ℝ → ℝ
  | [], _ => 1
  | c :: cs, e => root lam c e * leftEnd lam cs (next lam c e)

theorem chain_eq {lam : ℝ} (hl : 0 < lam) : ∀ (cs : List ℕ) (x b E : ℝ), (∀ c ∈ cs, 1 ≤ c) →
    0 < b → Chain lam cs x b E → x = b * leftEnd lam cs (b ^ 2 * E)
  | [], x, b, E, _, _, h => by
    have h : x = b := h
    simp [leftEnd, h]
  | c :: cs, x, b, E, hc, hb, h => by
    obtain ⟨t, ht, htb, hE, h⟩ := h
    have hk : (0 : ℝ) < c := Nat.cast_pos.2 (hc c (by simp))
    have hr : root lam c (b ^ 2 * E) = t / b :=
      root_unique hl hk ⟨by positivity, (div_lt_one hb).2 htb⟩
        (by rw [energyR_scale lam c ht htb, hE])
    have hn : t ^ 2 * energyL lam c t b = next lam c (b ^ 2 * E) := by
      rw [energyL_eq lam c ht htb, hE, next, hr]
      field_simp
    have ih := chain_eq hl cs x t _ (fun d hd => hc d (by simp [hd])) ht h
    rw [hn] at ih
    rw [leftEnd, hr, ih]
    field_simp

section
variable {lam : ℝ} (hl : 0 < lam)
include hl

theorem leftEnd_analyticAt : ∀ (cs : List ℕ), (∀ c ∈ cs, 1 ≤ c) → ∀ e,
    AnalyticAt ℝ (leftEnd lam cs) e
  | [], _, _ => analyticAt_const
  | c :: cs, hc, e => by
    have hk : (0 : ℝ) < c := Nat.cast_pos.2 (hc c (by simp))
    exact (root_analyticAt hl hk e).mul
      ((leftEnd_analyticAt cs (fun d hd => hc d (by simp [hd])) _).comp (next_analyticAt hl hk e))

theorem leftEnd_mem : ∀ (cs : List ℕ), (∀ c ∈ cs, 1 ≤ c) → ∀ e, leftEnd lam cs e ∈ Ioc (0 : ℝ) 1
  | [], _, _ => by simp [leftEnd]
  | c :: cs, hc, e => by
    have hk : (0 : ℝ) < c := Nat.cast_pos.2 (hc c (by simp))
    have h1 := root_mem hl hk e
    have h2 := leftEnd_mem cs (fun d hd => hc d (by simp [hd])) (next lam c e)
    exact ⟨mul_pos h1.1 h2.1, (mul_le_of_le_one_right h1.1.le h2.2).trans h1.2.le⟩

theorem leftEnd_cons_lt {c : ℕ} {cs : List ℕ} (hc : ∀ d ∈ c :: cs, 1 ≤ d) (e : ℝ) :
    leftEnd lam (c :: cs) e < 1 := by
  have hk : (0 : ℝ) < c := Nat.cast_pos.2 (hc c (by simp))
  have h1 := root_mem hl hk e
  have h2 := leftEnd_mem hl cs (fun d hd => hc d (by simp [hd])) (next lam c e)
  exact (mul_le_of_le_one_right h1.1.le h2.2).trans_lt h1.2

/-- The left end knows the count of the first bin. -/
theorem log_leftEnd_div {c : ℕ} {cs : List ℕ} (hc : ∀ d ∈ c :: cs, 1 ≤ d) :
    Tendsto (fun e => Real.log (leftEnd lam (c :: cs) e) / e) atBot (𝓝 (1 / (2 * c * lam))) := by
  have hk : (0 : ℝ) < c := Nat.cast_pos.2 (hc c (by simp))
  have hcs : ∀ d ∈ cs, 1 ≤ d := fun d hd => hc d (by simp [hd])
  have h1 : Tendsto (fun e => Real.log (leftEnd lam cs (next lam c e))) atBot
      (𝓝 (Real.log (leftEnd lam cs 0))) :=
    (((leftEnd_analyticAt hl cs hcs 0).continuousAt.tendsto).comp (next_tendsto hl hk)).log
      (leftEnd_mem hl cs hcs 0).1.ne'
  have h2 := (log_root_div hl hk).add (h1.mul tendsto_inv_atBot_zero)
  rw [mul_zero, add_zero] at h2
  refine h2.congr fun e => ?_
  rw [leftEnd, Real.log_mul (root_mem hl hk e).1.ne' (leftEnd_mem hl cs hcs _).1.ne', add_div,
    ← div_eq_mul_inv]

/-- Two left ends agree everywhere, or for countably many energies only. -/
theorem leftEnd_eq_or {cs cs' : List ℕ} (hc : ∀ c ∈ cs, 1 ≤ c) (hc' : ∀ c ∈ cs', 1 ≤ c) :
    leftEnd lam cs = leftEnd lam cs' ∨ {e | leftEnd lam cs e = leftEnd lam cs' e}.Countable := by
  have h1 : AnalyticOnNhd ℝ (leftEnd lam cs) univ := fun e _ => leftEnd_analyticAt hl cs hc e
  have h2 : AnalyticOnNhd ℝ (leftEnd lam cs') univ := fun e _ => leftEnd_analyticAt hl cs' hc' e
  refine (h1.eqOn_or_eventually_ne_of_preconnected h2 isPreconnected_univ).imp
    (fun h => funext fun e => h (mem_univ e)) fun h => ?_
  rw [← inter_univ {e | leftEnd lam cs e = leftEnd lam cs' e}]
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin h)

theorem next_range_not_countable {k : ℝ} (hk : 0 < k) : ¬ (range (next lam k)).Countable := by
  have hcont : Continuous (next lam k) :=
    continuous_iff_continuousAt.2 fun e => (next_analyticAt hl hk e).continuousAt
  have h0 := next_zero_pos hl hk
  obtain ⟨e, he⟩ := ((next_tendsto hl hk).eventually_lt_const h0).exists
  intro h
  have hs : Icc (next lam k e) (next lam k 0) ⊆ range (next lam k) :=
    (isPreconnected_range hcont).ordConnected.out (mem_range_self _) (mem_range_self _)
  exact he.not_ge (Cardinal.Real.Icc_countable_iff.1 (h.mono hs))

/-- **Lemma A.** The left end, as a function of the energy, determines the counts. -/
theorem leftEnd_inj : ∀ (cs cs' : List ℕ), (∀ c ∈ cs, 1 ≤ c) → (∀ c ∈ cs', 1 ≤ c) →
    leftEnd lam cs = leftEnd lam cs' → cs = cs'
  | [], [], _, _, _ => rfl
  | [], c :: cs, _, hc, h => absurd (congrFun h 0).symm (leftEnd_cons_lt hl hc 0).ne
  | c :: cs, [], hc, _, h => absurd (congrFun h 0) (leftEnd_cons_lt hl hc 0).ne
  | c :: cs, c' :: cs', hc, hc', h => by
    have hk : (0 : ℝ) < c := Nat.cast_pos.2 (hc c (by simp))
    have hk' : (0 : ℝ) < c' := Nat.cast_pos.2 (hc' c' (by simp))
    have h1 := log_leftEnd_div hl hc
    rw [h] at h1
    have h2 := tendsto_nhds_unique h1 (log_leftEnd_div hl hc')
    have h3 : (c : ℝ) = c' := by
      field_simp at h2
      linarith
    obtain rfl : c = c' := Nat.cast_injective h3
    have hs : ∀ d ∈ cs, 1 ≤ d := fun d hd => hc d (by simp [hd])
    have hs' : ∀ d ∈ cs', 1 ≤ d := fun d hd => hc' d (by simp [hd])
    have hn : range (next lam c) ⊆ {e | leftEnd lam cs e = leftEnd lam cs' e} := by
      rintro _ ⟨e, rfl⟩
      exact mul_left_cancel₀ (root_mem hl hk e).1.ne' (congrFun h e)
    rcases leftEnd_eq_or hl hs hs' with h4 | h4
    · rw [leftEnd_inj cs cs' hs hs' h4]
    · exact absurd (h4.mono hn) (next_range_not_countable hl hk)

end

/-- **Chains with different counts.** -/
theorem chain_goal : ChainGoal := by
  intro lam hl cs cs' hc hc' hne
  have h := (leftEnd_eq_or hl hc hc').resolve_left fun h => hne (leftEnd_inj hl cs cs' hc hc' h)
  refine (h.image (leftEnd lam cs)).mono ?_
  rintro q ⟨b, E, hb, h1, h2⟩
  have e1 := mul_left_cancel₀ hb.ne'
    ((mul_comm b q).trans (chain_eq hl cs _ b E hc hb h1))
  have e2 := mul_left_cancel₀ hb.ne'
    ((mul_comm b q).trans (chain_eq hl cs' _ b E hc' hb h2))
  exact ⟨b ^ 2 * E, e1.symm.trans e2, e1.symm⟩

end TameBins.Profile

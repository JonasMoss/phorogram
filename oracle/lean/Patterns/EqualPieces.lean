module
public import Patterns.EqualBounds
public import Patterns.EqualThirds
import Mathlib.Tactic

/-! # Oscillation for every equal split with at least three pieces

See oracle/notes/split-patterns.md, §4.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk
open scoped NNReal Topology

open Template
variable {Q : Pattern} {P : ℝ → ℝ}

def pieces (k : ℕ) (hk : 2 ≤ k) : Pattern where
  k := k
  p _ := 1/(k:ℝ)
  two := hk
  pos _ := by
    have : 0 < k := by omega
    positivity
  sum := by
    have ht : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    simp [ht]

theorem uniform (k : ℕ) (hk : 2 ≤ k) : Uniform (pieces k hk) := fun _ => rfl

/-- The extrema are attained. The nonconstancy proof only needs the
general bounds from five pieces on. -/
theorem extrema (hu : Uniform Q) (hp : Profile (base Q) P) :
    IsLeast (range P) (sInf (range P)) ∧ IsGreatest (range P) (sSup (range P)) ∧
    0 < sInf (range P) ∧ sInf (range P) ≤ upper ∧ lower Q.k ≤ sSup (range P) ∧
    (3 ≤ Q.k → sInf (range P) < sSup (range P)) := by
  have hc := (period hu hp).compact_of_continuous (logk_pos Q).ne' hp.cont
  obtain ⟨a,ha⟩ := hc.exists_isLeast (range_nonempty P)
  obtain ⟨b,hb⟩ := hc.exists_isGreatest (range_nonempty P)
  rw [ha.csInf_eq,hb.csSup_eq]
  have hmin := (ha.2 (mem_range_self _)).trans (best_phase hu hp)
  have hmax := (worst_phase hu hp).trans (hb.2 (mem_range_self _))
  obtain ⟨x,hx⟩ := ha.1
  refine ⟨ha,hb,hx ▸ positive hu hp x,hmin,hmax,?_⟩
  intro hk
  refine lt_trans (hmin.trans_lt upper_lt) ?_
  rcases eq_or_lt_of_le hk with h3|h4
  · have hl := (third_worst hu hp h3.symm).trans_le (hb.2 (mem_range_self _))
    linarith
  rcases eq_or_lt_of_le (show 4 ≤ Q.k by omega) with h4|h5
  · have hl := (four hu hp h4.symm).trans_le (hb.2 (mem_range_self _))
    linarith
  exact (five (by exact_mod_cast (show 5 ≤ Q.k by omega))).trans_le hmax

private theorem grows : Tendsto (fun k : ℕ => lower k) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let c := max 1 b
  have hc : 1 ≤ c := le_max_left _ _
  have hz : 0 < c := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (96*c^3))] with k hk
  have hk' : (2:ℝ) ≤ k := by linarith [one_le_pow₀ hc (n := 3)]
  have hp : (0:ℝ) < k := by linarith
  have hs : √((k:ℝ)/2) ≤ k/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  refine (le_max_right 1 b).trans ?_
  rw [lower,le_div_iff₀ (by positivity)]
  refine le_trans (b := (k:ℝ)/2) ?_ (by linarith)
  by_contra! hl
  have he := pow_lt_pow_left₀ hl (by positivity) (by decide : 3 ≠ 0)
  rw [mul_pow,cube (by positivity)] at he
  nlinarith only [he,mul_le_mul_of_nonneg_right hk hp.le,
    mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ k by linarith) (sq_nonneg (k:ℝ))]

theorem ratio (f : ℕ → ℝ → ℝ)
    (hf : ∀ k (hk : 2 ≤ k), Profile (base (pieces k hk)) (f k)) :
    Tendsto (fun k => sSup (range (f k)) / sInf (range (f k))) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ grows
  filter_upwards [eventually_ge_atTop 2] with k hk
  obtain ⟨hm,hM,hp,hu,hl,_⟩ := extrema (uniform k hk) (hf k hk)
  have hM' : 0 < sSup (range (f k)) := hp.trans_le (hm.2 hM.1)
  exact hl.trans (le_div_iff₀ hp |>.mpr (mul_le_of_le_one_right hM'.le
    (hu.trans (by linarith [upper_lt]))))

/-- Theorem 5. A family of profiles for the equal splits, with attained
extrema and a diverging ratio of the worst phase to the best. -/
theorem equal_pieces : ∃ f : ℕ → ℝ → ℝ,
    (∀ k (hk : 2 ≤ k), Profile (base (pieces k hk)) (f k) ∧
      IsLeast (range (f k)) (sInf (range (f k))) ∧
      IsGreatest (range (f k)) (sSup (range (f k))) ∧
      0 < sInf (range (f k)) ∧ sInf (range (f k)) ≤ (3/4:ℝ)^(2/3:ℝ) ∧
      ((k:ℝ)-√(k/2))/(12*(k:ℝ))^(1/3:ℝ) ≤ sSup (range (f k)) ∧
      (3 ≤ k → sInf (range (f k)) < sSup (range (f k)))) ∧
    Tendsto (fun k => sSup (range (f k)) / sInf (range (f k))) atTop atTop := by
  have he (k : ℕ) : ∃ P, ∀ hk : 2 ≤ k, Profile (base (pieces k hk)) P := by
    by_cases hk : 2 ≤ k
    · obtain ⟨P,hp,_⟩ := exists_profile (base (pieces k hk))
      exact ⟨P,fun _ => hp⟩
    · exact ⟨fun _ => 0,fun h => absurd h hk⟩
  choose f hf using he
  exact ⟨f,fun k hk => ⟨hf k hk,extrema (uniform k hk) (hf k hk)⟩,ratio f hf⟩

#print axioms extrema
#print axioms ratio
#print axioms equal_pieces

end OracleCount.Patterns.Equal

module

public import GridMiddle.Swings

/-! The line and interval in this bound can be selected after seeing the
sample. Only the grid, window and radius must be deterministic. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

def trialBudget (q : ℝ) (n : ℕ) : ℕ := ⌈9*log n/q⌉₊

def ForcesSwing {n : ℕ} (X : Fin n → ℝ) (G Q k : ℕ) (H : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j+2*Q ≤ G → ∀ a ≤ n, ∀ b ≤ 2*n,
    (∀ t ∈ Finset.Icc i j, |(gridCum X G t:ℝ) - gridLine G i a b t| ≤ 4*H →
      sampleTimes n X ∉ swing n G Q H t) →
    (lineSites X G (j-i) i a b (4*H)).card ≤ k*(2*Q)

theorem trial_decay {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (1-q)^trialBudget q n ≤ 1/(n:ℝ)^9 := by
  have ht : 9*log n ≤ (trialBudget q n:ℝ)*q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  calc _ ≤ (exp (-q))^trialBudget q n :=
          pow_le_pow_left₀ (sub_nonneg.mpr hq') (by linarith [add_one_le_exp (-q)]) _
       _ = exp ((trialBudget q n:ℝ)*(-q)) := (exp_natCast_mul _ _).symm
       _ ≤ exp (-(9*log n)) := exp_le_exp.mpr (by linarith)
       _ = _ := by rw [exp_neg,show 9*log n = log ((n:ℝ)^9) by rw [log_pow]; norm_num,
         exp_log (by positivity),one_div]

theorem swing_high_prob : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ G Q : ℕ, 0 < G → G ≤ n^2 → 0 < Q →
    ∀ H : ℝ, 128 ≤ H → H^2 = (n:ℝ)/G*Q →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw linearLaw n).real Eᶜ ≤ ε ∧
      ∀ X ∈ E, (∀ i, X i ∈ Ioo (0:ℝ) 1) → ForcesSwing X G Q (trialBudget q n) H := by
  obtain ⟨q,hq,hq',hp⟩ := swing_chance
  obtain ⟨M,hM,hf⟩ := finite_lines
  refine ⟨q,hq,hq',?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (24*M/ε)] with n hn hN G Q hg hs hQ H hh he
  let k := trialBudget q n
  let S (i j : ℕ) := (Finset.Icc i j).filter (fun t => t+2*Q ≤ G)
  let U := swing n G Q H
  let F (z : (ℕ × ℕ) × ℕ × ℕ) := probe G (4*H) (gridLine G z.1.1 z.2.1 z.2.2)
  let A (z : (ℕ × ℕ) × ℕ × ℕ) := {w | k*(2*Q) < hitTotal (S z.1.1 z.1.2)
    (live (S z.1.1 z.1.2) (F z) U (2*Q)) w}
  have hm (z) : MeasurableSet (A z) := by
    refine measurableSet_lt measurable_const (measurable_hitTotal ?_)
    intro i hi
    exact region_le (measurableSet_gridCell G 0 i) _
      (live_past (fun _ _ => probe_past le_rfl _) (fun j _ => swing_meas n G Q j H) hi)
  have ht (z) : (poissonSample uniformTime n).real (A z) ≤ (1-q)^k := by
    refine live_tail (by positivity : 0 < 2*Q) hq' (fun _ _ => probe_past le_rfl _)
      (fun j _ => swing_meas n G Q j H) ?_ k
    exact fun j hj => hp n G Q j H hg (Finset.mem_filter.mp hj).2 hh he
  obtain ⟨E,hE,hp',hx⟩ := hf n G hn _ A hm ht
  refine ⟨E,hE,hp'.trans (polynomial_slack (by linarith) hε hn hN hs (trial_decay hq hq' hn)),?_⟩
  intro X hX hint i j hij hj a ha b hb hbad
  have hnot := hx X hX i (by omega) j (by omega) a ha b hb
  have heq (t : ℕ) : countIn (gridCell G 0 t) (sampleTimes n X) = gridCum X G t := by
    simpa only [gridCum_zero hint G,zero_add] using gridCell_count hint G (Nat.zero_le t)
  refine le_trans (Finset.card_le_card ?_) (le_of_not_gt hnot)
  intro t ht'
  obtain ⟨ht',hline⟩ := Finset.mem_filter.mp ht'
  have hmem := Finset.mem_Icc.mp ht'
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hmem.1,show t ≤ j by omega⟩,by omega⟩,?_,?_⟩
  · simpa only [F,probe,mem_ofPred_eq,heq] using hline
  · refine mem_iInter₂.mpr ?_
    intro r hr
    have hr' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    rintro ⟨hp'',hsw⟩
    exact hbad r hr' (by simpa only [F,probe,mem_ofPred_eq,heq] using hp'') hsw

end OracleCount.GridMiddle

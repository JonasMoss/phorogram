import Greedy.PoolCompare

/-!
# Several greedy starts together reach the best constant

Let f(x) = 1 + b(x - 1/2) with 0 < b ≤ 2, and let js n be a list of starting numbers with maximum
o(n^(1/3)) in which the number of different odd parts tends to infinity. Split greedily from every
start in the list, on the same sample, and pool the cuts. Then the least loss on the pool exceeds the
least loss over all partitions by o(n^(-2/3)) in mean.

Every start and every sample may have its own way to choose among equally good cuts, also one that is
not measurable. So the bound is an integrable majorant that works for all choices together.
This file proves it from a tail bound for the distance to the pool. Greedy/PoolOne.lean has the tail
for lists that contain 1.
-/

open Filter MeasureTheory Set OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk GreedyStuck
  GreedyAffine GreedyLimits GreedyGeometry GreedyRisk GreedySufficiency
  GreedyEmpirical GreedyBridge GreedyMany
open scoped Topology
noncomputable section
namespace GreedyPool

variable {b : ℝ} {js : ℕ → List ℕ}

/-- A list of starts for each n: positive numbers, the largest o(n^(1/3)), and more and more
different odd parts. -/
structure Starts (js : ℕ → List ℕ) : Prop where
  pos : ∀ᶠ n in atTop, ∀ j ∈ js n, 0 < j
  small : Tendsto (fun n : ℕ => ((js n).foldr max 0 : ℕ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)
  odd : Tendsto (fun n => ((js n).map GreedyStarts.oddPart).toFinset.card) atTop atTop

theorem le_foldr {l : List ℕ} {j : ℕ} (h : j ∈ l) : j ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem Starts.geometry (h : Starts js) : Small js ∧ Diverse js := by
  constructor
  · intro L hL
    filter_upwards [h.pos, h.small.eventually_lt_const (by positivity : 0 < 1/L),
      eventually_gt_atTop 0] with n h1 h2 hn j hj
    refine ⟨h1 j hj, ?_⟩
    have h3 := (div_lt_div_iff₀ (scale_pos hn) hL).mp h2
    have h4 : (j:ℝ) ≤ ((js n).foldr max 0 : ℕ) := by exact_mod_cast le_foldr hj
    nlinarith [mul_le_mul_of_nonneg_left h4 hL.le]
  · refine h.odd.congr fun n => ?_
    rw [← List.toFinset_card_of_nodup List.nodup_eraseDups]
    congr 1; ext x; simp

/-- Rules that split every bin at a best cut, one rule for every start in the list. A best cut is one
that lowers the loss to f most. With several best cuts the rule may take any of them. -/
def AllGreedy (f : ℝ → ℝ) (js : List ℕ) {n : ℕ} (X : Fin n → ℝ)
    (pick : ℕ → GreedyStuck.Rule (List.ofFn X)) : Prop := ∀ j ∈ js, Greedy f (pick j)

/-- The loss of one bin is bounded for each n. -/
theorem single_bdd (hb : 0 ≤ b) (hb' : b ≤ 2) {n : ℕ} (hn : 0 < n) : ∃ B : ℝ,
    ∀ᵐ X ∂sampleLaw (line b) n, GreedyStuck.loss (line b) (left (List.ofFn X)) [] (right _) ≤ B := by
  have ht := scale_pos hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨(b^2*(scale n)^3/12 + (((n:ℝ)+2)/scale n)^2/scale n)/n, ?_⟩
  filter_upwards [ae_reg hb hb' n] with X hX
  rw [le_div_iff₀ hn', mul_comm, ← binLoss_pt]
  refine (GreedyAffine.scaled_binLoss (l := pt (left (List.ofFn X))) (r := pt (right (List.ofFn X)))
    ht (GreedyEmpirical.cube n).symm b zero_lt_one).trans_le ?_
  have h1 := count_bdd hb hb' hn
    (countKnot_cut (c := right (List.ofFn X)) hn hX.1 zero_le_one le_rfl)
    (countKnot_cut (c := left (List.ofFn X)) hn hX.1 le_rfl zero_le_one)
  have h2 : (pt (right (List.ofFn X))).x - (pt (left (List.ofFn X))).x = 1 := by
    simp [pt, right, left, GreedyStuck.cutAt]
  rw [h2, mul_one]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2) ht.le)

/-- What the theorem says for one density and one family of lists of starts: some integrable U n
bounds the loss of the pool for all greedy rules and all larger pools, and both n^(2/3) E U tends to C
and n^(2/3) E(U - L_*) tends to 0. -/
def ReachesBest (f : ℝ → ℝ) (js : ℕ → List ℕ) (C : ℝ) : Prop :=
  ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
    (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
    (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ pick, AllGreedy f (js n) X pick →
      ∀ S, pool pick (js n) ⊆ S → oracleLoss f X ≤ poolLoss f S ∧ poolLoss f S ≤ U n X) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n) atTop (𝓝 C) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, U n X - oracleLoss f X ∂sampleLaw f n) atTop (𝓝 0)

/-- Almost worst rules for every sample. -/
theorem worst_rules (b : ℝ) (js : ℕ → List ℕ) : ∃ pick : Rules,
    (∀ n X j, Greedy (line b) (pick n X j)) ∧ ∀ (n : ℕ), 0 < n → ∀ (X : Fin n → ℝ) pick',
      AllGreedy (line b) (js n) X pick' →
      poolLoss (line b) (pool pick' (js n)) ≤ poolLoss (line b) (pool (pick n X) (js n)) + 1/n := by
  classical
  have key : ∀ (n : ℕ) (X : Fin n → ℝ), ∃ pick : ℕ → GreedyStuck.Rule (List.ofFn X),
      (∀ j, Greedy (line b) (pick j)) ∧ (0 < n → ∀ pick', AllGreedy (line b) (js n) X pick' →
      poolLoss (line b) (pool pick' (js n)) ≤ poolLoss (line b) (pool pick (js n)) + 1/n) := by
    intro n X
    obtain ⟨g, hg⟩ := exists_greedy (line_cont b) (List.ofFn X)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ => g, fun _ => hg, fun h => absurd h (lt_irrefl _)⟩
    let A : Set ℝ := (fun p : ℕ → GreedyStuck.Rule (List.ofFn X) => poolLoss (line b) (pool p (js n))) ''
      {p | ∀ j, Greedy (line b) (p j)}
    have hA : A.Nonempty := ⟨_, fun _ => g, fun _ => hg, rfl⟩
    have hAb : BddAbove A := ⟨_, by rintro _ ⟨p, -, rfl⟩; exact poolLoss_le_one _ _⟩
    have hn' : (0:ℝ) < 1/n := by positivity
    obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hA (sub_lt_self (sSup A) hn')
    refine ⟨p, hp, fun _ q hq => ?_⟩
    let q' (j : ℕ) := if j ∈ js n then q j else g
    have h1 : pool q (js n) = pool q' (js n) := by
      ext c
      refine exists_congr fun j => and_congr_right fun hj => ?_
      simp only [q', hj, ite_true]
    have h2 : poolLoss (line b) (pool q' (js n)) ≤ sSup A := le_csSup hAb ⟨q', fun j => by
      by_cases hj : j ∈ js n
      · simpa only [q', hj, ite_true] using hq j hj
      · simpa only [q', hj, ite_false] using hg, rfl⟩
    rw [h1]
    linarith
  choose pick h1 h2 using key
  exact ⟨pick, h1, fun n hn X => h2 n X hn⟩

theorem inv_scaled : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1/n)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  beta_reduce
  rw [Function.comp, show (1:ℝ)/n = (n:ℝ)^(-1:ℝ) by rw [Real.rpow_neg_one, one_div],
    ← Real.rpow_add hn']
  norm_num

/-- The theorem from a tail bound for the distance to the pool. -/
theorem reaches_of_tail (hb : 0 < b) (hb' : b ≤ 2) (hs : Small js) (hd : Diverse js) {D : ℝ}
    (hD : 0 ≤ D) (ht : ∀ pick : Rules, (∀ n X j, Greedy (line b) (pick n X j)) →
      ∀ᶠ n in atTop, Tail b js pick n D) :
    ReachesBest (line b) js (coefficient b) := by
  have hf := GreedyAffine.density hb.le hb'
  have hprob := sampleLaw_prob hf
  obtain ⟨pick, hp, hw⟩ := worst_rules b js
  have h1 : ∀ n : ℕ, ∃ V : (Fin n → ℝ) → ℝ, 0 < n → Integrable V (sampleLaw (line b) n) ∧
      (∀ᵐ X ∂sampleLaw (line b) n, poolLoss (line b) (pool (pick n X) (js n)) ≤ V X) ∧
      Least b (fun X => poolLoss (line b) (pool (pick n X) (js n))) V := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun h => absurd h (lt_irrefl _)⟩
    obtain ⟨B, hB⟩ := single_bdd hb.le hb' hn
    obtain ⟨V, h1, h2, h3, h4, h5⟩ := exists_majorant (μ := sampleLaw (line b) n)
      (g := fun X => poolLoss (line b) (pool (pick n X) (js n))) (fun X => poolLoss_nonneg _ _)
      (hB.mono fun X hX => (poolLoss_le_one _ _).trans hX)
    refine ⟨V, fun _ => ⟨Integrable.of_bound h1.aestronglyMeasurable |B|
      (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (h2 X)]; exact h3 X), h4, fun h hh hle => ?_⟩⟩
    filter_upwards [h5 h univ hh MeasurableSet.univ (hle.mono fun X hX _ => hX)] with X hX
      using hX (mem_univ _)
  choose V hV using h1
  have hpos := eventually_gt_atTop (α := ℕ) 0
  have hlow : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw (line b) n, oracleLoss (line b) X ≤ V n X :=
    hpos.mono fun n hn => by
      filter_upwards [oracle_le_pool hf hn, (hV n hn).2.1] with X h2 h3 using (h2 _).trans h3
  have hcon : Conclusion (line b) V (coefficient b) := conclude hf (affine_laws hb.le hb')
    (site_conditions hb hb' hs hd pick hp hD (ht pick hp) (hpos.mono fun n hn => (hV n hn).2.2))
    ⟨hpos.mono fun n hn => (hV n hn).1, hlow⟩
  have hint {n : ℕ} (c : ℝ) {h : (Fin n → ℝ) → ℝ} (hh : Integrable h (sampleLaw (line b) n)) :
      ∫ X, h X + c ∂sampleLaw (line b) n = ∫ X, h X ∂sampleLaw (line b) n + c := by
    rw [integral_add hh (integrable_const c)]; simp
  obtain ⟨_, _, hor⟩ := oracle_risk hf
  refine ⟨fun n X => V n X + 1/n, hpos.mono fun n hn => (hV n hn).1.add (integrable_const _), ?_, ?_, ?_⟩
  · filter_upwards [hpos] with n hn
    filter_upwards [oracle_le_pool hf hn, (hV n hn).2.1] with X h2 h3 pick' h4 S hS
    refine ⟨h2 S, ((poolLoss_anti hS).trans (hw n hn X pick' h4)).trans ?_⟩
    linarith
  · have h := hcon.1.add inv_scaled
    rw [add_zero] at h
    refine h.congr' (hpos.mono fun n hn => ?_)
    beta_reduce
    rw [hint _ (hV n hn).1, mul_add]; rfl
  · have h := hcon.2.add inv_scaled
    rw [add_zero] at h
    refine h.congr' (hpos.mono fun n hn => ?_)
    have h2 : (fun X => V n X + 1/n - oracleLoss (line b) X) =
        fun X => (V n X - oracleLoss (line b) X) + 1/n := by funext X; ring
    beta_reduce
    rw [h2, hint (h := fun X => V n X - oracleLoss (line b) X) _ ((hV n hn).1.sub (hor n hn).1), mul_add]; rfl

/-- For a choice of best cuts with a measurable loss, the loss itself has the best constant. -/
theorem ReachesBest.selection (hb : 0 < b) (hb' : b ≤ 2)
    (h : ReachesBest (line b) js (coefficient b)) {L : Loss}
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (L n) (sampleLaw (line b) n))
    (hL : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw (line b) n, ∃ pick, AllGreedy (line b) (js n) X pick ∧
      ∃ S, pool pick (js n) ⊆ S ∧ L n X = poolLoss (line b) S) :
    Conclusion (line b) L (coefficient b) := by
  have hf := GreedyAffine.density hb.le hb'
  obtain ⟨U, hU, hle, h1, h2⟩ := h
  obtain ⟨_, _, hor⟩ := oracle_risk hf
  have hpos := eventually_gt_atTop (α := ℕ) 0
  have hb2 : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw (line b) n,
      0 ≤ L n X ∧ oracleLoss (line b) X ≤ L n X ∧ L n X ≤ U n X := by
    filter_upwards [hL, hle] with n h3 h4
    filter_upwards [h3, h4] with X h5 h6
    obtain ⟨pick, hp, S, hS, he⟩ := h5
    rw [he]
    exact ⟨poolLoss_nonneg _ _, h6 pick hp S hS⟩
  have hLi : ∀ᶠ n in atTop, Integrable (L n) (sampleLaw (line b) n) := by
    filter_upwards [hm, hU, hb2] with n h3 h4 h5
    refine h4.mono' h3 (h5.mono fun X h6 => ?_)
    rw [Real.norm_of_nonneg h6.1]; exact h6.2.2
  have hq (n : ℕ) : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by positivity
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (affine_laws hb.le hb').oracle h1 ?_ ?_
    · filter_upwards [hLi, hb2, hpos] with n h3 h4 hn
      exact mul_le_mul_of_nonneg_left
        (integral_mono_ae (hor n hn).1 h3 (h4.mono fun X h => h.2.1)) (hq n)
    · filter_upwards [hLi, hb2, hU] with n h3 h4 h5
      exact mul_le_mul_of_nonneg_left (integral_mono_ae h3 h5 (h4.mono fun X h => h.2.2)) (hq n)
  · refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [hb2] with n h4
      exact mul_nonneg (hq n) (integral_nonneg_of_ae (h4.mono fun X h => sub_nonneg.mpr h.2.1))
    · filter_upwards [hLi, hb2, hU, hpos] with n h3 h4 h5 hn
      exact mul_le_mul_of_nonneg_left (integral_mono_ae (h3.sub (hor n hn).1) (h5.sub (hor n hn).1)
        (h4.mono fun X h => sub_le_sub_right h.2.2 _)) (hq n)

/-- Lists that contain 1. The tree from one bin gives the tail bound. -/
theorem greedy_starts_with_one (hb : 0 < b) (hb' : b ≤ 2) (h : Starts js)
    (h1 : ∀ᶠ n in atTop, 1 ∈ js n) : ReachesBest (line b) js (coefficient b) := by
  obtain ⟨hs, hd⟩ := h.geometry
  obtain ⟨C, hC, hwin⟩ := forest_moments hb hb'
  refine reaches_of_tail hb hb' hs hd (GreedyCoverage.gapBound_nonneg hC le_rfl) fun pick hp => ?_
  filter_upwards [h1, eventually_ge_atTop 2] with n h1 hn2 x e hx hx' he hpool u hu
  have hn : 0 < n := by omega
  have hprob := sampleLaw_prob (GreedyAffine.density hb.le hb') n
  refine GreedyCoverage.one_tail (js := [1]) (B := 0) (F := forest hb hn (fun X => pick n X 1)
      (fun X => hp n X 1) (places js pick n)) (by simp) hC le_rfl (hwin n hn hn2 _ _ _) ?_
    (forest_grows fun X c hc => ⟨c, ⟨1, h1, hc⟩, rfl⟩) hx hx' (fun X => (he X).trans hx'.le) hpool u hu
  exact (bad_null hb.le hb' n).trans_le (by simp)

end GreedyPool

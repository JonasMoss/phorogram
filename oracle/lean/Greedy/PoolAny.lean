import Greedy.PoolWhole

/-!
# Several greedy starts together reach the best constant

The final theorem for all lists of starts, with or without 1. One start of the list, with j equal
bins, gives the tail of the distance from a place to the pool. Up to four bin widths this is the
argument for one tree. At a larger distance many starting bins in a row would have to stay whole.
-/

open Filter MeasureTheory Set OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk GreedyStuck
  GreedyAffine GreedyLimits GreedyGeometry GreedyMany
open scoped Topology
noncomputable section
namespace GreedyPool

variable {b : ℝ} {js : ℕ → List ℕ}

/-- The tail bound holds for all lists with maximum o(n^(1/3)). -/
theorem any_tail (hb : 0 < b) (hb' : b ≤ 2) : ∃ D : ℝ, 0 ≤ D ∧ ∀ js : ℕ → List ℕ, Small js →
    (∀ᶠ n in atTop, js n ≠ []) → ∀ pick : Rules, (∀ n X j, Greedy (line b) (pick n X j)) →
      ∀ᶠ n in atTop, Tail b js pick n D := by
  obtain ⟨C, hC, hwin⟩ := forest_moments hb hb'
  let c := b^2/1024
  have hc : 0 < c := by positivity
  refine ⟨2048^8 + 2*C*4^8 + (Nat.factorial 8)/c^8, by positivity, fun js hs hne pick hp => ?_⟩
  let Λ := max 1 (256*Real.log 2/b^2)
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (le_max_left _ _)
  filter_upwards [hs Λ hΛ, hne, eventually_ge_atTop 2] with n hsm hne hn2 x e hx hx' he hpool u hu
  have hn : 0 < n := by omega
  have ht := scale_pos hn
  have hu0 : 0 < u := by linarith
  have hprob := sampleLaw_prob (GreedyAffine.density hb.le hb') n
  obtain ⟨j, hjm⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hj, hjΛ⟩ := hsm j hjm
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  let β := scale n / j
  have hβΛ : Λ ≤ β := (le_div_iff₀ hj').mpr hjΛ
  have hβ : 1 ≤ β := (le_max_left _ _).trans hβΛ
  have hβj : β * j = scale n := div_mul_cancel₀ _ hj'.ne'
  have three {v : ℝ} (h : (sampleLaw (line b) n).real {X | u < e X} ≤ v/u^8)
      (hv : v ≤ 2048^8 + 2*C*4^8 + (Nat.factorial 8)/c^8) :
      (sampleLaw (line b) n).real {X | u < e X} ≤ (2048^8 + 2*C*4^8 + (Nat.factorial 8)/c^8)/u^8 :=
    h.trans (div_le_div_of_nonneg_right hv (by positivity))
  have p1 : 0 ≤ 2*C*4^8 := by positivity
  have p2 : 0 ≤ (Nat.factorial 8:ℝ)/c^8 := by positivity
  rcases le_total u 2048 with h1 | h1
  · refine three (v := 2048^8) (measureReal_le_one.trans ?_) (by linarith)
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hu0.le h1 8
  rcases le_or_gt u (4*β) with h2 | h2
  · have h := GreedyCoverage.start_tail (js := [j]) (j := j)
      (F := forest hb hn (fun X => pick n X j) (fun X => hp n X j) (places js pick n)) (by simp) hj hC
      (hwin n hn hn2 _ _ _) (forest_grows fun X d hd => ⟨d, ⟨j, hjm, hd⟩, rfl⟩) hx hx' hpool h1
      (by rw [← hβj]; exact mul_le_mul_of_nonneg_right (by linarith) hj'.le)
    refine three (v := 2*C*4^8) (h.trans_eq ?_) (by linarith [show (0:ℝ) ≤ 2048^8 by positivity])
    change (sampleLaw (line b) n).real {X | ¬ Function.Injective X} + _ = _
    rw [bad_null hb.le hb' n, zero_add, div_pow]
    field_simp
  -- a long stretch without cuts contains many whole starting bins
  refine three (v := (Nat.factorial 8)/c^8) ?_ (by linarith [show (0:ℝ) ≤ 2048^8 by positivity])
  rcases lt_or_ge x u with h3 | h3
  · have hzero : {X | u < e X} = ∅ :=
      eq_empty_of_forall_notMem fun X (hX : u < e X) => by linarith [he X]
    rw [hzero, measureReal_empty]; positivity
  have hβ0 : 0 < β := by linarith
  let a := ⌈(x-(u-1))/β⌉₊
  let m := ⌈u/(4*β)⌉₊
  have ha1 : x-(u-1) ≤ a*β := (div_le_iff₀ hβ0).mp (Nat.le_ceil _)
  have ha2 : (a:ℝ)*β < x-(u-1) + β := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := (x-(u-1))/β)
      (div_nonneg (by linarith) hβ0.le)) hβ0
    rwa [add_mul, div_mul_cancel₀ _ hβ0.ne', one_mul] at this
  have hm1 : u/4 ≤ m*β := by
    have := (div_le_iff₀ (by positivity : 0 < 4*β)).mp (Nat.le_ceil (u/(4*β)))
    change u ≤ m*(4*β) at this
    linarith
  have hm2 : (m:ℝ)*β < u/4 + β := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := u/(4*β)) (by positivity)) hβ0
    have h4 : (u/(4*β)+1)*β = u/4 + β := by field_simp
    rwa [h4] at this
  have hsub : {X | u < e X} ⊆
      {X | ∀ i ∈ Finset.Ico a (a+m), pick n X j (mark _ j i) (mark _ j (i+1)) = none} := by
    intro X (hX : u < e X) i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    have hi1' : (a:ℝ) ≤ i := by exact_mod_cast hi1
    have hi2' : (i:ℝ)+1 ≤ a+m := by exact_mod_cast hi2
    have h4 : ((i:ℝ)+1)*β ≤ x := by
      have := mul_le_mul_of_nonneg_right hi2' hβ0.le
      rw [add_mul (a:ℝ)] at this
      linarith
    have hij : i < j := by
      have h5 : ((i:ℝ)+1)*β < j*β := by rw [mul_comm (j:ℝ), hβj]; linarith
      have h6 : (i:ℝ)+1 < j := lt_of_mul_lt_mul_right h5 hβ0.le
      have : i + 1 < j := by exact_mod_cast h6
      omega
    cases hc' : pick n X j (mark _ j i) (mark _ j (i+1)) with
    | none => rfl
    | some d =>
      exfalso
      obtain ⟨q0, q1, q2⟩ := mark_mem (X := List.ofFn X) hij
      obtain ⟨⟨h5, h6⟩, -⟩ := (hp n X j).cut _ _ d q0 q1 q2 hc'
      have h7 := hpool X (scale n * d.x) ⟨d, ⟨j, hjm, i, hij, 1, by simp [cuts, hc']⟩, rfl⟩
      rw [mark_x hj] at h5 h6
      push_cast at h6
      have h8 : (i:ℝ)*β < scale n * d.x := by
        rw [show (i:ℝ)*β = scale n*((i:ℝ)/j) by simp only [β]; ring]
        exact mul_lt_mul_of_pos_left h5 ht
      have h9 : scale n * d.x < ((i:ℝ)+1)*β := by
        rw [show ((i:ℝ)+1)*β = scale n*(((i:ℝ)+1)/j) by simp only [β]; ring]
        exact mul_lt_mul_of_pos_left h6 ht
      have h10 := mul_le_mul_of_nonneg_right hi1' hβ0.le
      rw [abs_of_nonpos (by linarith)] at h7
      linarith
  have hin : ∀ i ∈ Finset.Ico a (a+m), i < j := by
    intro i hi
    have hi2 := (Finset.mem_Ico.mp hi).2
    have hi2' : (i:ℝ)+1 ≤ a+m := by exact_mod_cast hi2
    have := mul_le_mul_of_nonneg_right hi2' hβ0.le
    rw [add_mul (a:ℝ)] at this
    have h5 : ((i:ℝ)+1)*β < j*β := by rw [mul_comm (j:ℝ), hβj]; linarith
    have h6 : (i:ℝ)+1 < j := lt_of_mul_lt_mul_right h5 hβ0.le
    have : i + 1 < j := by exact_mod_cast h6
    omega
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((all_whole hb.le hb' hn (fun X => pick n X j)
    (fun X => hp n X j) hj _ hin).trans ?_)
  have hexp : ((Finset.Ico a (a+m)).card:ℝ) * (Real.log 2 - b^2*(scale n/j)^3/128) ≤ -(c*u) := by
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    have h4 : 256*Real.log 2 ≤ b^2*β := by
      have := (le_max_right _ _).trans hβΛ
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have h5 : b^2*β ≤ b^2*β^3 := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)
      exact le_self_pow₀ hβ (by decide)
    have h6 : Real.log 2 - b^2*β^3/128 ≤ -(b^2*β/256) := by linarith
    refine (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg m)).trans ?_
    have h7 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ b^2/256)
    simp only [c]
    linarith
  refine (Real.exp_le_exp.mpr hexp).trans ?_
  have hcu : 0 < c*u := by positivity
  have h4 := Real.pow_div_factorial_le_exp (c*u) hcu.le 8
  rw [Real.exp_neg, div_div, ← mul_pow, ← inv_div]
  exact inv_anti₀ (by positivity) h4

/-- **Several greedy starts together reach the best constant.** For f(x) = 1 + b(x - 1/2) with
0 < b ≤ 2 and any lists of starts with maximum o(n^(1/3)) in which the number of different odd parts
tends to infinity. No other condition is needed: `ReachesBest` speaks about the greedy trees of the
sample, for every choice among equally good cuts, and about every pool that contains their cuts. -/
theorem greedy_starts (hb : 0 < b) (hb' : b ≤ 2) (h : Starts js) :
    ReachesBest (line b) js (coefficient b) := by
  obtain ⟨hs, hd⟩ := h.geometry
  obtain ⟨D, hD, ht⟩ := any_tail hb hb'
  refine reaches_of_tail hb hb' hs hd hD (ht js hs ?_)
  filter_upwards [h.odd.eventually_gt_atTop 0] with n hn h0
  simp [h0] at hn

end GreedyPool

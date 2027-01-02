module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # From prices to budgets

Each candidate i has a loss a(i) and a count N(i) ≥ 0. Suppose that for every price t ≥ 0 the least
value of a + t N tends to G(t). If G has no corners, the least a among the candidates with N ≤ κ,
κ → ν > 0, tends to sup over t ≥ 0 of G(t) - ν t (`budget_of_prices`). The count can be the number of
bins, the number of runs, or anything else: nothing is used about it.

`three_prices` is the finite form. A candidate that is nearly best at one price has about the right
count, by its values at two other prices. `corner` shows that a corner of G cannot be allowed. -/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget

variable {G : ℝ → ℝ} {l t ν ε : ℝ}

/-- A step η on both sides of a positive maximizer. -/
theorem slope_step {φ : ℝ → ℝ} {t e : ℝ} (hd : HasDerivAt φ l t) (ht : 0 < t) (he : 0 < e) :
    ∃ η, 0 < η ∧ η < t ∧ η ≤ 1 ∧ φ t + l*η - e*η ≤ φ (t+η) ∧ φ t - l*η - e*η ≤ φ (t-η) := by
  have h1 := (hasDerivAt_iff_isLittleO.mp hd).def he
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  have hr : 0 < min ρ (min t 1) := lt_min hρ (lt_min ht one_pos)
  set η := min ρ (min t 1) / 2 with hη
  have hη0 : 0 < η := half_pos hr
  have a1 : η < ρ := (half_lt_self hr).trans_le (min_le_left _ _)
  have a2 : η < t := (half_lt_self hr).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a3 : η < 1 := (half_lt_self hr).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h3 := h2 (y := t+η) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη0]; exact a1)
  have h4 := h2 (y := t-η) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη0]; exact a1)
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη0, smul_eq_mul] at h3
  rw [sub_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hη0,
    smul_eq_mul] at h4
  refine ⟨η, hη0, a2, a3.le, ?_, ?_⟩
  · linarith [(abs_le.mp h3).1]
  · linarith [(abs_le.mp h4).1]

/-- t is a best price for the budget l, and G has no corner there. -/
structure BestPrice (G : ℝ → ℝ) (l t : ℝ) : Prop where
  nonneg : 0 ≤ t
  max : ∀ s, 0 ≤ s → G s - l*s ≤ G t - l*t
  slope : 0 < t → HasDerivAt G l t

/-- **Three prices.** A candidate with loss a and count N that is nearly best at the price p, and not
better than the optimum at the prices q and r, has a count of at most about l and a loss of at most
about G(t) - l t. T is a common scale. -/
theorem three_prices (h : BestPrice G l t) (hl : 0 < l) (hε : 0 < ε) :
    ∃ p q r δ : ℝ, 0 < p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 < δ ∧ ∀ T a N : ℝ, 0 ≤ T → 0 ≤ N →
      (G q - δ) * T ≤ a + q*N → (G r - δ) * T ≤ a + r*N → a + p*N ≤ (G p + δ) * T →
      N ≤ (l+ε) * T ∧ a ≤ (G t - l*t + ε) * T := by
  rcases h.nonneg.eq_or_lt with rfl | ht0
  · set η := min 1 (ε/(2*(l+1)))
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    have hηε : l*η + η ≤ ε/2 := by
      have h1 : η ≤ ε/(2*(l+1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hη1 : η ≤ 1 := min_le_left _ _
    refine ⟨η, 0, 0, ε*η/4, hη0, le_rfl, le_rfl, by positivity, fun T a N hT hN h1 _ h3 => ?_⟩
    have h5 := mul_le_mul_of_nonneg_right (h.max η hη0.le) hT
    have h8 := mul_nonneg hη0.le hN
    have h9 := mul_le_mul_of_nonneg_right hηε hT
    have h10 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 hε.le) hT
    have h11 := mul_nonneg hη0.le hT
    have h12 := mul_nonneg (mul_nonneg hε.le hη0.le) hT
    refine ⟨le_of_mul_le_mul_left ?_ hη0, ?_⟩ <;> linarith
  · set e := ε/(t+2)
    have he0 : 0 < e := by positivity
    have he1 : (t+2)*e = ε := by unfold e; field_simp
    obtain ⟨η, hη0, hηt, hη1, hp, hq⟩ := slope_step (h.slope ht0) ht0 (show 0 < e/4 by positivity)
    refine ⟨t, t+η, t-η, e*η/4, ht0, by positivity, by linarith, by positivity,
      fun T a N hT _ h2 h3 h4 => ?_⟩
    have k3 := mul_le_mul_of_nonneg_right hp hT
    have k4 := mul_le_mul_of_nonneg_right hq hT
    have k5 := mul_nonneg (mul_nonneg he0.le hη0.le) hT
    have c1 : (l-e)*T ≤ N := le_of_mul_le_mul_left (by linarith) hη0
    have c2 : N ≤ (l+e)*T := le_of_mul_le_mul_left (by linarith) hη0
    have heε : e ≤ ε := by linarith [mul_nonneg ht0.le he0.le]
    refine ⟨c2.trans (by gcongr), ?_⟩
    have c3 := mul_le_mul_of_nonneg_left c1 ht0.le
    have c4 : e*η*T ≤ e*T := by
      have := mul_le_mul_of_nonneg_left hη1 (mul_nonneg he0.le hT)
      linarith
    rw [← he1]
    linarith [mul_nonneg he0.le hT]

/-- The limit loss with the budget l. -/
def dual (G : ℝ → ℝ) (l : ℝ) : ℝ := ⨆ t : {t : ℝ // 0 ≤ t}, (G t - l * t)

theorem dual_eq (h : BestPrice G l t) : dual G l = G t - l*t := by
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine le_antisymm (ciSup_le fun s => h.max s s.2) ?_
  exact le_ciSup (f := fun s : {s : ℝ // 0 ≤ s} => G s - l * s)
    ⟨_, forall_mem_range.2 fun s => h.max s s.2⟩ ⟨t, h.nonneg⟩

/-- A smaller budget with nearly the same loss. -/
theorem smaller_budget (hG : ∀ l, 0 < l → ∃ t, BestPrice G l t) (hν : 0 < ν) (hε : 0 < ε) :
    ∃ l, 0 < l ∧ l < ν ∧ dual G l ≤ dual G ν + ε := by
  obtain ⟨s, hs⟩ := hG (ν/2) (half_pos hν)
  obtain ⟨u, hu⟩ := hG ν hν
  set M := G s - ν/2*s - G 0
  have hM : 0 ≤ M := by have := hs.max 0 le_rfl; unfold M; linarith
  -- the best prices for budgets above 3ν/4 are at most 4M/ν
  set ρ := min (ν/4) (ε*ν/(4*(M+1)))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ1 : ρ ≤ ν/4 := min_le_left _ _
  refine ⟨ν-ρ, by linarith, by linarith, ?_⟩
  obtain ⟨t, ht⟩ := hG (ν-ρ) (by linarith)
  rw [dual_eq ht, dual_eq hu]
  have h1 := hs.max t ht.nonneg
  have h2 := ht.max 0 le_rfl
  have h3 := hu.max t ht.nonneg
  have h4 : ν/4*t ≤ M := by
    have := mul_le_mul_of_nonneg_right hρ1 ht.nonneg
    unfold M; linarith
  have h5 : ρ*t ≤ ε := by
    have h6 : ρ*(4*(M+1)) ≤ ε*ν := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h7 := mul_le_mul_of_nonneg_left h4 hρ.le
    refine le_of_mul_le_mul_left ?_ hν
    linarith
  linarith

/-- **From prices to budgets.** Let the losses a and the counts N be nonnegative, let the least
value of a + t N tend to G(t) for every price t ≥ 0, and let every budget have a best price where G
has no corner. If κ → ν > 0, the least loss among the candidates with N ≤ κ tends to
sup over t ≥ 0 of G(t) - ν t. -/
theorem budget_of_prices {Ω ι : Type*} [Nonempty ι] {F : Filter Ω} {a N : Ω → ι → ℝ} {κ : Ω → ℝ}
    (ha : ∀ ω i, 0 ≤ a ω i) (hN : ∀ ω i, 0 ≤ N ω i)
    (hlim : ∀ t, 0 ≤ t → Tendsto (fun ω => ⨅ i, (a ω i + t * N ω i)) F (𝓝 (G t)))
    (hG : ∀ l, 0 < l → ∃ t, BestPrice G l t) (hν : 0 < ν) (hκ : Tendsto κ F (𝓝 ν)) :
    Tendsto (fun ω => ⨅ i : {i // N ω i ≤ κ ω}, a ω i) F (𝓝 (dual G ν)) := by
  have low {ω : Ω} {s : ℝ} (hs : 0 ≤ s) (i : ι) : ⨅ i, (a ω i + s * N ω i) ≤ a ω i + s * N ω i :=
    ciInf_le ⟨0, forall_mem_range.2 fun i => add_nonneg (ha ω i) (mul_nonneg hs (hN ω i))⟩ i
  -- some candidate has a count of at most κ and a loss of at most about the limit
  have up {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ω in F, ∃ i, N ω i ≤ κ ω ∧ a ω i ≤ dual G ν + ε := by
    obtain ⟨l, hl, hlν, h1⟩ := smaller_budget hG hν (half_pos hε)
    obtain ⟨t, ht⟩ := hG l hl
    obtain ⟨p, q, r, δ, hp, hq, hr, hδ, h2⟩ := three_prices ht hl
      (show 0 < min ((ν-l)/2) (ε/2) from lt_min (by linarith) (half_pos hε))
    filter_upwards [(hlim q hq).eventually_const_le (sub_lt_self _ hδ),
      (hlim r hr).eventually_const_le (sub_lt_self _ hδ),
      (hlim p hp.le).eventually_lt_const (lt_add_of_pos_right _ hδ),
      hκ.eventually_const_le (show l + (ν-l)/2 < ν by linarith)] with ω h3 h4 h5 h6
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt h5
    obtain ⟨h7, h8⟩ := h2 1 (a ω i) (N ω i) zero_le_one (hN ω i)
      (by rw [mul_one]; exact h3.trans (low hq i)) (by rw [mul_one]; exact h4.trans (low hr i))
      (by rw [mul_one]; exact hi.le)
    rw [mul_one] at h7 h8
    rw [← dual_eq ht] at h8
    exact ⟨i, by linarith [min_le_left ((ν-l)/2) (ε/2)], by linarith [min_le_right ((ν-l)/2) (ε/2)]⟩
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht⟩ := hG ν hν
    rw [dual_eq ht] at hy
    have h1 : Tendsto (fun ω => (⨅ i, (a ω i + t * N ω i)) - κ ω * t) F (𝓝 (G t - ν * t)) :=
      (hlim t ht.nonneg).sub (hκ.mul_const t)
    obtain ⟨z, hz1, hz2⟩ := exists_between hy
    filter_upwards [h1.eventually_const_lt hz2, up one_pos] with ω h2 ⟨i, hi, _⟩
    have : Nonempty {i // N ω i ≤ κ ω} := ⟨⟨i, hi⟩⟩
    refine hz1.trans_le (le_ciInf fun j => ?_)
    linarith [low (ω := ω) ht.nonneg j.1, mul_le_mul_of_nonneg_left j.2 ht.nonneg]
  · filter_upwards [up (half_pos (sub_pos.2 hy))] with ω ⟨i, h1, h2⟩
    have h3 : ⨅ i : {i // N ω i ≤ κ ω}, a ω i ≤ a ω i :=
      ciInf_le (f := fun i : {i // N ω i ≤ κ ω} => a ω i)
        ⟨0, forall_mem_range.2 fun i => ha ω i⟩ ⟨i, h1⟩
    linarith

/-- A simple condition: G is continuous on [0,∞), differentiable on (0,∞), and below a line of slope
l for every l > 0. -/
theorem bestPrice_of_smooth (hc : ContinuousOn G (Ici 0)) (hd : ∀ t, 0 < t → DifferentiableAt ℝ G t)
    (hb : ∀ l, 0 < l → ∃ M, ∀ t, 0 ≤ t → G t ≤ M + l*t) (hl : 0 < l) : ∃ t, BestPrice G l t := by
  obtain ⟨M, hM⟩ := hb (l/2) (half_pos hl)
  set R := max 0 (2*(M - G 0)/l)
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (le_max_left 0 (2*(M - G 0)/l)))
    ((hc.mono Icc_subset_Ici_self).sub (continuousOn_const.mul continuousOn_id) :
      ContinuousOn (fun s => G s - l * s) (Icc 0 R))
  have hmax (s : ℝ) (hs : 0 ≤ s) : G s - l*s ≤ G t - l*t := by
    rcases le_total s R with h1 | h1
    · exact hm ⟨hs, h1⟩
    · have h2 : G 0 - l*0 ≤ G t - l*t := hm ⟨le_rfl, le_max_left _ _⟩
      have h3 := (div_le_iff₀ hl).1 ((le_max_right 0 _).trans h1)
      linarith [hM s hs]
  refine ⟨t, ht.1, hmax, fun h0 => ?_⟩
  have h1 : IsLocalMax (fun s => G s - l*s) t := by
    filter_upwards [Ici_mem_nhds h0] with s hs using hmax s hs
  have h2 := h1.hasDerivAt_eq_zero ((hd t h0).hasDerivAt.sub ((hasDerivAt_id t).const_mul l))
  rw [mul_one, sub_eq_zero] at h2
  exact h2 ▸ (hd t h0).hasDerivAt

/-- **A corner cannot be allowed.** With the two candidates (a,N) = (0,2) and (1,0) the least value of
a + t N is min(2t,1) for every t ≥ 0. With the budget 1 the least loss is 1, but the supremum over
prices is at most 1/2. -/
theorem corner : (∀ t : ℝ, 0 ≤ t →
      ⨅ i : Bool, ((if i then 0 else 1) + t * (if i then 2 else 0)) = min (2*t) 1) ∧
    (⨅ i : {i : Bool // (if i then (2:ℝ) else 0) ≤ 1}, (if i.1 then (0:ℝ) else 1)) = 1 ∧
    dual (fun t => min (2*t) 1) 1 ≤ 1/2 := by
  refine ⟨fun t _ => ?_, ?_, ?_⟩
  · have h (i : Bool) := ciInf_le (Set.finite_range fun i : Bool =>
      (if i then (0:ℝ) else 1) + t * (if i then 2 else 0)).bddBelow i
    refine le_antisymm (le_min ((h true).trans_eq ?_) ((h false).trans_eq ?_))
      (le_ciInf fun i => ?_)
    · simp [mul_comm]
    · simp
    · cases i <;> simp [mul_comm]
  · have : Nonempty {i : Bool // (if i then (2:ℝ) else 0) ≤ 1} := ⟨⟨false, by simp⟩⟩
    have h (i : {i : Bool // (if i then (2:ℝ) else 0) ≤ 1}) : (if i.1 then (0:ℝ) else 1) = 1 := by
      obtain ⟨i, hi⟩ := i
      cases i
      · simp
      · norm_num at hi
    simp only [h, ciInf_const]
  · have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
    refine ciSup_le fun t => ?_
    rcases le_total (t:ℝ) (1/2) with h | h
    · linarith [min_le_left (2*(t:ℝ)) 1]
    · linarith [min_le_right (2*(t:ℝ)) 1]

end OracleCount.Budget

module
public import GridCounts.StableRimPathCost
import GridCounts.StableVariation
import Mathlib.Tactic

/-! # A uniform bound on the sum of bin thresholds

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Sum over the widths, the thresholds and the bin count. Each individual
threshold may depend on the sample and on the path. Taking the excess
threshold proportional to the width budget gives a bound that vanishes
with the budget, even for routes specified only by local turn bounds.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {t u K a η : ℝ} {Q : ℕ → BinTest} {j : ℕ} {x y : ℕ → ℝ} {N : ℕ → ℕ}

private theorem rimPath_congr (h : ∀ i ≤ j, x i = y i) (p : Path × Path)
    (he : rimPathTestAt Q t a K η j N x p) : rimPathTestAt Q t a K η j N y p := by
  have hw (i : ℕ) (hi : i < j) : markWidth t y i = markWidth t x i := by
    unfold markWidth
    rw [h i hi.le,h (i+1) hi]
  have hb : markBudget t y j = markBudget t x j := by
    unfold markBudget
    congr 1
    exact sum_congr rfl fun i hi => by rw [hw i (mem_range.mp hi)]
  refine ⟨hb.trans_le he.1,he.2.1,fun i hi => ?_⟩
  unfold markBound
  rw [hw i (by omega),hw (i+1) (by omega),← h i (by omega),
    ← h (i+1) (by omega),← h (i+2) (by omega)]
  exact he.2.2 i hi

def rimPathEventAt (Q : ℕ → BinTest) (u t a K η : ℝ) (k j : ℕ) :=
  {p | ∃ N x, Route (latticeSites 0 u) 0 (u*k) x j ∧ rimPathTestAt Q t a K η j N x p}

def rimPathEvent (Q : ℕ → BinTest) (u t a K : ℝ) (k j : ℕ) :=
  rimPathEventAt Q u t a K 1 k j

theorem rimPath_event_at (hη : 0 < η) (hu : 0 < u) (ht : 0 < t) (hut : u*t^5 = 1)
    (hq : ∀ n, SideRule (2/(exp 3)^n) (Q n)) (hK : 0 < K) (ha : a = exp (-1))
    (hj : 1 ≤ j) (hjk : (j:ℝ) ≤ K*t) (k : ℕ) :
    lineLaw.real (rimPathEventAt Q u t a K η k j) ≤ t^3 * exp (-(η*t)) := by
  have ha' : 0 < a := ha.symm ▸ exp_pos _
  let A := t^3 * exp (-12*K*t-η*t)
  let E (N : ℕ → ℕ) :=
    {p | ∃ x, Route (latticeSites 0 u) 0 (u*k) x j ∧ rimPathTestAt Q t a K η j N x p}
  have hc : ∀ N M, (∀ i < j-1, N i = M i) → E N ⊆ E M := by
    rintro N M he p ⟨x,hx,hs,hm,hp⟩
    have hn : ∑ i ∈ range (j-1), M i = ∑ i ∈ range (j-1), N i :=
      sum_congr rfl fun i hi => (he i (mem_range.mp hi)).symm
    refine ⟨x,hx,hs,by rwa [hn],fun i hi => ?_⟩
    rw [← he i hi]
    exact hp i hi
  have hb (N : ℕ → ℕ) :
      lineLaw.real (E N) ≤ A * 2^(j-1)*32^j * (1/2:ℝ)^(∑ i ∈ range (j-1), N i) := by
    let B := A * (2^(j-1)*(1/2:ℝ)^(∑ i ∈ range (j-1), N i))
    have hB : 0 ≤ B := by unfold B A; positivity
    refine le_trans ?_ ((mark_union (k:=k) (E:=fun x _ => rimPathTestAt Q t a K η j N x)
      hu ht hut ha' hB (fun _ _ hxy _ _ p => rimPath_congr hxy p)
      (fun _ _ hx _ _ => rimPath_cost_at hη ht hq hK ha hj hx N)).trans_eq ?_)
    · exact measureReal_mono (fun _ ⟨x,hx,h⟩ => ⟨x,hx,∅,empty_subset _,h⟩)
    · unfold B; ring
  refine (rimPath_sum (by unfold A; positivity) E hc hb).trans ?_
  have hp : (2:ℝ)^(j-1) ≤ exp j := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le j 1)).trans ?_
    have h : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
    simpa [← exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) h j
  have hp' := mark_pow (b:=32) le_rfl (by norm_num) j
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ A * exp j * exp (5*j) * exp j := by gcongr
    _ ≤ _ := by
      unfold A
      rw [mul_assoc,mul_assoc,mul_assoc,← exp_add,← exp_add,← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hjk,mul_pos hK ht]))
        (by positivity)

theorem rimPath_event (hu : 0 < u) (ht : 0 < t) (hut : u*t^5 = 1)
    (hq : ∀ n, SideRule (2/(exp 3)^n) (Q n)) (hK : 0 < K) (ha : a = markCut K (30*K+1))
    (hj : 1 ≤ j) (hjk : (j:ℝ) ≤ K*t) (k : ℕ) :
    lineLaw.real (rimPathEvent Q u t a K k j) ≤ t^3 * exp (-t) := by
  have ha' : a = exp (-1) := by rw [ha,markCut,neg_div,div_self (by positivity)]
  simpa only [rimPathEvent,one_mul] using rimPath_event_at one_pos hu ht hut hq hK ha' hj hjk k

private theorem sparsePath_rare_at (hη : 0 < η) (hK : 0 < K) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ Q : ℕ → BinTest, (∀ n, SideRule (2/(exp 3)^n) (Q n)) →
      ∀ k : ℕ, 0 < k →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
        (∀ i, i+2 ≤ j → |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤ x (i+2)-x i) →
        markBudget t x j ≤ K*t →
        ∀ N : ℕ → ℕ, (∀ i < j-1, Q (N i) (linePath p) (x (i+1)) (x (i+2))) →
          ((∑ i ∈ range (j-1), N i:ℕ):ℝ) ≤ (30*K+η)*t := by
  let a := exp (-1)
  have hn := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (stable_large_scale.const_mul_atTop hη)).const_mul (K/η^4)
  rw [mul_zero] at hn
  filter_upwards [self_mem_nhdsWithin,hn.eventually (ge_mem_nhds hq)] with u hu hq' Q hQ k hk
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  let I := Finset.Icc 1 ⌊K*t⌋₊
  let F := rimPathEventAt Q u t a K η k
  refine ⟨⋃ i ∈ I, F i,?_,?_⟩
  · refine (measureReal_biUnion_finset_le I F).trans ?_
    have h (i : ℕ) (hi : i ∈ I) : lineLaw.real (F i) ≤ t^3*exp (-(η*t)) := by
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
      exact rimPath_event_at hη hu ht hut hQ hK rfl hl (Nat.le_floor_iff (by positivity) |>.mp hr) k
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul,show I.card = ⌊K*t⌋₊ by simp [I,Nat.card_Icc]]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans ?_
    calc
      _ = K/η^4*((η*t)^4*exp (-(η*t))) := by field_simp
      _ ≤ q := hq'
  · intro p hp x j hx hb hbudget N hN
    by_contra! h
    have hj : 1 ≤ j := by
      by_contra! he
      have hz : u*k = 0 := hx.right.symm.trans (by rw [show j = 0 by omega,hx.left])
      exact (show 0 < u*k by positivity).ne' hz
    have hjI : j ∈ I := Finset.mem_Icc.mpr ⟨hj,(Nat.le_floor_iff (by positivity)).mpr
      ((markBudget_ge ht hx.inc).trans hbudget)⟩
    refine hp (Set.mem_biUnion hjI ⟨N,x,hx,hbudget,h.le,fun i hi =>
      ⟨(hb i (by omega)).trans ?_,hN i hi⟩⟩)
    simp only [markBound,Finset.notMem_empty,ite_false]
    rw [le_div_iff₀ (by positivity),show (x (i+2)-x i)*t^2 =
      markWidth t x i + markWidth t x (i+1) by unfold markWidth; ring]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem sparsePath_rare (hK : 0 < K) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ Q : ℕ → BinTest, (∀ n, SideRule (2/(exp 3)^n) (Q n)) →
      ∀ k : ℕ, 0 < k →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
        (∀ i, i+2 ≤ j → |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤ x (i+2)-x i) →
        markBudget t x j ≤ K*t →
        ∀ N : ℕ → ℕ, (∀ i < j-1, Q (N i) (linePath p) (x (i+1)) (x (i+2))) →
          ((∑ i ∈ range (j-1), N i:ℕ):ℝ) ≤ (31*K)*t := by
  simpa only [show 30*K+K = 31*K by ring] using sparsePath_rare_at hK hK hq

theorem rimPath_rare (hK : 0 < K) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ Q : ℕ → BinTest, (∀ n, SideRule (2/(exp 3)^n) (Q n)) →
      ∀ k : ℕ, 0 < k →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
        ∀ ⦃T : Set ℝ⦄, BestPath T (fee (linePath p) id 0) x j → markBudget t x j ≤ K*t →
        ∀ N : ℕ → ℕ, (∀ i < j-1, Q (N i) (linePath p) (x (i+1)) (x (i+2))) →
          ((∑ i ∈ range (j-1), N i:ℕ):ℝ) ≤ (30*K+1)*t := by
  filter_upwards [sparsePath_rare_at one_pos hK hq] with u hu Q hQ k hk
  obtain ⟨E,hE,he⟩ := hu Q hQ k hk
  refine ⟨E,hE,?_⟩
  intro p hp x j hx T hb
  refine he p hp hx (fun i hi => (hb.turn_le_avg hi).trans ?_)
  linarith only [hx.inc i (by omega),hx.inc (i+1) (by omega)]

end OracleCount.GridCone

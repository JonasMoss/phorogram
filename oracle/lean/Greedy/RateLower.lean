import Greedy.RateTame
import Greedy.RateExists
import SharpRisk.Main
import Count.BufferPatch

/-!
# No greedy tree beats the least loss

The least loss over all partitions uses bins [l,r). A cut that sends an observation at the cut to the
left is a limit of such bins, with the cut a little further right. So for almost every sample the least
loss is at most the loss of every greedy tree, and the sharp lower bound for the least loss applies.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open OracleCount.GeneralPilot OracleCount.SharpRisk
open scoped Topology
noncomputable section
namespace GreedyStuck

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ}

/-- Without ties a cut has the count of places a little to its right, or of its own place. -/
theorem Cut.nudge (hX : Function.Injective X) (c : Cut (List.ofFn X)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x, c.x ≤ x ∧ x < c.x + δ ∧ (n:ℝ) * leftCDF X x = c.k := by
  have hcard (x : ℝ) : (n:ℝ) * leftCDF X x = ((Finset.univ.filter fun i => X i < x).card : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n:ℝ) ≠ 0 := by positivity
      rw [leftCDF, mul_div_cancel₀ _ this, Finset.sum_boole]
  have h1 := c.below
  have h2 := c.above
  rw [countP_card] at h1 h2
  by_cases h : c.k = (Finset.univ.filter fun i => X i < c.x).card
  · exact ⟨c.x, le_rfl, by linarith, by rw [hcard, h]⟩
  · have h3 := (c.k_mem hX).2
    rw [hcard] at h3
    have h3' : c.k ≤ (Finset.univ.filter fun i => X i < c.x).card + 1 := by exact_mod_cast h3
    -- the next observation to the right
    obtain ⟨y, hy, hy'⟩ : ∃ y, c.x < y ∧ ∀ i, c.x < X i → y ≤ X i := by
      have : ∀ᶠ y in 𝓝[>] c.x, ∀ i, c.x < X i → y ≤ X i := by
        refine eventually_all.mpr fun i => ?_
        by_cases hi : c.x < X i
        · filter_upwards [Ioo_mem_nhdsGT hi] with y hy _ using hy.2.le
        · exact Eventually.of_forall fun y h => absurd h hi
      obtain ⟨y, h4, h5⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨y, h5, h4⟩
    have h6 : c.x < min y (c.x + δ/2) := lt_min hy (by linarith)
    refine ⟨min y (c.x + δ/2), h6.le, (min_le_right _ _).trans_lt (by linarith), ?_⟩
    rw [hcard]
    have h7 : (Finset.univ.filter fun i => X i < min y (c.x + δ/2)) =
        Finset.univ.filter fun i => X i ≤ c.x := by
      refine Finset.filter_congr fun i _ => ⟨fun h8 => ?_, fun h8 => h8.trans_lt h6⟩
      by_contra! h9
      exact ((hy' i h9).trans_lt (h8.trans_le (min_le_left _ _))).false
    have h8 : (Finset.univ.filter fun i => X i < c.x).card < (Finset.univ.filter fun i => X i ≤ c.x).card :=
      lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm h)) h2
    rw [h7]
    -- at most one observation sits at the cut
    have h9 : (Finset.univ.filter fun i => X i ≤ c.x).card ≤
        (Finset.univ.filter fun i => X i < c.x).card + 1 := by
      let d : Cut (List.ofFn X) := ⟨c.x, (Finset.univ.filter fun i => X i ≤ c.x).card,
        by rw [countP_card]; exact h8.le, by rw [countP_card]⟩
      have := (d.k_mem hX).2
      rw [hcard] at this
      exact_mod_cast this
    have : (Finset.univ.filter fun i => X i ≤ c.x).card = c.k := by omega
    rw [this]

/-- Loss of one bin with a given count, as a function of its ends. -/
def cost (f : ℝ → ℝ) (m : ℝ) (p : ℝ × ℝ) : ℝ := ∫ x in p.1..p.2, (m/(p.2-p.1) - f x)^2

theorem cost_cont (hf : Continuous f) (m : ℝ) {p : ℝ × ℝ} (hp : p.1 < p.2) :
    ContinuousAt (cost f m) p := by
  have e : ∀ q : ℝ × ℝ, cost f m q = (prim (fun x => f x ^ 2) q.2 - prim (fun x => f x ^ 2) q.1) +
      (m/(q.2-q.1))^2*(q.2-q.1) - 2*(m/(q.2-q.1)) * (prim f q.2 - prim f q.1) := fun q => by
    rw [cost, bin_eq (hf.intervalIntegrable _ _) ((hf.pow 2).intervalIntegrable _ _),
      prim_sub (f := fun x => f x ^ 2) (hf.pow 2), prim_sub hf]
  rw [show cost f m = _ from funext e]
  have h1 := prim_cont hf
  have h2 := prim_cont (f := fun x => f x ^ 2) (hf.pow 2)
  have h6 : Continuous fun q : ℝ × ℝ => q.2 - q.1 := by fun_prop
  have h3 : ContinuousAt (fun q : ℝ × ℝ => m/(q.2-q.1)) p :=
    continuousAt_const.div h6.continuousAt (sub_pos.mpr hp).ne'
  have h4 : Continuous fun q : ℝ × ℝ => prim (fun x => f x ^ 2) q.2 - prim (fun x => f x ^ 2) q.1 := by
    fun_prop
  have h5 : Continuous fun q : ℝ × ℝ => prim f q.2 - prim f q.1 := by fun_prop
  exact (h4.continuousAt.add ((h3.pow 2).mul h6.continuousAt)).sub
    ((continuousAt_const.mul h3).mul h5.continuousAt)

theorem binLossOf_cost {k m u v : ℝ} (huv : u ≤ v) (hu : (n:ℝ) * leftCDF X u = k)
    (hv : (n:ℝ) * leftCDF X v = m) (hn : 0 < n) : binLossOf f X u v = cost f ((m-k)/n) (u,v) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have e : sampleHeight X u v = (m-k)/n/(v-u) := by
    rw [sampleHeight, sampleMass_eq X huv, ← hu, ← hv]; field_simp
  rw [binLossOf, cost, e]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- Every finite set of cuts is almost matched by bins of the form [l,r). -/
theorem near_bins (hf : Continuous f) (hX : Function.Injective X) (hn : 0 < n)
    {r : Cut (List.ofFn X)} (hr : (n:ℝ) * leftCDF X r.x = r.k) (cs : List (Cut (List.ofFn X))) :
    ∀ l, Cuts l cs r → ∀ ε > 0, ∃ δ > 0, ∀ u, l.x ≤ u → u < l.x + δ →
      (n:ℝ) * leftCDF X u = l.k → ∃ B : Bins, Patch (fun _ => True) u r.x B ∧
        lossOf f X B ≤ loss f l cs r + ε := by
  have hone (l c : Cut (List.ofFn X)) (h : l.x < c.x) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, δ ≤ (c.x-l.x) ∧
      ∀ u v, l.x ≤ u → u < l.x+δ → c.x ≤ v → v < c.x+δ →
        cost f (((c.k:ℝ)-l.k)/n) (u,v) ≤ loss f l [] c + ε := by
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.mp
      (cost_cont hf (((c.k:ℝ)-l.k)/n) (p := (l.x, c.x)) h) ε hε
    refine ⟨min δ (c.x-l.x), lt_min hδ (sub_pos.mpr h), min_le_right _ _, fun u v h2 h3 h4 h5 => ?_⟩
    have h6 := min_le_left δ (c.x-l.x)
    have h7 := h1 (x := (u,v)) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h2),
        abs_of_nonneg (sub_nonneg.mpr h4)]
      constructor <;> linarith)
    rw [Real.dist_eq] at h7
    have h8 : cost f (((c.k:ℝ)-l.k)/n) (l.x, c.x) = loss f l [] c := by
      simp only [cost, loss, hist, height, List.length_ofFn]
    linarith [(abs_lt.mp h7).2]
  induction cs with
  | nil =>
    intro l hi ε hε
    have hlr : l.x < r.x := increasing_nil.mp hi
    obtain ⟨δ, hδ, hδ', h⟩ := hone l r hlr hε
    refine ⟨δ, hδ, fun u h1 h2 h3 => ⟨{(u, r.x)}, Patch.singleton (by linarith) trivial trivial, ?_⟩⟩
    rw [lossOf, Finset.sum_singleton, binLossOf_cost (by linarith) h3 hr hn]
    exact h u r.x h1 h2 le_rfl (by linarith)
  | cons c cs ih =>
    intro l hi ε hε
    obtain ⟨hlc, hcr⟩ := increasing_cons.mp hi
    obtain ⟨δ₁, hδ₁, h1⟩ := ih c hcr (ε/2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hδ₂', h2⟩ := hone l c hlc (half_pos hε)
    obtain ⟨v, hv1, hv2, hv3⟩ := c.nudge hX (lt_min hδ₁ (lt_min hδ₂ (sub_pos.mpr hcr.lt)))
    have k1 := min_le_left δ₁ (min δ₂ (r.x-c.x))
    have k2 := (min_le_right δ₁ (min δ₂ (r.x-c.x))).trans (min_le_left _ _)
    have k3 := (min_le_right δ₁ (min δ₂ (r.x-c.x))).trans (min_le_right _ _)
    obtain ⟨B, hB, hB'⟩ := h1 v hv1 (by linarith) hv3
    refine ⟨δ₂, hδ₂, fun u h3 h4 h5 => ?_⟩
    have huv : u < v := by linarith
    have hS : Patch (fun _ => True) u v {(u,v)} := Patch.singleton huv trivial trivial
    refine ⟨{(u,v)} ∪ B, hS.append hB huv.le (by linarith), ?_⟩
    rw [hS.lossOf_append hB, (loss_cons hi (hf.intervalIntegrable _ _)
      ((hf.pow 2).intervalIntegrable _ _)).2 c cs rfl, lossOf, Finset.sum_singleton,
      binLossOf_cost huv.le h5 hv3 hn]
    linarith [h2 u v h3 h4 hv1 (by linarith)]

/-- For almost every sample no finite set of cuts of [0,1] has less than the least loss. -/
theorem oracle_le (h : H1Density f) (hn : 0 < n) : ∀ᵐ X ∂sampleLaw f n,
    ∀ cs, Cuts (left (List.ofFn X)) cs (right (List.ofFn X)) →
      oracleLoss f X ≤ loss f (left (List.ofFn X)) cs (right (List.ofFn X)) := by
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  filter_upwards [hreg] with X hX cs hcs
  have hinj : Function.Injective X := fun i j hij => hX.inj (by
    change prim (ext f) (X i) = prim (ext f) (X j); rw [hij])
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h0 : (n:ℝ) * leftCDF X 0 = (left (List.ofFn X)).k := by
    change _ = ((List.countP (fun y => y < 0) (List.ofFn X) : ℕ) : ℝ)
    rw [countP_card, leftCDF, mul_div_cancel₀ _ hn', Finset.sum_boole]
  have h1 : (n:ℝ) * leftCDF X (right (List.ofFn X)).x = (right (List.ofFn X)).k := by
    change (n:ℝ) * leftCDF X 1 = ((List.countP (fun y => y ≤ 1) (List.ofFn X) : ℕ) : ℝ)
    rw [countP_card, leftCDF, mul_div_cancel₀ _ hn', Finset.sum_boole]
    congr 2
    exact Finset.filter_congr fun i _ => ⟨fun h => h.le, fun _ => (hX.mem i).2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h2⟩ := near_bins h.dens.cont hinj hn h1 cs _ hcs ε hε
  obtain ⟨B, hB, hB'⟩ := h2 0 le_rfl (lt_add_of_pos_right _ hδ) h0
  have hB'' : FreePartition B := ⟨hB.proper, hB.knots, hB.sep, hB.covers⟩
  rw [loss_congr (fun x hx => (ext_eq hx).symm) cs le_rfl zero_le_one le_rfl, ← oracleLoss_ext]
  refine (oracleLoss_le (ext f) X hB'').trans ?_
  rwa [hB''.histLoss_cont X h.dens.cont]

end GreedyStuck

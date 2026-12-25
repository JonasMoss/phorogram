module

public import TameBins.EnvelopeLocal
public import TameBins.ZoneInterface
public import TameBins.RestSeg
public import TameBins.GapSeg
import Mathlib.Tactic

/-!
# From best parts of histograms to near-best partitions

The knots of a best part have left or right counts, and the ends are arbitrary. A small shift gives a
list with left counts whose ends are rational, or ends of the window, with the same contents. By
`seg_limit` its loss is nearly the least one between its ends (`exists_near`). So a bound for all
near-best partitions with such ends is a bound for all best parts and best histograms
(`envelops_of`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open FreeCuts (Knot below upto loss binLoss bins)
open Gap (knots)
open Rigid (IsSeg binsOf cost_binsOf partOn_binsOf exists_knots markNum)
open OracleCount (Bins Batch draw)
open OracleCount.CLT (winCost markCost_false markOcc markCnt markSet_false)
open OracleCount.AlmostSure (PartOn occ)

variable {n : ℕ} {X : Fin n → ℝ} {f F : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {p q z : Knot}
  {a b y ε : ℝ}

/-- The rational numbers and the two ends of the window. -/
def ends (a b : ℝ) : Set ℝ := range ((↑) : ℚ → ℝ) ∪ {a, b}

theorem ends_countable (a b : ℝ) : (ends a b).Countable :=
  (countable_range _).union (by simp)

/-- Each knot is a limit of knots with left counts and places in `ends a b`. -/
theorem exists_left (hX : Function.Injective X) (ha : ∀ i, X i ≠ a) (hb : ∀ i, X i ≠ b)
    (hz : z.1 ∈ Icc a b) (h : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 z.1) ∧
      ∀ k, t k ∈ ends a b ∧ t k ∈ Icc a b ∧ below X (t k) = z.2 := by
  suffices hc : z.1 ∈ closure {t | t ∈ ends a b ∧ t ∈ Icc a b ∧ below X t = z.2} by
    obtain ⟨t, h1, h2⟩ := mem_closure_iff_seq_limit.1 hc
    exact ⟨t, h2, h1⟩
  by_cases he : z.1 = a ∨ z.1 = b
  · have h0 : below X z.1 = upto X z.1 := by
      unfold below upto
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨le_of_lt, fun h => lt_of_le_of_ne h ?_⟩
      rcases he with e | e <;> rw [e]
      exacts [ha i, hb i]
    exact subset_closure ⟨.inr (by simpa using he), hz, by omega⟩
  push Not at he
  have h1 : a < z.1 := lt_of_le_of_ne hz.1 (Ne.symm he.1)
  have h2 : z.1 < b := lt_of_le_of_ne hz.2 he.2
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hn : ∀ᶠ t in 𝓝 z.1, dist z.1 t < ε ∧ t ∈ Icc a b := by
    filter_upwards [Metric.ball_mem_nhds z.1 hε, Icc_mem_nhds h1 h2] with t h3 h4
    exact ⟨by rwa [dist_comm], h4⟩
  rcases count_cases hX h.1 h.2 with e | ⟨e, -⟩
  · have h3 : ∀ᶠ t in 𝓝[<] z.1, below X t = z.2 := by
      filter_upwards [FreeCuts.below_left X z.1, self_mem_nhdsWithin] with t h4 h5
      have := FreeCuts.below_mono X (le_of_lt h5); omega
    obtain ⟨l, h4, h5⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1
      (h3.and (mem_nhdsWithin_of_mem_nhds hn))
    obtain ⟨r, h6, h7⟩ := exists_rat_btwn h4
    obtain ⟨h8, h9, h10⟩ := h5 ⟨h6, h7⟩
    exact ⟨r, ⟨.inl ⟨r, rfl⟩, h10, h8⟩, h9⟩
  · have h3 : ∀ᶠ t in 𝓝[>] z.1, below X t = z.2 := by
      filter_upwards [FreeCuts.upto_right X z.1, self_mem_nhdsWithin] with t h4 h5
      have := FreeCuts.below_le_upto X t
      have := FreeCuts.upto_le_below X h5; omega
    obtain ⟨l, h4, h5⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
      (h3.and (mem_nhdsWithin_of_mem_nhds hn))
    obtain ⟨r, h6, h7⟩ := exists_rat_btwn h4
    obtain ⟨h8, h9, h10⟩ := h5 ⟨h6, h7⟩
    exact ⟨r, ⟨.inl ⟨r, rfl⟩, h10, h8⟩, h9⟩

/-- A list with other places and the same numbers. -/
def replace (τ : Knot → ℝ) (s : List Knot) : List Knot := s.map fun z => (τ z, z.2)

theorem bins_replace (τ : Knot → ℝ) : ∀ s, bins (replace τ s) = bins s
  | [] => rfl
  | [_] => rfl
  | p :: q :: s => by
    have := bins_replace τ (q :: s)
    simp only [replace, List.map_cons, bins] at this ⊢
    rw [this]

theorem steps_replace {τ : ℕ → Knot → ℝ} : ∀ s, Steps s →
    (∀ z ∈ s, Tendsto (fun k => τ k z) atTop (𝓝 z.1)) → ∀ᶠ k in atTop, Steps (replace (τ k) s)
  | [], _, _ => .of_forall fun _ => by simp [replace]
  | [_], _, _ => .of_forall fun _ => by simp [replace]
  | p :: q :: s, h, hτ => by
    have h1 := List.isChain_cons_cons.1 h
    filter_upwards [steps_replace (q :: s) h1.2 fun z hz => hτ z (List.mem_cons_of_mem _ hz),
      (hτ p (by simp)).eventually_lt (hτ q (by simp)) h1.1.1] with k h2 h3
    exact List.isChain_cons_cons.2 ⟨⟨h3, h1.1.2⟩, h2⟩

theorem loss_replace (hf : Integrable f) {τ : ℕ → Knot → ℝ} : ∀ s, Steps s →
    (∀ z ∈ s, Tendsto (fun k => τ k z) atTop (𝓝 z.1)) →
      Tendsto (fun k => loss f n (replace (τ k) s)) atTop (𝓝 (loss f n s))
  | [], _, _ => by simp [replace, loss]
  | [_], _, _ => by simp [replace, loss]
  | p :: q :: s, h, hτ => by
    have h1 := List.isChain_cons_cons.1 h
    exact (Gap.bin_ends hf (hτ p (by simp)) (hτ q (by simp)) h1.1.1).add
      (loss_replace hf (q :: s) h1.2 fun z hz => hτ z (List.mem_cons_of_mem _ hz))

theorem loss_eqOn (h : ∀ x ∈ Icc a b, f x = F x) (hs : Steps s) (hp : ∀ z ∈ s, z.1 ∈ Icc a b) :
    loss f n s = loss F n s := by
  have e : Gap.move 0 1 = id := by funext z; simp [Gap.move]
  have := Gap.loss_move (n := n) (g := F) (t := 0) (c := 1) ⟨one_pos, fun x hx => by
    simpa using h x hx⟩ s hs hp
  simpa [e] using this

/-- **A best part gives a near-best partition** with the same number of bins. -/
theorem exists_near (hf : Density f) (hn : 0 < n) (hX : Function.Injective X)
    (ha : ∀ i, X i ≠ a) (hb : ∀ i, X i ≠ b) (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x)
    (hI : Icc a b ⊆ D) (hs : Rigid.IsBest f n (knots D X) p q s) (hp : a ≤ p.1) (hq : q.1 ≤ b)
    (hpq : p.1 < q.1) (hε : 0 < ε) : ∃ a' ∈ ends a b, ∃ c' ∈ ends a b, a ≤ a' ∧ a' < c' ∧ c' ≤ b ∧
      ∃ P, NearBest F n (draw n X) a' c' ε P ∧
        (occ (draw n X) P).card = (contents s).length := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hin : ∀ z ∈ s, z.1 ∈ Icc a b := fun z hz =>
    Icc_subset_Icc hp hq (Rest.seg_places hs.1 z hz)
  have key (z : Knot) : ∃ t : ℕ → ℝ, z ∈ s → Tendsto t atTop (𝓝 z.1) ∧
      ∀ k, t k ∈ ends a b ∧ t k ∈ Icc a b ∧ below X (t k) = z.2 := by
    by_cases hz : z ∈ s
    · obtain ⟨t, ht⟩ := exists_left hX ha hb (hin z hz) (hs.1.mem z hz).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨fun _ => 0, fun h => absurd h hz⟩
  choose τ hτ using key
  have hps := List.mem_of_head? hs.1.first
  have hqs := List.mem_of_getLast? hs.1.last
  have hlim : ∀ z ∈ s, Tendsto (fun k => τ z k) atTop (𝓝 z.1) := fun z hz => (hτ z hz).1
  -- the loss of the shifted list is nearly the least one
  have hbest : ∀ᶠ k in atTop, ∀ s', IsSeg (knots (Icc a b) X) (τ p k, p.2) (τ q k, q.2) s' →
      loss f n s ≤ loss f n s' + ε / n / 2 := by
    by_contra hc
    obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hc)
    push Not at h1
    obtain ⟨s₀, h2, h3⟩ := Gap.seg_limit (X := X) (i := p.2) (N := q.2) hf isClosed_Icc hn
      ((hlim p hps).comp hφ.tendsto_atTop) ((hlim q hqs).comp hφ.tendsto_atTop)
      (tendsto_const_nhds (x := loss f n s - ε / n / 2)) fun k => by
        obtain ⟨s', h2, h3⟩ := h1 k
        exact ⟨s', h2, by linarith⟩
    have h4 := hs.2 s₀ ⟨h2.chain, h2.first, h2.last, fun z hz =>
      ⟨hI (h2.mem z hz).1, (h2.mem z hz).2⟩⟩
    have : 0 < ε / n / 2 := by positivity
    linarith
  obtain ⟨k, h1, h2, h3, h4⟩ := (hbest.and ((steps_replace (τ := fun k z => τ z k) s hs.1.chain
    hlim).and (((loss_replace (n := n) hf.integrable (τ := fun k z => τ z k) s hs.1.chain
    hlim).eventually_lt_const (show loss f n s < loss f n s + ε / n / 2 by
      linarith [show 0 < ε / n / 2 by positivity])).and
    ((hlim p hps).eventually_lt (hlim q hqs) hpq)))).exists
  obtain ⟨e1, i1, b1⟩ := (hτ p hps).2 k
  obtain ⟨e2, i2, b2⟩ := (hτ q hqs).2 k
  set s₁ := replace (fun z => τ z k) s with hs₁
  have f1 : s₁.head? = some (τ p k, below X (τ p k)) := by simp [hs₁, replace, hs.1.first, b1]
  have f2 : s₁.getLast? = some (τ q k, below X (τ q k)) := by simp [hs₁, replace, hs.1.last, b2]
  have f3 : ∀ z ∈ s₁, z.1 ∈ Icc a b ∧ z.2 = markNum X (fun _ => false) z.1 := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨-, i3, b3⟩ := (hτ y hy).2 k
    exact ⟨i3, by simp [markNum, b3]⟩
  -- the cost of a list in terms of its loss
  have cost {t : List Knot} (t0 : t.head? = some (τ p k, below X (τ p k))) (t1 : Steps t)
      (t2 : t.getLast? = some (τ q k, below X (τ q k)))
      (t3 : ∀ z ∈ t, z.1 ∈ Icc a b ∧ z.2 = markNum X (fun _ => false) z.1) :
      PartOn (τ p k) (τ q k) (binsOf t) ∧ winCost F n (draw n X) (binsOf t) =
        n * (loss f n t + ∫ x in τ p k..τ q k, F x ^ 2) ∧
          (occ (draw n X) (binsOf t)).card = bins t := by
    obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.1 t0
    have h5 := cost_binsOf (X := X) (σ := fun _ => false) hF _ _ t1 t2 fun z hz => (t3 z hz).2
    rw [markCost_false, ← loss_eqOn h t1 fun z hz => (t3 z hz).1] at h5
    refine ⟨(partOn_binsOf _ _ t1 t2).2, h5.1, ?_⟩
    rw [← h5.2]; congr 1
  obtain ⟨c1, c2, c3⟩ := cost f1 h2 f2 f3
  refine ⟨_, e1, _, e2, i1.1, h4, i2.2, _, ⟨c1, fun Q hQ => ?_⟩, by
    rw [c3, hs₁, bins_replace, contents_length]⟩
  obtain ⟨t, t1, t2, t3, rfl⟩ := exists_knots X (τ q k) _ _ Q le_rfl h4.le hQ
  have t4 : ∀ z ∈ (τ p k, below X (τ p k)) :: t, z.2 = below X z.1 := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    exacts [rfl, t3 z hz]
  have t5 : IsSeg (knots univ X) (τ p k, below X (τ p k)) (τ q k, below X (τ q k))
      ((τ p k, below X (τ p k)) :: t) := ⟨t1, rfl, t2, fun z hz => ⟨mem_univ _,
        (t4 z hz).ge, (t4 z hz) ▸ FreeCuts.below_le_upto X _⟩⟩
  have t6 : ∀ z ∈ (τ p k, below X (τ p k)) :: t, z.1 ∈ Icc a b := fun z hz =>
    Icc_subset_Icc i1.1 i2.2 (Rest.seg_places t5 z hz)
  have h5 := h1 _ ⟨t1, by simp [b1], by rw [t2, b2], fun z hz => ⟨t6 z hz, (t5.mem z hz).2⟩⟩
  rw [c2, (cost rfl t1 t2 fun z hz => ⟨t6 z hz, by simp [markNum, t4 z hz]⟩).2.1]
  have h6 : (n : ℝ) * (ε / n / 2) = ε / 2 := by field_simp
  nlinarith

/-- **The bins in a window** are the bins between its first knot and its last one. -/
theorem inside_eq (hst : Steps s) : Rest.inside (Icc a b) s = 0 ∨ ∃ u p m q v,
    s = u ++ p :: (m ++ q :: v) ∧ a ≤ p.1 ∧ q.1 ≤ b ∧
      Rest.inside (Icc a b) s = (contents (p :: (m ++ [q]))).length := by
  classical
  set t := s.filter (fun z => z.1 ∈ Icc a b) with ht
  have h1 : Rest.inside (Icc a b) s = bins t := by
    rw [Rest.inside_filter ordConnected_Icc _ hst, Rest.inside_univ]
  have hmem {z : Knot} : z ∈ t ↔ z ∈ s ∧ z.1 ∈ Icc a b := by simp [ht]
  have hts : t.Pairwise fun a b => a.1 < b.1 ∧ a.2 ≤ b.2 := (Rest.steps_iff.1 hst).filter _
  rcases List.eq_nil_or_concat t with h2 | ⟨l, q, h2⟩
  · exact .inl (by simp [h1, h2, bins])
  rw [List.concat_eq_append] at h2
  rcases l with - | ⟨p, l⟩
  · exact .inl (by simp [h1, h2, bins])
  rw [h2] at hts
  have hps := hmem.1 (h2 ▸ (by simp) : p ∈ t)
  have hqs := hmem.1 (h2 ▸ (by simp) : q ∈ t)
  have h3 := List.pairwise_append.1 hts
  have hpq : p.1 < q.1 := (h3.2.2 p (by simp) q (by simp)).1
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split hst hps.1 hqs.1 hpq
  refine .inr ⟨u, p, m, q, v, rfl, hps.2.1, hqs.2.2, ?_⟩
  have h4 : Rest.inside (Icc a b) (u ++ p :: (m ++ q :: v)) =
      Rest.inside (Icc p.1 q.1) (u ++ p :: (m ++ q :: v)) := by
    rw [Rest.inside_filter ordConnected_Icc _ hst, Rest.inside_filter ordConnected_Icc _ hst]
    congr 1
    refine List.filter_congr fun z hz => decide_eq_decide.2 ⟨fun h5 => ?_, fun h5 =>
      ⟨hps.2.1.trans h5.1, h5.2.trans hqs.2.2⟩⟩
    have h6 : z ∈ t := hmem.2 ⟨hz, h5⟩
    rw [h2] at h6
    constructor
    · rcases List.mem_cons.1 h6 with rfl | h7
      · exact le_rfl
      · exact ((List.pairwise_cons.1 hts).1 z h7).1.le
    · rcases List.mem_append.1 h6 with h7 | h7
      · exact (h3.2.2 z h7 q (by simp)).1.le
      · simp only [List.mem_singleton] at h7; rw [h7]
  rw [h4, Rest.inside_part hst, ← contents_length]

/-- **From near-best partitions to all best parts and best histograms.** -/
theorem envelops_of (hf : Density f) (hn : 0 < n) (hX : Function.Injective X)
    (ha : ∀ i, X i ≠ a) (hb : ∀ i, X i ≠ b) (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x)
    (hε : 0 < ε) (hy : 0 ≤ y) (H : ∀ a' ∈ ends a b, ∀ c' ∈ ends a b, a ≤ a' → a' < c' → c' ≤ b →
      ∀ P, NearBest F n (draw n X) a' c' ε P → ((occ (draw n X) P).card : ℝ) ≤ y) :
    Zone.Envelops f X a b y := by
  have part : ∀ D : Set ℝ, Icc a b ⊆ D → ∀ (p q : Knot) (l : List Knot), a ≤ p.1 → q.1 ≤ b →
      Rigid.IsBest f n (knots D X) p q l → ((contents l).length : ℝ) ≤ y := by
    intro D hI p q l hp hq hs
    by_cases hpq : p.1 < q.1
    · obtain ⟨a', h1, c', h2, h3, h4, h5, P, h6, h7⟩ :=
        exists_near hf hn hX ha hb hF h hI hs hp hq hpq hε
      rw [← h7]; exact H a' h1 c' h2 h3 h4 h5 P h6
    · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hs.1.first
      rcases t with - | ⟨z, t⟩
      · simpa [contents] using hy
      · have h1 := (List.isChain_cons_cons.1 hs.1.chain).1.1
        exact absurd (h1.trans_le (Gap.seg_le (Gap.seg_tail hs.1)).1) hpq
  refine ⟨part, fun D hI s hs => ?_⟩
  rcases inside_eq hs.1.chain with h0 | ⟨u, p, m, q, v, rfl, h1, h2, h3⟩
  · rw [h0]; simpa using hy
  · rw [h3]; exact part D hI p q _ h1 h2 (Gap.isBest_part hs)

end TameBins.Envelope

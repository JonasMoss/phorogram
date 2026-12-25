module

public import TameBins.EnvelopeKnots
public import CountClt.IntervalMeas
import Mathlib.Tactic

/-!
# The contents of the best partitions of an interval

`parts f n a b w` is the set of the contents of the best partitions of `[a,b)`, as limits of partitions
close to the least cost. It depends on the data in `[a,b)` only, it is measurable (`parts_measurable`),
and for a sample it consists of the contents of the best parts with the knots `a` and `b`
(`parts_of_best`, `best_of_parts`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open FreeCuts (Knot below upto loss bins)
open OracleCount (Bins Batch draw)
open OracleCount.AlmostSure hiding below
open OracleCount.CLT hiding upto
open Rigid (IsSeg binsOf partOn_binsOf cost_binsOf exists_knots markNum mem_binsOf)
open Envelope (NearBest replace exists_left steps_replace loss_replace loss_eqOn)
open Gap (knots)

variable {n : ℕ} {f F : ℝ → ℝ} {a b y ε : ℝ} {w : Batch} {P : Bins} {X : Fin n → ℝ} {D : Set ℝ}
  {t : List Knot} {c : Multiset ℕ}

/-- The contents of one bin. -/
def one (k : ℕ) : Multiset ℕ := if 0 < k then {k} else 0

/-- The contents of the occupied bins. -/
def sizes (w : Batch) (P : Bins) : Multiset ℕ := ∑ e ∈ P, one (cnt w e.1 e.2)

/-- The contents of the best partitions of `[a,b)`. -/
def parts (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : Set (Multiset ℕ) :=
  {c | ∀ ε : ℝ, 0 < ε → ∃ P, NearBest f n w a b ε P ∧ sizes w P = c}

/-! ## Measurability -/

theorem exists_rat (hf : Continuous f) (hn : 0 < n) (hab : a < b) (hP : PartOn a b P)
    (hy : winCost f n w P < y) : ∃ Q ∈ ratBins a b, PartOn a b Q ∧
      sizes w Q = sizes w P ∧ winCost f n w Q < y := by
  classical
  have h := ratShift_left a b
  let S : Finset ℝ := knotSet P ∪ {a, b}
  have hS (x) (hx : x ∈ knotSet P) : x ∈ (S : Set ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_union_left _ hx)
  have hmono := h.mono_on S
  have hc : ∀ᶠ i in atTop, ∀ e ∈ P,
      cnt w (ratShift a b i e.1) (ratShift a b i e.2) = cnt w e.1 e.2 :=
    (Finset.eventually_all _).mpr fun e he => by
      refine cnt_left w (h.lim _) (h.lim _) (h.le.mono fun _ h => h _) (h.le.mono fun _ h => h _)
        ?_ (hP.proper e he).2.1.le
      filter_upwards [hmono] with i hi
      exact (hi (hS _ (fst_mem he)) (hS _ (snd_mem he)) (hP.proper e he).2.1).le
  have hcost : Tendsto (fun i => ∑ e ∈ P, OracleCount.AlmostSure.binCost f n w
      (ratShift a b i e.1, ratShift a b i e.2)) atTop (𝓝 (winCost f n w P)) :=
    tendsto_finsetSum _ fun e he => by
      refine binCost_tendsto hf hn w (h.lim _) (h.lim _) (h.le.mono fun _ h => h _)
        (h.le.mono fun _ h => h _) ?_ (hP.proper e he).2.1
      filter_upwards [hmono] with i hi
      exact (hi (hS _ (fst_mem he)) (hS _ (snd_mem he)) (hP.proper e he).2.1).le
  obtain ⟨i, h1, h2, h3⟩ := (hmono.and (hc.and (hcost.eventually_lt_const hy))).exists
  have hinj : InjOn (fun e : ℝ × ℝ => (ratShift a b i e.1, ratShift a b i e.2)) P :=
    move_inj (h1.mono fun x hx => hS x hx)
  refine ⟨_, move_ratBins a b i P, ?_, ?_, ?_⟩
  · have h4 := hP.move hab.le h1 (by simp [S]) (by simp [S]) hS
    rwa [h.left, h.right] at h4
  · rw [sizes, move, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun e he => by rw [h2 e he]
  · rw [winCost, move, Finset.sum_image hinj]; exact h3

theorem mem_parts_rat (hf : Continuous f) (hn : 0 < n) (hab : a < b) :
    c ∈ parts f n a b w ↔ ∀ q : ℚ,
      (∃ P ∈ ratBins a b, PartOn a b P ∧ winCost f n w P < q) →
        ∃ P ∈ ratBins a b, PartOn a b P ∧ sizes w P = c ∧ winCost f n w P < q := by
  constructor
  · rintro hm q ⟨Q, -, hQ, hq⟩
    obtain ⟨P, hP, rfl⟩ := hm ((q - winCost f n w Q)/2) (by linarith)
    exact exists_rat hf hn hab hP.part (by linarith [hP.best Q hQ])
  · intro h ε hε
    let S : Set ℝ := winCost f n w '' {P | PartOn a b P}
    have hbd : BddBelow S := ⟨0, by
      rintro _ ⟨P, hP, rfl⟩
      exact Finset.sum_nonneg fun e he => binCost_nonneg f n w (hP.proper e he).2.1.le⟩
    have hne : S.Nonempty := ⟨_, _, PartOn.single hab, rfl⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right (sInf S) hε)
    obtain ⟨_, ⟨Q, hQ, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hne h1
    obtain ⟨Q', h4, h5, -, h6⟩ := exists_rat hf hn hab hQ h3
    obtain ⟨P, -, hP, hc, h7⟩ := h q ⟨Q', h4, h5, h6⟩
    exact ⟨P, ⟨hP, fun R hR => by linarith [csInf_le hbd ⟨R, hR, rfl⟩]⟩, hc⟩

theorem sizes_measurable (hP : PartOn a b P) (c : Multiset ℕ) :
    MeasurableSet[countField (Ico a b)] {w | sizes w P = c} := by
  let _ : MeasurableSpace Batch := countField (Ico a b)
  let _ : MeasurableSpace (Multiset ℕ) := ⊤
  have : DiscreteMeasurableSpace (Multiset ℕ) := ⟨fun _ => trivial⟩
  have : MeasurableAdd₂ (Multiset ℕ) := ⟨.of_discrete⟩
  have h : Measurable fun w => sizes w P := Finset.measurable_sum _ fun e he =>
    (Measurable.of_discrete (f := one)).comp (cnt_region (hP.proper e he).1 (hP.proper e he).2.2)
  exact h (measurableSet_singleton c)

/-- "`c` are the contents of a best partition" is an event of the data in `[a,b)`. -/
theorem parts_measurable (hf : Continuous f) (hn : 0 < n) (hab : a < b) (c : Multiset ℕ) :
    MeasurableSet[countField (Ico a b)] {w | c ∈ parts f n a b w} := by
  let _ : MeasurableSpace Batch := countField (Ico a b)
  have hc := ratBins_countable a b
  have h : {w | c ∈ parts f n a b w} = ⋂ q : ℚ,
      (⋃ P ∈ ratBins a b, {w | PartOn a b P ∧ winCost f n w P < q})ᶜ ∪
        ⋃ P ∈ ratBins a b, {w | PartOn a b P ∧ sizes w P = c ∧ winCost f n w P < q} := by
    ext w
    simp only [mem_ofPred_eq, mem_parts_rat hf hn hab, mem_iInter, mem_union, mem_compl_iff,
      mem_iUnion, exists_prop, imp_iff_not_or]
  rw [h]
  refine .iInter fun q => (MeasurableSet.biUnion hc fun P _ => ?_).compl.union
    (.biUnion hc fun P _ => ?_)
  · by_cases hP : PartOn a b P
    · simpa only [hP, true_and] using measurableSet_lt (winCost_measurable hP) measurable_const
    · simp [hP]
  · by_cases hP : PartOn a b P
    · simp only [hP, true_and]
      exact (sizes_measurable hP c).inter (measurableSet_lt (winCost_measurable hP) measurable_const)
    · simp [hP]

theorem sizes_card (w : Batch) (P : Bins) :
    (sizes w P).card = (OracleCount.AlmostSure.occ w P).card := by
  classical
  rw [sizes, Multiset.card_sum, OracleCount.AlmostSure.occ, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [one]; split_ifs <;> simp

/-! ## Lists -/

/-- The contents of a list with left counts. -/
theorem sizes_binsOf (X : Fin n → ℝ) : ∀ t : List Knot, Steps t → (∀ z ∈ t, z.2 = below X z.1) →
    sizes (draw n X) (binsOf t) = (contents t : Multiset ℕ)
  | [], _, _ => by simp [binsOf, sizes, contents]
  | [p], _, _ => by simp [binsOf, sizes, contents]
  | p :: q :: s, h, hc => by
    have h1 := List.isChain_cons_cons.1 h
    have ih := sizes_binsOf X (q :: s) h1.2 fun z hz => hc z (List.mem_cons_of_mem _ hz)
    have hn : (p.1, q.1) ∉ binsOf (q :: s) := fun hm => by
      obtain ⟨⟨z, hz, e⟩, -⟩ := mem_binsOf hm
      have h2 := (Rest.steps_iff.1 h1.2)
      have : q.1 ≤ z.1 := by
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [le_rfl, ((List.pairwise_cons.1 h2).1 z hz).1.le]
      simp only at e; linarith [h1.1.1]
    have h3 := Rigid.markCnt_draw X (fun _ => false) h1.1.1
    have h4 : cnt (draw n X) p.1 q.1 = q.2 - p.2 := by
      have e1 := hc p (by simp)
      have e2 := hc q (by simp)
      simp only [markNum, markCnt, markSet_false, Bool.false_eq_true, ite_false] at h3
      rw [← e1, ← e2] at h3
      change OracleCount.countIn (Ico p.1 q.1) (draw n X) = _
      omega
    rw [binsOf, sizes, Finset.sum_union (Finset.disjoint_singleton_left.2 hn), Finset.sum_singleton,
      ← sizes, ih, contents, h4, one]
    by_cases h5 : p.2 < q.2
    · rw [ite_eq_left h5, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right h5, ite_eq_right (by omega), zero_add]

/-- The cost of a list with left counts. -/
theorem list_cost (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x)
    (h0 : t.head? = some (a, below X a)) (h1 : Steps t) (h2 : t.getLast? = some (b, below X b))
    (h3 : ∀ z ∈ t, z.1 ∈ Icc a b ∧ z.2 = below X z.1) :
    PartOn a b (binsOf t) ∧
      winCost F n (draw n X) (binsOf t) = n * (loss f n t + ∫ x in a..b, F x ^ 2) := by
  obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.1 h0
  have h5 := (cost_binsOf (X := X) (σ := fun _ => false) hF _ _ h1 h2 fun z hz => by
    simp [markNum, (h3 z hz).2]).1
  rw [markCost_false, ← loss_eqOn h h1 fun z hz => (h3 z hz).1] at h5
  exact ⟨(partOn_binsOf _ _ h1 h2).2, h5⟩

/-- A partition of `[a,b)` is a list with left counts. -/
theorem list_of_part (hab : a < b) (hP : PartOn a b P) (hI : Icc a b ⊆ D) :
    ∃ t, IsSeg (knots D X) (a, below X a) (b, below X b) t ∧
      (∀ z ∈ t, z.1 ∈ Icc a b ∧ z.2 = below X z.1) ∧ binsOf t = P := by
  obtain ⟨t, t1, t2, t3, rfl⟩ := exists_knots X b _ a P le_rfl hab.le hP
  have t4 : ∀ z ∈ (a, below X a) :: t, z.2 = below X z.1 := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    exacts [rfl, t3 z hz]
  have t5 : IsSeg (knots univ X) (a, below X a) (b, below X b) ((a, below X a) :: t) :=
    ⟨t1, rfl, t2, fun z hz => ⟨mem_univ _, (t4 z hz).ge, (t4 z hz) ▸ FreeCuts.below_le_upto X _⟩⟩
  have t6 := Rest.seg_places t5
  exact ⟨_, ⟨t1, rfl, t2, fun z hz => ⟨hI (t6 z hz), (t5.mem z hz).2⟩⟩,
    fun z hz => ⟨t6 z hz, t4 z hz⟩, rfl⟩

theorem upto_of_ne (h : ∀ i, X i ≠ a) : upto X a = below X a := by
  unfold below upto
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h1 => lt_of_le_of_ne h1 (h i), le_of_lt⟩

/-- A list is a limit of lists with left counts, with the same ends and the same contents. -/
theorem left_approx (hf : Density f) (hX : Function.Injective X)
    (ha : ∀ i, X i ≠ a) (hb : ∀ i, X i ≠ b) (hI : Icc a b ⊆ D)
    (ht : IsSeg (knots D X) (a, below X a) (b, below X b) t) (hε : 0 < ε) :
    ∃ s, IsSeg (knots D X) (a, below X a) (b, below X b) s ∧
      (∀ z ∈ s, z.1 ∈ Icc a b ∧ z.2 = below X z.1) ∧ contents s = contents t ∧
      loss f n s < loss f n t + ε := by
  classical
  have key (z : Knot) : ∃ τ : ℕ → ℝ, z ∈ t → Tendsto τ atTop (𝓝 z.1) ∧
      ∀ k, τ k ∈ Icc a b ∧ below X (τ k) = z.2 ∧ (z.1 = a → τ k = a) ∧ (z.1 = b → τ k = b) := by
    by_cases hz : z ∈ t
    swap; · exact ⟨fun _ => 0, fun h => absurd h hz⟩
    have h1 := Rest.seg_places ht z hz
    have h2 : below X z.1 ≤ z.2 ∧ z.2 ≤ FreeCuts.upto X z.1 := (ht.mem z hz).2
    by_cases h3 : z.1 = a ∨ z.1 = b
    · have h4 : FreeCuts.upto X z.1 = below X z.1 := by
        rcases h3 with e | e <;> rw [e]
        exacts [upto_of_ne ha, upto_of_ne hb]
      have h5 : below X z.1 = z.2 := by omega
      exact ⟨fun _ => z.1, fun _ => ⟨tendsto_const_nhds, fun _ => ⟨h1, h5, id, id⟩⟩⟩
    · push Not at h3
      obtain ⟨τ, h4, h5⟩ := exists_left hX ha hb h1 h2
      exact ⟨τ, fun _ => ⟨h4, fun k => ⟨(h5 k).2.1, (h5 k).2.2, fun e => absurd e h3.1,
        fun e => absurd e h3.2⟩⟩⟩
  choose τ hτ using key
  have hlim : ∀ z ∈ t, Tendsto (fun k => τ z k) atTop (𝓝 z.1) := fun z hz => (hτ z hz).1
  obtain ⟨k, h2, h3⟩ := ((steps_replace (τ := fun k z => τ z k) t ht.chain hlim).and
    ((loss_replace (n := n) hf.integrable (τ := fun k z => τ z k) t ht.chain
      hlim).eventually_lt_const (show loss f n t < loss f n t + ε by linarith))).exists
  have m1 := List.mem_of_head? ht.first
  have m2 := List.mem_of_getLast? ht.last
  have f3 : ∀ z ∈ replace (fun z => τ z k) t, z.1 ∈ Icc a b ∧ z.2 = below X z.1 := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact ⟨((hτ y hy).2 k).1, ((hτ y hy).2 k).2.1.symm⟩
  refine ⟨replace (fun z => τ z k) t, ⟨h2, ?_, ?_, fun z hz => ⟨hI (f3 z hz).1,
    (f3 z hz).2.ge, (f3 z hz).2 ▸ FreeCuts.below_le_upto X _⟩⟩, f3, contents_congr ?_, h3⟩
  · simp [replace, ht.first, ((hτ _ m1).2 k).2.2.1 rfl]
  · simp [replace, ht.last, ((hτ _ m2).2 k).2.2.2 rfl]
  · simp [replace, Function.comp_def]

/-- **The contents of a best part.** -/
theorem parts_of_best (hf : Density f) (hn : 0 < n) (hX : Function.Injective X)
    (ha : ∀ i, X i ≠ a) (hb : ∀ i, X i ≠ b) (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x)
    (hab : a < b) (hI : Icc a b ⊆ D)
    (ht : Rigid.IsBest f n (knots D X) (a, below X a) (b, below X b) t) :
    (contents t : Multiset ℕ) ∈ parts F n a b (draw n X) := by
  intro ε hε
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨s, h1, h2, h3, h4⟩ := left_approx hf hX ha hb hI ht.1 (show 0 < ε / n by positivity)
  obtain ⟨c1, c2⟩ := list_cost hF h h1.first h1.chain h1.last h2
  refine ⟨_, ⟨c1, fun Q hQ => ?_⟩, by rw [sizes_binsOf X s h1.chain fun z hz => (h2 z hz).2, h3]⟩
  obtain ⟨r, r1, r2, rfl⟩ := list_of_part (X := X) hab hQ hI
  rw [c2, (list_cost hF h r1.first r1.chain r1.last r2).2]
  have h5 := ht.2 r r1
  have h6 : (n : ℝ) * (ε / n) = ε := by field_simp
  nlinarith

end TameBins.Sure

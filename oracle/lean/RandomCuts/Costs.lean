import RandomCuts.Main

/-! # Greedy splitting with random candidates for any cost of a bin

K a c is the cost of the bin (a,c). The model has the cost of a Brownian path, a sample has the loss
of the histogram on the bin. This file has what both share: scaling, continuity in the costs, and the
small gain that is left after many rounds. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts

variable {M : ℕ} {K K' B N : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {a c r x y : ℝ}

/-- Candidate i lowers the cost and no other candidate lowers it more. -/
def BestCut (K : ℝ → ℝ → ℝ) (a c : ℝ) (U : Fin M → ℝ) (i : Fin M) : Prop :=
  K a (place a c (U i)) + K (place a c (U i)) c < K a c ∧
    ∀ j, K a (place a c (U i)) + K (place a c (U i)) c ≤ K a (place a c (U j)) + K (place a c (U j)) c

/-- The total cost of the bins after d rounds of greedy splitting of (a,c). The tree V holds the M
candidate fractions of every node. A bin is cut at a best candidate, and a bin that no candidate
improves is kept. -/
def grow (K : ℝ → ℝ → ℝ) : ℕ → Tree (Fin M → ℝ) → ℝ → ℝ → ℝ
  | 0, _, a, c => K a c
  | d+1, V, a, c => atBest (BestCut K a c (V []))
      (fun i => grow K d (below false V) a (place a c (V [] i)) +
        grow K d (below true V) (place a c (V [] i)) c) (K a c)

/-- The cost at the end. It falls with the number of rounds, so for costs ≥ 0 this is the limit
(`lastCost_tendsto`). -/
def lastCost (K : ℝ → ℝ → ℝ) (V : Tree (Fin M → ℝ)) (a c : ℝ) : ℝ := ⨅ d, grow K d V a c

theorem grow_model (w : ℝ → ℝ) (d : ℕ) : ∀ (V : Tree (Fin M → ℝ)) a c,
    grow (cost w) d V a c = greedy w d V a c := by
  induction d with
  | zero => exact fun _ _ _ => rfl
  | succ d ih =>
    intro V a c
    rw [grow, greedy]
    simp only [ih]
    rfl

theorem lastCost_model (w : ℝ → ℝ) (V : Tree (Fin M → ℝ)) : lastCost (cost w) V a c = final w V a c :=
  iInf_congr fun d => grow_model w d V a c

theorem grow_succ (d : ℕ) : ∀ (V : Tree (Fin M → ℝ)) a c, grow K (d+1) V a c ≤ grow K d V a c := by
  induction d with
  | zero =>
    intro V a c
    rcases atBest_cases (BestCut K a c (V [])) with ⟨i, hi, h⟩ | ⟨_, h⟩
    · exact (h _ _).trans_le hi.1.le
    · exact (h _ _).le
  | succ d ih =>
    intro V a c
    rw [grow, grow]
    rcases atBest_cases (BestCut K a c (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩
    · rw [h, h]; exact add_le_add (ih _ _ _) (ih _ _ _)
    · rw [h, h]

theorem grow_anti (K : ℝ → ℝ → ℝ) (V : Tree (Fin M → ℝ)) (a c : ℝ) : Antitone fun d => grow K d V a c :=
  antitone_nat_of_succ_le fun d => grow_succ d V a c

theorem inner_mem (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    a < place a c p ∧ place a c p < c ∧ 0 ≤ place a c p ∧ place a c p ≤ 1 := by
  have := place_mem hac hp
  exact ⟨this.1, this.2, ha.trans this.1.le, this.2.le.trans hc⟩

theorem grow_nonneg (h0 : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → 0 ≤ K s t) (d : ℕ) :
    ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → 0 ≤ a → a < c → c ≤ 1 → 0 ≤ grow K d V a c := by
  induction d with
  | zero => intro V a c _ ha h hc; exact h0 a c ha h hc
  | succ d ih =>
    intro V a c hV ha h hc
    rw [grow]
    rcases atBest_cases (BestCut K a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> rw [e]
    · obtain ⟨h1, h2, h3, h4⟩ := inner_mem ha h hc (hV [] i)
      exact add_nonneg (ih (hV.below _) ha h1 h4) (ih (hV.below _) h3 h2 hc)
    · exact h0 a c ha h hc

/-- Two costs that agree up to a factor and a change of the unit of length. -/
theorem grow_map {l w : ℝ} (hr : 0 < r) (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V →
    0 ≤ a → a < c → c ≤ 1 → (∀ s t, 0 ≤ s → s < t → t ≤ 1 → K' s t = r * K (l+w*s) (l+w*t)) →
    grow K' d V a c = r * grow K d V (l+w*a) (l+w*c) := by
  have pl (a c p) : place (l+w*a) (l+w*c) p = l+w*place a c p := by unfold place; ring
  induction d with
  | zero => intro V a c _ ha h hc hK; exact hK a c ha h hc
  | succ d ih =>
    intro V a c hV ha h hc hK
    have e (i) : K' a (place a c (V [] i)) + K' (place a c (V [] i)) c =
        r * (K (l+w*a) (place (l+w*a) (l+w*c) (V [] i)) + K (place (l+w*a) (l+w*c) (V [] i)) (l+w*c)) := by
      obtain ⟨h1, h2, h3, h4⟩ := inner_mem ha h hc (hV [] i)
      rw [pl, hK _ _ ha h1 h4, hK _ _ h3 h2 hc, mul_add]
    have hB : BestCut K' a c (V []) = BestCut K (l+w*a) (l+w*c) (V []) := by
      funext i
      simp only [BestCut, e, hK a c ha h hc, mul_lt_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr]
    rw [grow, grow, hB, hK a c ha h hc]
    rcases atBest_cases (BestCut K (l+w*a) (l+w*c) (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> rw [e, e]
    obtain ⟨h1, h2, h3, h4⟩ := inner_mem ha h hc (hV [] i)
    rw [pl, ih (hV.below _) ha h1 h4 hK, ih (hV.below _) h3 h2 hc hK, mul_add]

theorem lastCost_map {l w : ℝ} (hr : 0 < r) {V : Tree (Fin M → ℝ)} (hV : Inside V)
    (hK : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → K' s t = r * K (l+w*s) (l+w*t)) :
    lastCost K' V 0 1 = r * lastCost K V l (l+w) := by
  unfold lastCost
  rw [Real.mul_iInf_of_nonneg hr.le]
  refine iInf_congr fun d => ?_
  rw [grow_map hr d hV le_rfl one_pos le_rfl hK, mul_zero, add_zero, mul_one]

theorem lastCost_congr {V : Tree (Fin M → ℝ)} (hV : Inside V)
    (hK : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → K' s t = K s t) : lastCost K' V 0 1 = lastCost K V 0 1 := by
  have := lastCost_map (K := K) (K' := K') (l := 0) (w := 1) one_pos hV (by simpa using hK)
  simpa using this

/-! ### Costs with two parts -/

/-- K is bias plus noise. Merging bins never raises the noise, and the bias of a bin is at most its
squared length times the growth of q. -/
structure Parts (K B N : ℝ → ℝ → ℝ) (q : ℝ → ℝ) : Prop where
  eq : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → K s t = B s t + N s t
  bias0 : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → 0 ≤ B s t
  bias : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → B s t ≤ (t-s)^2 * (q t - q s)
  noise0 : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → 0 ≤ N s t
  noise : ∀ s u t, 0 ≤ s → s < u → u < t → t ≤ 1 → N s t ≤ N s u + N u t

variable {V : Tree (Fin M → ℝ)}

theorem Parts.nonneg (h : Parts K B N q) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : 0 ≤ K s t := by
  rw [h.eq s t hs hst ht]; exact add_nonneg (h.bias0 s t hs hst ht) (h.noise0 s t hs hst ht)

theorem Parts.noise_le (h : Parts K B N q) (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → 0 ≤ a →
    a < c → c ≤ 1 → N a c ≤ grow K d V a c := by
  have one {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) : N a c ≤ K a c := by
    rw [h.eq a c ha hac hc]; exact le_add_of_nonneg_left (h.bias0 a c ha hac hc)
  induction d with
  | zero => intro V a c _ ha hac hc; exact one ha hac hc
  | succ d ih =>
    intro V a c hV ha hac hc
    rw [grow]
    rcases atBest_cases (BestCut K a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> rw [e]
    · obtain ⟨h1, h2, h3, h4⟩ := inner_mem ha hac hc (hV [] i)
      exact (h.noise _ _ _ ha h1 h2 hc).trans
        (add_le_add (ih (hV.below _) ha h1 h4) (ih (hV.below _) h3 h2 hc))
    · exact one ha hac hc

/-- A bound for the longest bin after d rounds, for a start of length one: every candidate counts. -/
def longest : ℕ → Tree (Fin M → ℝ) → ℝ
  | 0, _ => 1
  | d+1, V => ⨆ i, max (V [] i * longest d (below false V)) ((1 - V [] i) * longest d (below true V))

theorem longest_nonneg (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)}, Inside V → 0 ≤ longest d V := by
  induction d with
  | zero => intro V _; exact zero_le_one
  | succ d ih =>
    intro V hV
    exact Real.iSup_nonneg fun i => le_max_of_le_left (mul_nonneg (hV [] i).1.le (ih (hV.below _)))

theorem longest_ge (d : ℕ) (V : Tree (Fin M → ℝ)) (i : Fin M) :
    V [] i * longest d (below false V) ≤ longest (d+1) V ∧
      (1 - V [] i) * longest d (below true V) ≤ longest (d+1) V := by
  have h := le_ciSup (f := fun i => max (V [] i * longest d (below false V))
    ((1 - V [] i) * longest d (below true V))) (Set.finite_range _).bddAbove i
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- After d rounds little is left to gain. -/
theorem Parts.gain_left (h : Parts K B N q) (d e : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → 0 ≤ a →
    a < c → c ≤ 1 → grow K d V a c ≤ grow K (d+e) V a c + ((c-a) * longest d V)^2 * (q c - q a) := by
  have hq {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : 0 ≤ q t - q s := by
    have := (h.bias0 s t hs hst ht).trans (h.bias s t hs hst ht)
    exact nonneg_of_mul_nonneg_right this (pow_pos (sub_pos.mpr hst) 2)
  induction d with
  | zero =>
    intro V a c hV ha hac hc
    rw [zero_add, grow, longest, mul_one, h.eq a c ha hac hc]
    linarith [h.noise_le e hV ha hac hc, h.bias a c ha hac hc]
  | succ d ih =>
    intro V a c hV ha hac hc
    have h0 := longest_nonneg (d+1) hV
    rw [show d+1+e = (d+e)+1 by ring, grow, grow]
    rcases atBest_cases (BestCut K a c (V [])) with ⟨i, _, g⟩ | ⟨_, g⟩ <;> rw [g, g]
    · obtain ⟨h1, h2, h3, h4⟩ := inner_mem ha hac hc (hV [] i)
      have k1 := ih (hV.below false) ha h1 h4
      have k2 := ih (hV.below true) h3 h2 hc
      obtain ⟨m1, m2⟩ := longest_ge d V i
      have w := sub_pos.mpr hac
      have e1 : (place a c (V [] i) - a) * longest d (below false V) ≤ (c-a) * longest (d+1) V := by
        have : place a c (V [] i) - a = (c-a) * V [] i := by unfold place; ring
        rw [this, mul_assoc]; exact mul_le_mul_of_nonneg_left m1 w.le
      have e2 : (c - place a c (V [] i)) * longest d (below true V) ≤ (c-a) * longest (d+1) V := by
        have : c - place a c (V [] i) = (c-a) * (1 - V [] i) := by unfold place; ring
        rw [this, mul_assoc]; exact mul_le_mul_of_nonneg_left m2 w.le
      have f1 := pow_le_pow_left₀ (mul_nonneg (sub_pos.mpr h1).le (longest_nonneg d (hV.below false))) e1 2
      have f2 := pow_le_pow_left₀ (mul_nonneg (sub_pos.mpr h2).le (longest_nonneg d (hV.below true))) e2 2
      have g1 := mul_le_mul_of_nonneg_right f1 (hq ha h1 h4)
      have g2 := mul_le_mul_of_nonneg_right f2 (hq h3 h2 hc)
      linarith
    · exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hq ha hac hc))

theorem lastCost_tendsto (h0 : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → 0 ≤ K s t) (hV : Inside V) (ha : 0 ≤ a)
    (hac : a < c) (hc : c ≤ 1) : Tendsto (fun d => grow K d V a c) atTop (𝓝 (lastCost K V a c)) :=
  tendsto_atTop_ciInf (grow_anti K V a c) ⟨0, by rintro _ ⟨d, rfl⟩; exact grow_nonneg h0 d hV ha hac hc⟩

theorem lastCost_mem (h0 : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → 0 ≤ K s t) (hV : Inside V) (ha : 0 ≤ a)
    (hac : a < c) (hc : c ≤ 1) (d : ℕ) : 0 ≤ lastCost K V a c ∧ lastCost K V a c ≤ grow K d V a c :=
  ⟨Real.iInf_nonneg fun d => grow_nonneg h0 d hV ha hac hc,
    ciInf_le (f := fun d => grow K d V a c) ⟨0, by rintro _ ⟨d, rfl⟩; exact grow_nonneg h0 d hV ha hac hc⟩ d⟩

theorem Parts.grow_near (h : Parts K B N q) (hV : Inside V) (d : ℕ) :
    grow K d V 0 1 ≤ lastCost K V 0 1 + longest d V^2 * (q 1 - q 0) := by
  have h1 := (lastCost_tendsto h.nonneg hV le_rfl one_pos le_rfl).comp (tendsto_add_atTop_nat d)
  refine ge_of_tendsto (h1.add_const _) (Eventually.of_forall fun e => ?_)
  have := h.gain_left d e hV le_rfl one_pos le_rfl
  rw [Function.comp_apply, add_comm e d]
  simpa using this

/-! ### Continuity in the costs -/

/-- No ties: at every node that candidates can reach within d rounds, the costs after the M cuts and
the cost without a cut are different numbers. -/
def NoTie (K : ℝ → ℝ → ℝ) : ℕ → Tree (Fin M → ℝ) → ℝ → ℝ → Prop
  | 0, _, _, _ => True
  | d+1, V, a, c =>
    (∀ i, K a (place a c (V [] i)) + K (place a c (V [] i)) c ≠ K a c) ∧
    (∀ i j, i ≠ j → K a (place a c (V [] i)) + K (place a c (V [] i)) c ≠
      K a (place a c (V [] j)) + K (place a c (V [] j)) c) ∧
    ∀ i, NoTie K d (below false V) a (place a c (V [] i)) ∧ NoTie K d (below true V) (place a c (V [] i)) c

theorem grow_continuous {ι : Type*} {F : Filter ι} {k : ι → ℝ → ℝ → ℝ}
    (hk : ∀ s t, Tendsto (fun x => k x s t) F (𝓝 (K s t))) (d : ℕ) :
    ∀ {V : Tree (Fin M → ℝ)} {a c}, NoTie K d V a c → Tendsto (fun x => grow (k x) d V a c) F (𝓝 (grow K d V a c)) := by
  induction d with
  | zero => intro V a c _; exact hk a c
  | succ d ih =>
    intro V a c ⟨h1, h2, h3⟩
    have ha (i) := (hk a (place a c (V [] i))).add (hk (place a c (V [] i)) c)
    have e : ∀ᶠ x in F, BestCut (k x) a c (V []) = BestCut K a c (V []) := by
      have e1 : ∀ᶠ x in F, ∀ i, (k x a (place a c (V [] i)) + k x (place a c (V [] i)) c < k x a c ↔
          K a (place a c (V [] i)) + K (place a c (V [] i)) c < K a c) := by
        rw [eventually_all]
        intro i
        rcases lt_or_gt_of_ne (h1 i) with h | h
        · filter_upwards [(ha i).eventually_lt (hk a c) h] with x hx using iff_of_true hx h
        · filter_upwards [(hk a c).eventually_lt (ha i) h] with x hx using iff_of_false hx.not_gt h.not_gt
      have e2 : ∀ᶠ x in F, ∀ i j, (k x a (place a c (V [] i)) + k x (place a c (V [] i)) c ≤
          k x a (place a c (V [] j)) + k x (place a c (V [] j)) c ↔
          K a (place a c (V [] i)) + K (place a c (V [] i)) c ≤
          K a (place a c (V [] j)) + K (place a c (V [] j)) c) := by
        rw [eventually_all]; intro i
        rw [eventually_all]; intro j
        rcases eq_or_ne i j with rfl | hij
        · simp
        rcases lt_or_gt_of_ne (h2 i j hij) with h | h
        · filter_upwards [(ha i).eventually_lt (ha j) h] with x hx using iff_of_true hx.le h.le
        · filter_upwards [(ha j).eventually_lt (ha i) h] with x hx using iff_of_false hx.not_ge h.not_ge
      filter_upwards [e1, e2] with x g1 g2
      funext i
      simp only [BestCut, g1, g2]
    simp only [grow]
    rcases atBest_cases (BestCut K a c (V [])) with ⟨i, _, g⟩ | ⟨_, g⟩ <;> rw [g]
    · refine ((ih (h3 i).1).add (ih (h3 i).2)).congr' ?_
      filter_upwards [e] with x hx
      rw [hx, g]
    · refine (hk a c).congr' ?_
      filter_upwards [e] with x hx
      rw [hx, g]

end OracleCount.RandomCuts

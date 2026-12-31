import RandomCuts.Share
import RandomCuts.Haar

/-! # A tree that is grown from the data, with the best pruning

The data are the path S(x) = x²/2 + W(x). Every bin gets M fresh uniform candidates and is cut at the
one with the largest gain in the data, without end. A pruning keeps the first cuts of this tree. The
best pruning has the least true cost, squared bias plus noise. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
open AlmostSure BrownianC
variable {M : ℕ} {w w' : ℝ → ℝ} {a c u x k l : ℝ}

/-- The data: a line of slope one, integrated, plus the noise. -/
def seen (w : ℝ → ℝ) (x : ℝ) : ℝ := x^2/2 + w x

/-- The gain in the data of a cut of (a,c) at u: the fall of the empirical squared error. -/
def gainOf (w : ℝ → ℝ) (a c u : ℝ) : ℝ := bump (seen w) a c u

/-- Candidate i has the largest gain in the data. -/
def Top (w : ℝ → ℝ) (a c : ℝ) (U : Fin M → ℝ) (i : Fin M) : Prop :=
  ∀ j, gainOf w a c (place a c (U j)) ≤ gainOf w a c (place a c (U i))

/-- The least true cost of a pruning that keeps at most d levels of cuts below (a,c). -/
def prune (w : ℝ → ℝ) : ℕ → Tree (Fin M → ℝ) → ℝ → ℝ → ℝ
  | 0, _, a, c => cost w a c
  | d+1, V, a, c => min (cost w a c) (atBest (Top w a c (V []))
      (fun i => prune w d (below false V) a (place a c (V [] i)) +
        prune w d (below true V) (place a c (V [] i)) c) (cost w a c))

/-- The least true cost over all prunings of the grown tree. -/
def pruned (w : ℝ → ℝ) (V : Tree (Fin M → ℝ)) (a c : ℝ) : ℝ := ⨅ d, prune w d V a c

/-- The mean cost on [0,l] of the best pruning of the tree grown with M candidates. -/
def pruneCost (M : ℕ) (l : ℝ) : ℝ := ∫ p : Path × Tree (Fin M → ℝ), pruned p.1 p.2 0 l ∂wiener.prod (cutLaw M)

/-! ### First properties -/

theorem prune_succ (d : ℕ) : ∀ (V : Tree (Fin M → ℝ)) a c, prune w (d+1) V a c ≤ prune w d V a c := by
  induction d with
  | zero => intro V a c; exact min_le_left _ _
  | succ d ih =>
    intro V a c
    rw [prune, prune]
    refine min_le_min le_rfl ?_
    rcases atBest_cases (Top w a c (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩ <;> rw [h, h]
    exact add_le_add (ih _ _ _) (ih _ _ _)

theorem prune_nonneg (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → a < c → 0 ≤ prune w d V a c := by
  induction d with
  | zero => intro V a c _ h; exact cost_nonneg h.le
  | succ d ih =>
    intro V a c hV h
    rw [prune]
    refine le_min (cost_nonneg h.le) ?_
    rcases atBest_cases (Top w a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> rw [e]
    · have := place_mem h (hV [] i)
      exact add_nonneg (ih (hV.below _) this.1) (ih (hV.below _) this.2)
    · exact cost_nonneg h.le

theorem prune_bdd {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) : BddBelow (range fun d => prune w d V a c) :=
  ⟨0, by rintro _ ⟨d, rfl⟩; exact prune_nonneg d hV h⟩

theorem pruned_tendsto {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) :
    Tendsto (fun d => prune w d V a c) atTop (𝓝 (pruned w V a c)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun d => prune_succ d V a c) (prune_bdd hV h)

theorem pruned_nonneg {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) : 0 ≤ pruned w V a c :=
  Real.iInf_nonneg fun d => prune_nonneg d hV h

theorem pruned_le {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) : pruned w V a c ≤ cost w a c :=
  ciInf_le (prune_bdd hV h) 0

/-- The first cut. -/
theorem pruned_step {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) :
    pruned w V a c = min (cost w a c) (atBest (Top w a c (V [])) (fun i =>
      pruned w (below false V) a (place a c (V [] i)) + pruned w (below true V) (place a c (V [] i)) c) (cost w a c)) := by
  refine tendsto_nhds_unique ((pruned_tendsto hV h).comp (tendsto_add_atTop_nat 1)) ?_
  change Tendsto (fun d => prune w (d+1) V a c) _ _
  simp only [prune]
  refine tendsto_const_nhds.min ?_
  rcases atBest_cases (Top w a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> simp only [e]
  · have hp := place_mem h (hV [] i)
    exact (pruned_tendsto (hV.below _) hp.1).add (pruned_tendsto (hV.below _) hp.2)
  · exact tendsto_const_nhds

/-- There is a candidate with the largest gain. -/
theorem exists_top (hM : 0 < M) (w : ℝ → ℝ) (a c : ℝ) (U : Fin M → ℝ) : ∃ i, Top w a c U i := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact Finite.exists_max fun i => gainOf w a c (place a c (U i))

/-- A pruning gives a partition. -/
theorem prune_part (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → a < c →
    ∃ B : Bins, PartOn a c B ∧ prune w d V a c = ∑ e ∈ B, pinCost w e := by
  have one {a c : ℝ} (h : a < c) : ∃ B : Bins, PartOn a c B ∧ cost w a c = ∑ e ∈ B, pinCost w e :=
    ⟨{(a,c)}, PartOn.single h, by simp [pinCost, cost]⟩
  induction d with
  | zero => exact fun _ h => one h
  | succ d ih =>
    intro V a c hV h
    rw [prune]
    rcases min_choice (cost w a c) (atBest (Top w a c (V [])) (fun i =>
      prune w d (below false V) a (place a c (V [] i)) + prune w d (below true V) (place a c (V [] i)) c)
        (cost w a c)) with e' | e' <;> rw [e']
    · exact one h
    rcases atBest_cases (Top w a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> rw [e]
    · have hp := place_mem h (hV [] i)
      obtain ⟨P, hP, eP⟩ := ih (hV.below false) hp.1
      obtain ⟨Q, hQ, eQ⟩ := ih (hV.below true) hp.2
      exact ⟨P ∪ Q, hP.union hQ hp.1.le hp.2.le, by rw [eP, eQ, Finset.sum_union (hP.disjoint hQ)]⟩
    · exact one h

theorem opt_le_pruned {V : Tree (Fin M → ℝ)} (hV : Inside V) (hl : 0 < l) : pinOpt l w ≤ pruned w V 0 l :=
  le_ciInf fun d => by
    obtain ⟨B, hB, e⟩ := prune_part (w := w) d hV hl
    rw [e]; exact pinOpt_le w hB

/-! ### Moving the interval -/

/-- A line does not change the noise of a cut. -/
theorem bump_line (h : ℝ → ℝ) (α β : ℝ) (h1 : a < u) (h2 : u < c) :
    bump (fun t => h t + (α + β*t)) a c u = bump h a c u := by
  have p1 := (sub_pos.mpr h1).ne'
  have p2 := (sub_pos.mpr h2).ne'
  have p3 := (sub_pos.mpr (h1.trans h2)).ne'
  unfold bump
  field_simp
  ring

theorem gain_move (h1 : a < u) (h2 : u < c) (hw : ∀ t ∈ Icc a c, w' t = w (x+t) - k) :
    gainOf w' a c u = gainOf w (x+a) (x+c) (x+u) := by
  have e (t : ℝ) (ht : t ∈ Icc a c) : seen w' t = seen w (x+t) + ((-x^2/2-k) + (-x)*t) := by
    rw [seen, seen, hw t ht]; ring
  have h3 := bump_line (fun t => seen w (x+t)) (-x^2/2-k) (-x) h1 h2
  unfold gainOf
  have e1 : bump (seen w') a c u = bump (fun t => seen w (x+t) + ((-x^2/2-k) + (-x)*t)) a c u := by
    unfold bump
    rw [e a ⟨le_rfl, (h1.trans h2).le⟩, e u ⟨h1.le, h2.le⟩, e c ⟨(h1.trans h2).le, le_rfl⟩]
  rw [e1, h3]
  unfold bump
  simp only [add_sub_add_left_eq_sub]

theorem prune_move (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → a < c →
    (∀ t ∈ Icc a c, w' t = w (x+t) - k) → prune w' d V a c = prune w d V (x+a) (x+c) := by
  have pl (a c p) : place (x+a) (x+c) p = x + place a c p := by unfold place; ring
  have co {a c : ℝ} (h : a < c) (hw : ∀ t ∈ Icc a c, w' t = w (x+t) - k) :
      cost w' a c = cost w (x+a) (x+c) := by
    unfold cost
    rw [hw a ⟨le_rfl, h.le⟩, hw c ⟨h.le, le_rfl⟩, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
  induction d with
  | zero => intro V a c _ h hw; exact co h hw
  | succ d ih =>
    intro V a c hV h hw
    have hB : Top w' a c (V []) = Top w (x+a) (x+c) (V []) := by
      funext i
      have g (i) : gainOf w' a c (place a c (V [] i)) = gainOf w (x+a) (x+c) (place (x+a) (x+c) (V [] i)) := by
        have hp := place_mem h (hV [] i)
        rw [pl]; exact gain_move hp.1 hp.2 hw
      simp only [Top, g]
    rw [prune, prune, hB, co h hw]
    congr 2
    funext i
    have hp := place_mem h (hV [] i)
    rw [pl, ih (hV.below _) hp.1 fun t ht => hw t ⟨ht.1, ht.2.trans hp.2.le⟩,
      ih (hV.below _) hp.2 fun t ht => hw t ⟨hp.1.le.trans ht.1, ht.2⟩]

theorem pruned_move {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c)
    (hw : ∀ t ∈ Icc a c, w' t = w (x+t) - k) : pruned w' V a c = pruned w V (x+a) (x+c) :=
  iInf_congr fun d => prune_move d hV h hw

/-! ### Measurability -/

theorem gain_meas {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Path} {f g h : Ω → ℝ} (hW : Measurable W)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun o => gainOf (W o) (f o) (g o) (h o) := by
  have ev {f : Ω → ℝ} (hf : Measurable f) : Measurable fun o => W o (f o) :=
    BrownianRange.eval_joint.comp (hf.prodMk hW)
  have sv {f : Ω → ℝ} (hf : Measurable f) : Measurable fun o => seen (W o) (f o) :=
    ((hf.pow_const 2).div_const 2).add (ev hf)
  exact ((((sv hh).sub (sv hf)).pow_const 2).div (hh.sub hf)).add
    ((((sv hg).sub (sv hh)).pow_const 2).div (hg.sub hh)) |>.sub ((((sv hg).sub (sv hf)).pow_const 2).div (hg.sub hf))

theorem top_meas {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Path} {U : Ω → Fin M → ℝ} {f g : Ω → ℝ}
    (hW : Measurable W) (hU : Measurable U) (hf : Measurable f) (hg : Measurable g) (i : Fin M) :
    MeasurableSet {o | Top (W o) (f o) (g o) (U o) i} := by
  have hp (i) : Measurable fun o => place (f o) (g o) (U o i) :=
    hf.add ((hg.sub hf).mul ((measurable_pi_apply i).comp hU))
  simp only [Top, ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (gain_meas hW hf hg (hp j)) (gain_meas hW hf hg (hp i))

theorem prune_meas (d : ℕ) {Ω : Type} [MeasurableSpace Ω] : ∀ {W : Ω → Path} {V : Ω → Tree (Fin M → ℝ)}
    {f g : Ω → ℝ}, Measurable W → Measurable V → Measurable f → Measurable g →
    Measurable fun o => prune (W o) d (V o) (f o) (g o) := by
  induction d with
  | zero => intro W V f g hW _ hf hg; exact cost_meas hW hf hg
  | succ d ih =>
    intro W V f g hW hV hf hg
    have hU : Measurable fun o => V o [] := (measurable_pi_apply []).comp hV
    have hp (i) : Measurable fun o => place (f o) (g o) (V o [] i) :=
      hf.add ((hg.sub hf).mul ((measurable_pi_apply i).comp hU))
    exact (cost_meas hW hf hg).min (atBest_meas (top_meas hW hU hf hg)
      (fun i => (ih hW ((below_meas _).comp hV) hf (hp i)).add (ih hW ((below_meas _).comp hV) (hp i) hg))
      (cost_meas hW hf hg))

theorem pruned_meas {Ω : Type} [MeasurableSpace Ω] {W : Ω → Path} {V : Ω → Tree (Fin M → ℝ)}
    {f g : Ω → ℝ} (hW : Measurable W) (hV : Measurable V) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun o => pruned (W o) (V o) (f o) (g o) :=
  Measurable.iInf fun d => prune_meas d hW hV hf hg

/-! ### The gain in the data -/

/-- The gain is the square of the noise less the signal. -/
theorem gain_eq (h1 : a < u) (h2 : u < c) :
    gainOf w a c u = (zed w a c u - √((u-a)*(c-u)*(c-a))/2)^2 := by
  have p1 := sub_pos.mpr h1
  have p2 := sub_pos.mpr h2
  have p3 : 0 < c-a := by linarith
  have hr : 0 < (u-a)*(c-u)*(c-a) := by positivity
  have hs := Real.sq_sqrt hr.le
  have hs0 := (Real.sqrt_pos.mpr hr).ne'
  rw [gainOf, ← zed_sq h1 h2]
  congr 1
  rw [zed, zed, seen, seen, seen]
  generalize √((u-a)*(c-u)*(c-a)) = q at *
  field_simp
  rw [hs]; ring

end OracleCount.RandomCuts

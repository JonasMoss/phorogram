import Greedy.RuleWalk
import GeneralPilot.Spline

/-!
# A measurable choice of the blocks and of the partition

For each number M of blocks there is a pool of greedy cuts. Among all M ≤ n and all histograms on these pools, take one
whose squared distance to the estimate g plus M/n is least, up to 1/n. The choice is measurable
(`exists_choice`).
-/

open MeasureTheory Set GreedyStuck GreedyBlock
noncomputable section
namespace GreedyRule

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The histogram between two points after cutting at the points of the list. -/
def histE (n : ℕ) (a : Pt) : List Pt → Pt → ℝ → ℝ
  | [], r, _ => ((r.2:ℝ) - a.2)/n/(r.1 - a.1)
  | c :: cs, r, x => if x ≤ c.1 then ((c.2:ℝ) - a.2)/n/(c.1 - a.1) else histE n c cs r x

theorem histE_eq {X : Fin n → ℝ} (r : Cut (List.ofFn X)) : ∀ (cs : List (Cut (List.ofFn X))) (l : Cut (List.ofFn X)),
    histE n (pe l) (cs.map pe) (pe r) = hist l cs r
  | [], l => by funext x; simp [histE, hist, height, pe]
  | c :: cs, l => by
    funext x
    have := histE_eq r cs c
    simp only [List.map_cons, histE, hist, this, height, List.length_ofFn]
    rfl

theorem histE_meas {r : Ω → Pt} (hr : Measurable r) : ∀ (ps : List (Ω → Pt)) (a : Ω → Pt), Measurable a → (∀ p ∈ ps, Measurable p) →
    Measurable fun z : Ω × ℝ => histE n (a z.1) (ps.map fun p => p z.1) (r z.1) z.2
  | [], a, ha, _ => by simp only [List.map_nil, histE]; fun_prop
  | p :: ps, a, ha, hp => by
    have h1 : Measurable p := hp p List.mem_cons_self
    have h2 := histE_meas hr ps p h1 fun q hq => hp q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, histE]
    exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) (by fun_prop) h2

theorem inc_meas {r : Ω → Pt} (hr : Measurable r) : ∀ (ps : List (Ω → Pt)) (a : Ω → Pt), Measurable a → (∀ p ∈ ps, Measurable p) →
    MeasurableSet {ω | Increasing Prod.fst (a ω) (ps.map fun p => p ω) (r ω)}
  | [], a, ha, _ => by simp only [List.map_nil, increasing_nil]; exact measurableSet_lt ha.fst hr.fst
  | p :: ps, a, ha, hp => by
    have h1 : Measurable p := hp p List.mem_cons_self
    simp only [List.map_cons, increasing_cons]
    exact (measurableSet_lt ha.fst h1.fst).inter (inc_meas hr ps p h1 fun q hq => hp q (List.mem_cons_of_mem _ hq))

theorem inc_pe {X : List ℝ} (r : Cut X) : ∀ (cs : List (Cut X)) (l : Cut X),
    Increasing Prod.fst (pe l) (cs.map pe) (pe r) ↔ Cuts l cs r
  | [], l => by rw [Cuts, List.map_nil, increasing_nil, increasing_nil]; rfl
  | c :: cs, l => by
    have := inc_pe r cs c
    rw [Cuts, List.map_cons, increasing_cons, increasing_cons, this]; rfl

/-- The pool of the greedy cuts of M blocks from the starts js, against the lines A. -/
def poolAt (step : State n → Pt) (js : ℕ → List ℕ) (A : ℕ → ℕ → (Fin n → ℝ) → ℝ × ℝ) (M : ℕ) (X : Fin n → ℝ) :
    Set (Cut (List.ofFn X)) := blockPool M (js M) fun i _ => stepRule step X (A M i X)

/-- **A measurable choice.** -/
theorem exists_choice (hn : 0 < n) {g : (Fin n → ℝ) → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) {step : State n → Pt}
    (hs : IsStep step) (js : ℕ → List ℕ) {A : ℕ → ℕ → (Fin n → ℝ) → ℝ × ℝ} (hA : ∀ M i, Measurable (A M i)) :
    ∃ (M : (Fin n → ℝ) → ℕ) (H : (Fin n → ℝ) → ℝ → ℝ), Measurable M ∧ Measurable (Function.uncurry H) ∧
      ∀ X, (0 < M X ∧ M X ≤ n) ∧ ∃ cs, Cuts (left (List.ofFn X)) cs (right _) ∧ (∀ c ∈ cs, c ∈ poolAt step js A (M X) X) ∧
        H X = hist (left _) cs (right _) ∧ ∀ m, 0 < m → m ≤ n → ∀ ds, Cuts (left (List.ofFn X)) ds (right _) →
          (∀ c ∈ ds, c ∈ poolAt step js A m X) →
          loss (g X) (left _) cs (right _) + (M X:ℝ)/n ≤ loss (g X) (left _) ds (right _) + (m:ℝ)/n + 1/n := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let I := ℕ × List Entry
  let pts (q : I) : List ((Fin n → ℝ) → Pt) := q.2.map (point step q.1 (A q.1))
  have hpts (q : I) : ∀ p ∈ pts q, Measurable p := by
    intro p hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
    exact point_meas hs.meas (hA q.1) e
  have hl : Measurable fun X : Fin n → ℝ => pe (left (List.ofFn X)) := cutAt_meas 0
  have hr : Measurable fun X : Fin n → ℝ => pe (right (List.ofFn X)) :=
    measurable_const.prodMk (count_le_meas.comp (measurable_id.prodMk measurable_const))
  let G (q : I) (X : Fin n → ℝ) : ℝ → ℝ := histE n (pe (left (List.ofFn X))) ((pts q).map fun p => p X) (pe (right (List.ofFn X)))
  have hG (q : I) : Measurable fun z : (Fin n → ℝ) × ℝ => G q z.1 z.2 := histE_meas hr (pts q) _ hl (hpts q)
  let Φ (q : I) (X : Fin n → ℝ) : ℝ := (∫ x in (0:ℝ)..1, (G q X x - g X x)^2) + (q.1:ℝ)/n
  have hΦ (q : I) : Measurable (Φ q) := by
    refine Measurable.add_const ?_ _
    simp only [intervalIntegral.integral_of_le zero_le_one]
    have h2 : Measurable (Function.uncurry fun X x => (G q X x - g X x)^2) := ((hG q).sub hg).pow_const 2
    exact h2.stronglyMeasurable.integral_prod_right.measurable
  have hΦ0 : ∀ q X, 0 ≤ Φ q X := fun q X =>
    add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _) (by positivity)
  let V (q : I) (X : Fin n → ℝ) : Prop := (0 < q.1 ∧ q.1 ≤ n) ∧ (∀ e ∈ q.2, Here step q.1 (js q.1) (A q.1) e X) ∧
    Increasing Prod.fst (pe (left (List.ofFn X))) ((pts q).map fun p => p X) (pe (right (List.ofFn X)))
  have hV (q : I) : MeasurableSet {X | V q X} := by
    have e : {X : Fin n → ℝ | ∀ e ∈ q.2, Here step q.1 (js q.1) (A q.1) e X} =
        ⋂ e, ⋂ _ : e ∈ q.2, {X | Here step q.1 (js q.1) (A q.1) e X} := by ext X; simp
    have h1 : MeasurableSet {X : Fin n → ℝ | ∀ e ∈ q.2, Here step q.1 (js q.1) (A q.1) e X} := by
      rw [e]
      exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => here_meas hs.meas (hA q.1) e
    have h2 := inc_meas hr (pts q) _ hl (hpts q)
    have h3 : MeasurableSet {_X : Fin n → ℝ | 0 < q.1 ∧ q.1 ≤ n} := MeasurableSet.const _
    exact h3.inter (h1.inter h2)
  let q₀ : I := (1, [])
  have hV0 : ∀ X, V q₀ X := fun X => ⟨⟨one_pos, hn⟩, by simp [q₀], increasing_nil.mpr zero_lt_one⟩
  let C (q : I) (X : Fin n → ℝ) : ℝ := if V q X then Φ q X else Φ q₀ X
  have hC (q : I) : Measurable (C q) := Measurable.ite (hV q) (hΦ q) (hΦ q₀)
  have hbd : ∀ X, BddBelow (range fun q => C q X) := fun X => ⟨0, by
    rintro _ ⟨q, rfl⟩; simp only [C]; split; exacts [hΦ0 _ _, hΦ0 _ _]⟩
  have hinf : Measurable fun X => ⨅ q, C q X := Measurable.iInf hC
  have : Nonempty I := ⟨q₀⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat I
  have hex (X : Fin n → ℝ) : ∃ k, V (u k) X ∧ Φ (u k) X < (⨅ q, C q X) + 1/n := by
    obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ q, C q X) (by positivity : (0:ℝ) < 1/n))
    by_cases h : V q X
    · obtain ⟨k, rfl⟩ := hu q
      exact ⟨k, h, by simpa only [C, h, ite_true] using hq⟩
    · obtain ⟨k, hk⟩ := hu q₀
      exact ⟨k, by rw [hk]; exact hV0 X, by rw [hk]; simpa only [C, h, ite_false] using hq⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k =>
    (hV (u k)).inter (measurableSet_lt (hΦ _) (hinf.add_const _))
  refine ⟨fun X => (u (Nat.find (hex X))).1, fun X => G (u (Nat.find (hex X))) X, ?_, ?_, fun X => ?_⟩
  · exact (Measurable.of_discrete (f := fun k => (u k).1)).comp hN
  · exact OracleCount.GeneralPilot.measurable_select (s := fun z : (Fin n → ℝ) × ℝ => Nat.find (hex z.1))
      (φ := fun k z => G (u k) z.1 z.2) (fun k => (hN.comp measurable_fst) (measurableSet_singleton k)) fun k => hG (u k)
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := Nat.find_spec (hex X)
    set q := u (Nat.find (hex X))
    obtain ⟨cs, c1, c2⟩ : ∃ cs : List (Cut (List.ofFn X)), (∀ c ∈ cs, c ∈ poolAt step js A q.1 X) ∧
        cs.map pe = (pts q).map fun p => p X := by
      have key : ∀ L : List Entry, (∀ e ∈ L, Here step q.1 (js q.1) (A q.1) e X) → ∃ cs : List (Cut (List.ofFn X)),
          (∀ c ∈ cs, c ∈ poolAt step js A q.1 X) ∧ cs.map pe = (L.map (point step q.1 (A q.1))).map fun p => p X := by
        intro L
        induction L with
        | nil => exact fun _ => ⟨[], by simp, rfl⟩
        | cons e L ih =>
          intro h
          obtain ⟨cs, i1, i2⟩ := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
          have he := h e List.mem_cons_self
          obtain ⟨c, hc⟩ := here_cut hs e he
          refine ⟨c :: cs, ?_, by simp only [List.map_cons, hc, i2]⟩
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact (mem_blockPool hs).mpr ⟨e, he, hc⟩
          · exact i1 d hd
      exact key q.2 h2
    have hGcs : G q X = hist (left _) cs (right _) := by simp only [G, ← c2]; exact histE_eq _ _ _
    refine ⟨h1, cs, (inc_pe _ _ _).mp (by rw [c2]; exact h3), c1, hGcs, fun m hm hmn ds d1 d2 => ?_⟩
    obtain ⟨L, l1, l2⟩ : ∃ L : List Entry, (∀ e ∈ L, Here step m (js m) (A m) e X) ∧
        ds.map pe = (L.map (point step m (A m))).map fun p => p X := by
      clear d1
      induction ds with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons d ds ih =>
        obtain ⟨L, i1, i2⟩ := ih fun c hc => d2 c (List.mem_cons_of_mem _ hc)
        obtain ⟨e, e1, e2⟩ := (mem_blockPool hs).mp (d2 d List.mem_cons_self)
        refine ⟨e :: L, ?_, by simp only [List.map_cons, e2, i2]⟩
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | h
        · exact e1
        · exact i1 e' h
    have hv : V (m, L) X := ⟨⟨hm, hmn⟩, l1, by
      change Increasing _ _ ((L.map (point step m (A m))).map fun p => p X) _
      rw [← l2]; exact (inc_pe _ _ _).mpr d1⟩
    have k1 : (⨅ q, C q X) ≤ Φ (m, L) X := (ciInf_le (hbd X) (m, L)).trans_eq (by simp only [C, hv, ite_true])
    have k2 : G (m, L) X = hist (left _) ds (right _) := by
      change histE n _ ((L.map (point step m (A m))).map fun p => p X) _ = _
      rw [← l2]; exact histE_eq _ _ _
    have k3 : Φ q X = loss (g X) (left _) cs (right _) + (q.1:ℝ)/n := by simp only [Φ, hGcs]; rfl
    have k4 : Φ (m, L) X = loss (g X) (left _) ds (right _) + (m:ℝ)/n := by simp only [Φ, k2]; rfl
    linarith

end GreedyRule

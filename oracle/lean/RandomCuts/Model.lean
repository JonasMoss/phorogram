import RandomCuts.Tree
import BrownianRange.Smooth

/-! # Greedy splitting of a Brownian path with random candidate cuts

A bin (a,c) of the local model costs (c-a)³/12 + (w c - w a)²/(c-a) for the path w: squared bias plus
noise. Every bin gets M fresh cuts, independent and uniform on it. It is cut at the best of them if
that lowers the cost, and otherwise it is kept. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)

variable {M : ℕ} {w w' : ℝ → ℝ} {a c x k l : ℝ}

/-- The cost of the bin (a,c) for the path w. -/
def cost (w : ℝ → ℝ) (a c : ℝ) : ℝ := (c-a)^3/12 + (w c - w a)^2/(c-a)

/-- The place that divides the bin (a,c) in the proportion p to 1-p. -/
def place (a c p : ℝ) : ℝ := a + (c-a)*p

/-- The cost after a cut at u. -/
def after (w : ℝ → ℝ) (a c u : ℝ) : ℝ := cost w a u + cost w u c

/-- Candidate i lowers the cost and no other candidate lowers it more. -/
def Best (w : ℝ → ℝ) (a c : ℝ) (U : Fin M → ℝ) (i : Fin M) : Prop :=
  after w a c (place a c (U i)) < cost w a c ∧
    ∀ j, after w a c (place a c (U i)) ≤ after w a c (place a c (U j))

open Classical in
/-- The value of g at an i with the property P, or z if there is none. A fixed choice breaks ties. -/
def atBest {β : Type} (P : Fin M → Prop) (g : Fin M → β) (z : β) : β := if h : ∃ i, P i then g h.choose else z

/-- The total cost of the bins after d rounds of greedy splitting, started from (a,c). The tree V holds
the M candidate fractions of every node. A bin is cut at a best candidate, and a bin that no candidate
improves is kept. -/
def greedy (w : ℝ → ℝ) : ℕ → Tree (Fin M → ℝ) → ℝ → ℝ → ℝ
  | 0, _, a, c => cost w a c
  | d+1, V, a, c => atBest (Best w a c (V []))
      (fun i => greedy w d (below false V) a (place a c (V [] i)) +
        greedy w d (below true V) (place a c (V [] i)) c) (cost w a c)

theorem atBest_cases (P : Fin M → Prop) :
    (∃ i, P i ∧ ∀ {β : Type} (g : Fin M → β) (z : β), atBest P g z = g i) ∨
      ((∀ i, ¬P i) ∧ ∀ {β : Type} (g : Fin M → β) (z : β), atBest P g z = z) := by
  by_cases h : ∃ i, P i
  · exact Or.inl ⟨h.choose, h.choose_spec, fun g z => dite_eq_left h⟩
  · exact Or.inr ⟨not_exists.mp h, fun g z => dite_eq_right h⟩

/-- The cost at the end. It falls with the number of rounds and is nonnegative, so this is the limit
(`final_tendsto`). -/
def final (w : ℝ → ℝ) (V : Tree (Fin M → ℝ)) (a c : ℝ) : ℝ := ⨅ d, greedy w d V a c

/-- A uniform fraction. -/
def uniform : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform := ⟨by simp [uniform]⟩

/-- M independent uniform fractions at every node, independent over the nodes. -/
def cutLaw (M : ℕ) : Measure (Tree (Fin M → ℝ)) := treeLaw (Measure.pi fun _ => uniform)

instance : IsProbabilityMeasure (cutLaw M) := by unfold cutLaw; infer_instance

/-- The mean cost of greedy splitting on [0,l], for a Brownian path that is independent of the cuts. -/
def meanCost (M : ℕ) (l : ℝ) : ℝ := ∫ p : Path × Tree (Fin M → ℝ), final p.1 p.2 0 l ∂wiener.prod (cutLaw M)

/-- All cuts are inside their bins. -/
def Inside (V : Tree (Fin M → ℝ)) : Prop := ∀ v i, V v i ∈ Ioo (0:ℝ) 1

theorem Inside.below {V : Tree (Fin M → ℝ)} (h : Inside V) (b : Bool) : Inside (below b V) :=
  fun v => h (b :: v)

theorem uniform_ae : ∀ᵐ p ∂uniform, p ∈ Ioo (0:ℝ) 1 := by
  rw [uniform, ← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem root_ae : ∀ᵐ U ∂(Measure.pi fun _ : Fin M => uniform), ∀ i, U i ∈ Ioo (0:ℝ) 1 :=
  ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin M => uniform) i).quasiMeasurePreserving.ae uniform_ae

theorem inside_ae : ∀ᵐ V ∂cutLaw M, Inside V := all_nodes _ root_ae

theorem place_mem (hac : a < c) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : place a c p ∈ Ioo a c := by
  have := sub_pos.mpr hac
  constructor <;> unfold place <;> nlinarith [hp.1, hp.2]

theorem cost_nonneg (h : a ≤ c) : 0 ≤ cost w a c := by
  have := sub_nonneg.mpr h
  unfold cost; positivity

theorem greedy_succ (d : ℕ) : ∀ (V : Tree (Fin M → ℝ)) a c, greedy w (d+1) V a c ≤ greedy w d V a c := by
  induction d with
  | zero =>
    intro V a c
    rcases atBest_cases (Best w a c (V [])) with ⟨i, hi, h⟩ | ⟨_, h⟩
    · exact (h _ _).trans_le hi.1.le
    · exact (h _ _).le
  | succ d ih =>
    intro V a c
    rw [greedy, greedy]
    rcases atBest_cases (Best w a c (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩
    · rw [h, h]; exact add_le_add (ih _ _ _) (ih _ _ _)
    · rw [h, h]

theorem greedy_nonneg (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → a < c → 0 ≤ greedy w d V a c := by
  induction d with
  | zero => intro V a c _ h; exact cost_nonneg h.le
  | succ d ih =>
    intro V a c hV h
    rw [greedy]
    rcases atBest_cases (Best w a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> rw [e]
    · have := place_mem h (hV [] i)
      exact add_nonneg (ih (hV.below _) this.1) (ih (hV.below _) this.2)
    · exact cost_nonneg h.le

theorem final_tendsto {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) :
    Tendsto (fun d => greedy w d V a c) atTop (𝓝 (final w V a c)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun d => greedy_succ d V a c)
    ⟨0, by rintro _ ⟨d, rfl⟩; exact greedy_nonneg d hV h⟩

theorem final_nonneg {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) : 0 ≤ final w V a c :=
  Real.iInf_nonneg fun d => greedy_nonneg d hV h

theorem final_le {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) : final w V a c ≤ cost w a c :=
  ciInf_le (f := fun d => greedy w d V a c) ⟨0, by rintro _ ⟨d, rfl⟩; exact greedy_nonneg d hV h⟩ 0

/-- The first round. -/
theorem final_step {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) :
    final w V a c = atBest (Best w a c (V [])) (fun i => final w (below false V) a (place a c (V [] i)) +
      final w (below true V) (place a c (V [] i)) c) (cost w a c) := by
  refine tendsto_nhds_unique ((final_tendsto hV h).comp (tendsto_add_atTop_nat 1)) ?_
  change Tendsto (fun d => greedy w (d+1) V a c) _ _
  simp only [greedy]
  rcases atBest_cases (Best w a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> simp only [e]
  · have hp := place_mem h (hV [] i)
    exact (final_tendsto (hV.below _) hp.1).add (final_tendsto (hV.below _) hp.2)
  · exact tendsto_const_nhds

/-- Only increments on the bin matter. -/
theorem greedy_move (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → a < c →
    (∀ t ∈ Icc a c, w' t = w (x+t) - k) → greedy w' d V a c = greedy w d V (x+a) (x+c) := by
  have pl (a c p) : place (x+a) (x+c) p = x + place a c p := by unfold place; ring
  have co {a c : ℝ} (h1 : w' a = w (x+a) - k) (h2 : w' c = w (x+c) - k) :
      cost w' a c = cost w (x+a) (x+c) := by
    unfold cost; rw [h1, h2, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
  induction d with
  | zero =>
    intro V a c _ h hw
    exact co (hw a ⟨le_rfl, h.le⟩) (hw c ⟨h.le, le_rfl⟩)
  | succ d ih =>
    intro V a c hV h hw
    have h0 := co (hw a ⟨le_rfl, h.le⟩) (hw c ⟨h.le, le_rfl⟩)
    have h1 (i) : after w' a c (place a c (V [] i)) = after w (x+a) (x+c) (place (x+a) (x+c) (V [] i)) := by
      have hp := place_mem h (hV [] i)
      have := hw _ ⟨hp.1.le, hp.2.le⟩
      rw [pl, after, after, co (hw a ⟨le_rfl, h.le⟩) this, co this (hw c ⟨h.le, le_rfl⟩)]
    have hB : Best w' a c (V []) = Best w (x+a) (x+c) (V []) := by
      funext i; simp only [Best, h1, h0]
    rw [greedy, greedy, hB, h0]
    congr 1
    funext i
    have hp := place_mem h (hV [] i)
    rw [pl, ih (hV.below _) hp.1 fun t ht => hw t ⟨ht.1, ht.2.trans hp.2.le⟩,
      ih (hV.below _) hp.2 fun t ht => hw t ⟨hp.1.le.trans ht.1, ht.2⟩]

theorem final_move {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c)
    (hw : ∀ t ∈ Icc a c, w' t = w (x+t) - k) : final w' V a c = final w V (x+a) (x+c) :=
  iInf_congr fun d => greedy_move d hV h hw

/-! ### Measurability -/

theorem cost_meas {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Path} {f g : Ω → ℝ} (hW : Measurable W)
    (hf : Measurable f) (hg : Measurable g) : Measurable fun o => cost (W o) (f o) (g o) := by
  have ev {f : Ω → ℝ} (hf : Measurable f) : Measurable fun o => W o (f o) :=
    BrownianRange.eval_joint.comp (hf.prodMk hW)
  exact (((hg.sub hf).pow_const 3).div_const 12).add ((((ev hg).sub (ev hf)).pow_const 2).div (hg.sub hf))

/-- A value that depends on a finite set of measurable conditions. -/
theorem table_meas {Ω I β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype I] {B : Ω → I → Prop}
    {Φ : Set I → Ω → β} (hB : ∀ i, MeasurableSet {o | B o i}) (hΦ : ∀ S, Measurable (Φ S)) :
    Measurable fun o => Φ {i | B o i} o := by
  intro t ht
  have e : (fun o => Φ {i | B o i} o) ⁻¹' t = ⋃ S, ({o | {i | B o i} = S} ∩ Φ S ⁻¹' t) := by
    ext o; simp
  rw [e]
  refine MeasurableSet.iUnion fun S => MeasurableSet.inter ?_ (hΦ S ht)
  have : {o | {i | B o i} = S} = ⋂ i, {o | B o i ↔ i ∈ S} := by
    ext o; simp [Set.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : i ∈ S
  · simpa [h] using hB i
  · simp only [h, iff_false]; exact (hB i).compl

theorem atBest_meas {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {P : Ω → Fin M → Prop}
    {g : Ω → Fin M → β} {z : Ω → β}
    (hP : ∀ i, MeasurableSet {o | P o i}) (hg : ∀ i, Measurable fun o => g o i) (hz : Measurable z) :
    Measurable fun o => atBest (P o) (g o) (z o) := by
  refine table_meas (Φ := fun S o => atBest (· ∈ S) (g o) (z o)) hP fun S => ?_
  rcases atBest_cases (· ∈ S) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> simp only [e]
  exacts [hg i, hz]

theorem best_meas {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Path} {U : Ω → Fin M → ℝ} {f g : Ω → ℝ}
    (hW : Measurable W) (hU : Measurable U) (hf : Measurable f) (hg : Measurable g) (i : Fin M) :
    MeasurableSet {o | Best (W o) (f o) (g o) (U o) i} := by
  have hp (i) : Measurable fun o => place (f o) (g o) (U o i) :=
    hf.add ((hg.sub hf).mul ((measurable_pi_apply i).comp hU))
  have ha (i) : Measurable fun o => after (W o) (f o) (g o) (place (f o) (g o) (U o i)) :=
    (cost_meas hW hf (hp i)).add (cost_meas hW (hp i) hg)
  have e : {o | Best (W o) (f o) (g o) (U o) i} =
      {o | after (W o) (f o) (g o) (place (f o) (g o) (U o i)) < cost (W o) (f o) (g o)} ∩
      ⋂ j, {o | after (W o) (f o) (g o) (place (f o) (g o) (U o i)) ≤
        after (W o) (f o) (g o) (place (f o) (g o) (U o j))} := by ext o; simp [Best]
  rw [e]
  exact (measurableSet_lt (ha i) (cost_meas hW hf hg)).inter
    (MeasurableSet.iInter fun j => measurableSet_le (ha i) (ha j))

theorem greedy_meas (d : ℕ) {Ω : Type} [MeasurableSpace Ω] : ∀ {W : Ω → Path} {V : Ω → Tree (Fin M → ℝ)}
    {f g : Ω → ℝ}, Measurable W → Measurable V → Measurable f → Measurable g →
    Measurable fun o => greedy (W o) d (V o) (f o) (g o) := by
  induction d with
  | zero => intro W V f g hW _ hf hg; exact cost_meas hW hf hg
  | succ d ih =>
    intro W V f g hW hV hf hg
    have hU : Measurable fun o => V o [] := (measurable_pi_apply []).comp hV
    have hp (i) : Measurable fun o => place (f o) (g o) (V o [] i) :=
      hf.add ((hg.sub hf).mul ((measurable_pi_apply i).comp hU))
    exact atBest_meas (best_meas hW hU hf hg)
      (fun i => (ih hW ((below_meas _).comp hV) hf (hp i)).add (ih hW ((below_meas _).comp hV) (hp i) hg))
      (cost_meas hW hf hg)

theorem final_meas {Ω : Type} [MeasurableSpace Ω] {W : Ω → Path} {V : Ω → Tree (Fin M → ℝ)}
    {f g : Ω → ℝ} (hW : Measurable W) (hV : Measurable V) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun o => final (W o) (V o) (f o) (g o) :=
  Measurable.iInf fun d => greedy_meas d hW hV hf hg

end OracleCount.RandomCuts

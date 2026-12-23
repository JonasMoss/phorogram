module

public import AlmostSure.Shift
public import AlmostSure.Regular
import Mathlib.Tactic

/-! # Block values are measurable (package S3, second part)

The value of a block is an infimum over countably many states, those with rational knots or knots
at the block ends. For fixed knots everything is a function of finitely many counts in the block.
So block values of disjoint blocks are independent in the Poisson model. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {a b l m r x v q t : ℝ} {P Q : Bins} {f g : ℝ → ℝ} {n K : ℕ} {L R : Prop} {z : ℕ → ℝ}

/-! ### Rational knots -/

open Classical in
/-- Round down to a multiple of 1/(G+1), except at a and b. -/
def ratShift (a b : ℝ) (G : ℕ) (x : ℝ) : ℝ :=
  if x = a ∨ x = b then x else (⌊x*(G+1:ℕ)⌋ : ℝ)/(G+1:ℕ)

theorem ratShift_bounds (a b : ℝ) (G : ℕ) (x : ℝ) :
    x - 1/((G:ℝ)+1) ≤ ratShift a b G x ∧ ratShift a b G x ≤ x := by
  have hG : (0:ℝ) < (G:ℝ)+1 := by positivity
  unfold ratShift
  split_ifs with h
  · exact ⟨by linarith [one_div_pos.mpr hG], le_rfl⟩
  · push_cast
    rw [le_div_iff₀ hG, div_le_iff₀ hG, sub_mul, one_div, inv_mul_cancel₀ hG.ne']
    exact ⟨(Int.sub_one_lt_floor _).le, Int.floor_le _⟩

theorem ratShift_left (a b : ℝ) : LeftShift a b atTop (ratShift a b) := by
  refine ⟨fun i => by simp [ratShift], fun i => by simp [ratShift],
    Eventually.of_forall fun i x => (ratShift_bounds a b i x).2, fun x => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun i => (ratShift_bounds a b i x).1) (fun i => (ratShift_bounds a b i x).2)
  simpa using (tendsto_const_nhds (x := x)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The rationals together with a and b. -/
def ratKnots (a b : ℝ) : Set ℝ := {a, b} ∪ range ((↑) : ℚ → ℝ)

theorem ratKnots_countable (a b : ℝ) : (ratKnots a b).Countable :=
  (toFinite _).countable.union (countable_range _)

theorem ratShift_mem (a b : ℝ) (G : ℕ) (x : ℝ) : ratShift a b G x ∈ ratKnots a b := by
  unfold ratShift
  split_ifs with h
  · exact Or.inl h
  · exact Or.inr ⟨(⌊x*(G+1:ℕ)⌋ : ℚ)/(G+1:ℕ), by push_cast; rfl⟩

/-- States with knots in a countable set. -/
def ratCells (a b : ℝ) : Set Cells :=
  range fun p : ratKnots a b × ratKnots a b × Finset (ratKnots a b × ratKnots a b) =>
    ⟨p.1, p.2.1, p.2.2.image fun e => ((e.1:ℝ), (e.2:ℝ))⟩

theorem ratCells_countable (a b : ℝ) : (ratCells a b).Countable := by
  have := (ratKnots_countable a b).to_subtype
  exact countable_range _

theorem moveCells_mem (a b : ℝ) (G : ℕ) (s : Cells) :
    moveCells (ratShift a b G) s ∈ ratCells a b := by
  classical
  let ρ (x : ℝ) : ratKnots a b := ⟨ratShift a b G x, ratShift_mem a b G x⟩
  refine ⟨⟨ρ s.left, ρ s.right, s.bins.image fun e => (ρ e.1, ρ e.2)⟩, ?_⟩
  simp only [moveCells, move, Finset.image_image, ρ]
  rfl

/-- **Lemma 2**, first part: countably many states are enough. -/
theorem blockVal_lt {w : Batch} {A : Batch → Bins → ℝ} (hA : IsCount a b A) (hf : Continuous f)
    (hn : 0 < n) (ht : 0 ≤ t) (hab : a < b) {y : ℝ} : blockVal f n t A a b L R w < y ↔
      ∃ s ∈ ratCells a b, IsState w a b L R s ∧ stateVal f n t A w a b s < y := by
  constructor
  · intro h
    have : Nonempty {s // IsState w a b L R s} :=
      let ⟨s, hs⟩ := exists_state w hab L R; ⟨⟨s, hs⟩⟩
    obtain ⟨⟨s, hs⟩, h1⟩ := (ciInf_lt_iff (blockVal_bdd hA ht f n w L R)).mp h
    obtain ⟨G, h2⟩ := (hs.shift hA hf hn (ratShift_left a b) h1).exists
    exact ⟨_, moveCells_mem a b G s, h2⟩
  · rintro ⟨s, -, hs, h⟩
    exact (blockVal_le hA ht hs).trans_lt h

/-! ### Fixed knots -/

section fixed
variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Batch}

theorem full_measurable (hW : ∀ l r, a ≤ l → r ≤ b → Measurable fun ω => cnt (W ω) l r)
    (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) : MeasurableSet {ω | Full (W ω) l r} := by
  have h : {ω | Full (W ω) l r}ᶜ = ⋃ N : ℕ, ⋃ k : ℕ, ⋃ _ : 1 ≤ k ∧ k < N,
      {ω | cnt (W ω) l r = N} ∩ {ω | cnt (W ω) l (l + k*((r-l)/N)) = k} := by
    ext ω
    simp only [mem_compl_iff, mem_ofPred_eq, Full, mem_iUnion, mem_inter_iff, exists_prop]
    push Not
    constructor
    · rintro ⟨k, h1, h2, h3⟩
      exact ⟨_, k, ⟨h1, h2⟩, rfl, h3⟩
    · rintro ⟨N, k, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨k, h1, by rw [h3]; exact h2, by rw [h3]; exact h4⟩
  refine MeasurableSet.of_compl (h ▸ ?_)
  refine .iUnion fun N => .iUnion fun k => .iUnion fun hk => ?_
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkN : (k:ℝ)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hk.2.le)
  have h1 : l + k*((r-l)/N) ≤ b := by
    have : k*((r-l)/N) = (k:ℝ)/N*(r-l) := by ring
    have := mul_le_mul_of_nonneg_right hkN (sub_nonneg.mpr hlr)
    linarith
  exact ((hW l r hl hr) (measurableSet_singleton N)).inter
    ((hW l _ hl h1) (measurableSet_singleton k))

theorem binCost_measurable (hW : ∀ l r, a ≤ l → r ≤ b → Measurable fun ω => cnt (W ω) l r)
    (f : ℝ → ℝ) (n : ℕ) {e : ℝ × ℝ} (h1 : a ≤ e.1) (h2 : e.2 ≤ b) :
    Measurable fun ω => binCost f n (W ω) e :=
  (measurable_of_countable fun c : ℕ => n * ∫ x in e.1..e.2, (f x - c/(n*(e.2-e.1)))^2).comp
    (hW _ _ h1 h2)

theorem occ_measurable {A : Batch → Bins → ℝ}
    (hW : ∀ l r, a ≤ l → r ≤ b → Measurable fun ω => cnt (W ω) l r)
    (hA : ∀ P : Bins, (∀ e ∈ P, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b) → Measurable fun ω => A (W ω) P)
    (hP : ∀ e ∈ P, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b) :
    Measurable fun ω => A (W ω) (occ (W ω) P) := by
  classical
  have h1 (Q : Bins) : MeasurableSet {ω | occ (W ω) P = Q} := by
    have h2 : {ω | occ (W ω) P = Q} = ⋂ e ∈ P ∪ Q,
        {ω | (e ∈ P ∧ 0 < cnt (W ω) e.1 e.2) ↔ e ∈ Q} := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, occ, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_union]
      exact ⟨fun h e _ => h e, fun h e => ⟨fun h' => (h e (Or.inl h'.1)).mp h',
        fun h' => (h e (Or.inr h')).mpr h'⟩⟩
    rw [h2]
    refine Finset.measurableSet_biInter _ fun e _ => ?_
    by_cases he : e ∈ P
    · have h3 : MeasurableSet {ω | 0 < cnt (W ω) e.1 e.2} :=
        (hW _ _ (hP e he).1 (hP e he).2.2) measurableSet_Ioi
      by_cases hq : e ∈ Q
      · simpa only [he, hq, true_and, iff_true] using h3
      · simp only [he, hq, true_and, iff_false]; exact h3.compl
    · simp [he]
  have h2 : (fun ω => A (W ω) (occ (W ω) P)) = fun ω => ∑ Q ∈ P.powerset,
      {ω | occ (W ω) P = Q}.indicator (fun ω => A (W ω) Q) ω := by
    ext ω
    rw [Finset.sum_eq_single_of_mem (occ (W ω) P)
      (Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
    · simp
    · intro Q _ hQ
      exact indicator_of_notMem (fun h => hQ (Eq.symm h)) _
  rw [h2]
  exact Finset.measurable_sum _ fun Q hQ =>
    (hA Q fun e he => hP e (Finset.mem_powerset.mp hQ he)).indicator (h1 Q)

theorem state_measurable {A : Batch → Bins → ℝ}
    (hW : ∀ l r, a ≤ l → r ≤ b → Measurable fun ω => cnt (W ω) l r)
    (hA : ∀ P : Bins, (∀ e ∈ P, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b) → Measurable fun ω => A (W ω) P)
    (f : ℝ → ℝ) (n : ℕ) (t y : ℝ) (L R : Prop) (s : Cells) :
    MeasurableSet {ω | IsState (W ω) a b L R s ∧ stateVal f n t A (W ω) a b s < y} := by
  by_cases h : ∃ w, IsState w a b L R s
  swap
  · have h1 : {ω | IsState (W ω) a b L R s ∧ stateVal f n t A (W ω) a b s < y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ω hω => h ⟨W ω, hω.1⟩
    rw [h1]; exact .empty
  obtain ⟨w, hs⟩ := h
  have hp (e : ℝ × ℝ) (he : e ∈ s.bins) : a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b := by
    have := hs.part.proper e he
    exact ⟨hs.le_left.trans this.1, this.2.1, this.2.2.trans hs.le_right⟩
  have h1 : {ω | IsState (W ω) a b L R s ∧ stateVal f n t A (W ω) a b s < y} =
      (⋂ e ∈ s.bins, {ω | Full (W ω) e.1 e.2}) ∩ {ω | stateVal f n t A (W ω) a b s < y} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr_left fun _ => ⟨fun h => h.full, fun h => ⟨hs.le_left, hs.le_mid, hs.le_right,
      hs.eq_left, hs.eq_right, hs.part, h⟩⟩
  rw [h1]
  refine (Finset.measurableSet_biInter _ fun e he =>
    full_measurable hW (hp e he).1 (hp e he).2.1.le (hp e he).2.2).inter
    (measurableSet_lt ?_ measurable_const)
  exact (measurable_const.add (Finset.measurable_sum _ fun e he =>
    binCost_measurable hW f n (hp e he).1 (hp e he).2.2)).sub
      ((occ_measurable hW hA hp).const_mul t)

end fixed

/-! ### Lemma 2 -/

theorem cnt_region (hl : a ≤ l) (hr : r ≤ b) :
    Measurable[regionField a b] fun w => cnt w l r := by
  have h : Measurable[regionField a b] (fun w (S : {S : Set ℝ // MeasurableSet S ∧ S ⊆ Ico a b}) =>
      countIn S.1 w) := measurable_iff_comap_le.mpr le_rfl
  exact (measurable_pi_apply (⟨Ico l r, measurableSet_Ico, Ico_subset_Ico hl hr⟩ :
    {S : Set ℝ // MeasurableSet S ∧ S ⊆ Ico a b})).comp h

theorem region_le (a b : ℝ) : regionField a b ≤ (inferInstance : MeasurableSpace Batch) :=
  measurable_iff_comap_le.mp (Measurable.of_eval fun S => measurable_countIn S.2.1)

/-- **Lemma 2** for one block. -/
theorem blockVal_measurable {A : Batch → Bins → ℝ} (hA : IsCount a b A) (hf : Continuous f)
    (hn : 0 < n) (ht : 0 ≤ t) (hab : a < b) (L R : Prop) :
    Measurable[regionField a b] (blockVal f n t A a b L R) := by
  let _ : MeasurableSpace Batch := regionField a b
  refine measurable_of_Iio fun y => ?_
  have h : blockVal f n t A a b L R ⁻¹' Iio y = ⋃ s ∈ ratCells a b,
      {w | IsState w a b L R s ∧ stateVal f n t A w a b s < y} := by
    ext w
    simp only [mem_preimage, mem_Iio, blockVal_lt hA hf hn ht hab, mem_iUnion, mem_ofPred_eq,
      exists_prop]
  rw [h]
  exact .biUnion (ratCells_countable a b) fun s _ =>
    state_measurable (W := id) (fun l r hl hr => cnt_region hl hr) hA.meas f n t y L R s

theorem val_measurable (hf : Continuous f) (hz : IsBlocks K z v) (hv : 0 < v) (hn : 0 < n)
    (ht : 0 ≤ t) {A : ℕ → Batch → Bins → ℝ} {J : ℕ} (hJ : J < K)
    (hA : IsCount (z J) (z (J+1)) (A J)) :
    Measurable[regionField (z J) (z (J+1))] (val f n t A K z J) :=
  blockVal_measurable hA hf hn ht (hz.lt hv hJ) _ _

/-! ### Counts given by a weight of each bin -/

/-- Sums over the bins of a function of the bin and the data in it. -/
theorem isCount_sum {φ : Batch → ℝ × ℝ → ℝ} (h1 : ∀ w e, |φ w e| ≤ 1)
    (h2 : ∀ w (e : ℝ × ℝ), a ≤ e.1 → e.1 < e.2 → e.2 ≤ b → 0 < cnt w e.1 e.2 → Full w e.1 e.2 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ × ℝ, e.1 - δ ≤ d.1 → d.1 ≤ e.1 → a ≤ d.1 → e.2 - δ ≤ d.2 →
        d.2 ≤ e.2 → φ w d = φ w e)
    (h3 : ∀ e : ℝ × ℝ, a ≤ e.1 → e.1 < e.2 → e.2 ≤ b →
      Measurable[regionField a b] fun w => φ w e) :
    IsCount a b fun w P => ∑ e ∈ P, φ w e := by
  classical
  have hc (w : Batch) (S : Bins) : |∑ e ∈ S, φ w e| ≤ S.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => h1 w e).trans ?_)
    simp
  refine ⟨fun w => by simp, fun w P Q _ _ => ?_, fun w P hP => ?_, fun P hP => ?_⟩
  · rw [← Finset.sum_sdiff_sub_sum_sdiff]
    refine (abs_sub _ _).trans ((add_le_add (hc w _) (hc w _)).trans_eq ?_)
    rw [symmDiff, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    push_cast; rfl
  · choose! δ d1 d2 using h2 w
    obtain ⟨δ₀, k1, -, k2⟩ := exists_common P (fun e => min (δ e) ((e.2-e.1)/2)) fun e he => by
      have hp := hP.proper e he
      exact lt_min (d1 e hp.1 hp.2.1 hp.2.2 (hP.occ e he) (hP.full e he)) (by linarith)
    refine ⟨δ₀, k1, fun σ hσ => ?_⟩
    have k3 (e) (he : e ∈ P) : δ₀ ≤ δ e := (k2 e he).trans (min_le_left _ _)
    have k4 (e) (he : e ∈ P) : δ₀ ≤ (e.2-e.1)/2 := (k2 e he).trans (min_le_right _ _)
    have hlt {e d : ℝ × ℝ} (he : e ∈ P) (hd : d ∈ P) (h : e.2 ≤ d.1) : σ e.1 < σ d.1 := by
      have := (hσ e he).1.2.1; have := (hσ d hd).1.1; have := k4 e he
      have := (hP.proper e he).2.1
      linarith
    have hinj : InjOn (fun e : ℝ × ℝ => (σ e.1, σ e.2)) P := by
      intro e he d hd hed
      simp only [Prod.mk.injEq] at hed
      rcases hP.sep e he d hd with h | h | h
      · exact h
      · exact ((hlt he hd h).ne hed.1).elim
      · exact ((hlt hd he h).ne' hed.1).elim
    rw [move, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun e he => ?_
    have hp := hP.proper e he
    have h5 := hσ e he
    have := k3 e he
    exact d2 e hp.1 hp.2.1 hp.2.2 (hP.occ e he) (hP.full e he) _ (by simp only; linarith [h5.1.1])
      h5.1.2.1 h5.1.2.2 (by simp only; linarith [h5.2.1]) h5.2.2
  · let _ : MeasurableSpace Batch := regionField a b
    exact Finset.measurable_sum _ fun e he => h3 e (hP e he).1 (hP e he).2.1 (hP e he).2.2

end OracleCount.AlmostSure

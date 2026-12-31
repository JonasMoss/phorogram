module

public import TautString.Refit
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The string is a measurable function of the sample

`measurable_rule`: there are functions of (X, x), measurable in both variables, that equal the slope
and the histogram for every string of every sample with distinct observations in (0,1). The path is
determined by its values V at the observations. The pairs (X, V) form a measurable set, and V is
unique, so V is a measurable function of X (Lusin and Souslin). -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.TautString

/-- A measurable relation that determines b for every a in A is a measurable function on A. -/
theorem exists_measurable_choice {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {Γ : Set (α × β)} {A : Set α}
    (hΓ : MeasurableSet Γ) (hA : MeasurableSet A) (h : ∀ a ∈ A, ∃ b, (a, b) ∈ Γ)
    (hu : ∀ a ∈ A, ∀ b b', (a, b) ∈ Γ → (a, b') ∈ Γ → b = b') :
    ∃ φ : α → β, Measurable φ ∧ ∀ a ∈ A, (a, φ a) ∈ Γ := by
  classical
  let b₀ : β := Classical.arbitrary β
  let φ (a : α) : β := if ha : a ∈ A then (h a ha).choose else b₀
  have hφ (a) (ha : a ∈ A) : (a, φ a) ∈ Γ := by
    simp only [φ, ha, dite_true]; exact (h a ha).choose_spec
  refine ⟨φ, fun T hT => ?_, hφ⟩
  have e : φ ⁻¹' T = Prod.fst '' (Γ ∩ (A ×ˢ T)) ∪ (Aᶜ ∩ {_a | b₀ ∈ T}) := by
    ext a
    by_cases ha : a ∈ A
    · simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_prod, Prod.exists,
        exists_and_right, exists_eq_right, mem_compl_iff, ha, not_true, false_and, or_false, true_and]
      exact ⟨fun h1 => ⟨φ a, hφ a ha, h1⟩, fun ⟨b, h1, h2⟩ => hu a ha _ _ h1 (hφ a ha) ▸ h2⟩
    · have : φ a = b₀ := by simp only [φ, ha, dite_false]
      simp [ha, this]
  rw [e]
  refine ((hΓ.inter (hA.prod hT)).image_of_measurable_injOn measurable_fst ?_).union
    (hA.compl.inter (.const _))
  rintro ⟨a, b⟩ ⟨h1, h2, -⟩ ⟨a', b'⟩ ⟨h1', -⟩ rfl
  exact Prod.ext rfl (hu a h2 _ _ h1 h1')

variable {n : ℕ} {X : Fin n → ℝ} {ε : ℝ} {π : Equiv.Perm (Fin n)}

/-- The observations are distinct and in (0,1). -/
def Good (X : Fin n → ℝ) : Prop := Function.Injective X ∧ ∀ i, X i ∈ Ioo (0:ℝ) 1

/-- The good samples with the order π. -/
def orderCell (π : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) := {X | Good X ∧ Tuple.sort X = π}

theorem good_measurable : MeasurableSet {X : Fin n → ℝ | Good X} := by
  have e : {X : Fin n → ℝ | Good X} =
      (⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {X | X i ≠ X j}) ∩ ⋂ i, (fun X => X i) ⁻¹' Ioo (0:ℝ) 1 := by
    ext X
    simp only [Good, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    exact and_congr_left fun _ => ⟨fun h i j hij he => hij (h he), fun h i j he =>
      by_contra fun hij => h i j hij he⟩
  rw [e]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl).inter
    (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioo)

theorem orderCell_measurable (π : Equiv.Perm (Fin n)) : MeasurableSet (orderCell π) := by
  have e : orderCell π = {X | Good X} ∩ ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {X | X (π i) ≤ X (π j)} := by
    ext X
    simp only [orderCell, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun hX => ⟨?_, fun h => ?_⟩
    · rintro rfl i j hij; exact Tuple.monotone_sort X hij
    · refine (Tuple.eq_sort_iff.mpr ⟨h, fun i j _ he => ?_⟩).symm
      exact le_of_eq (hX.1 he)
  rw [e]
  exact good_measurable.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))

@[fun_prop] theorem knot_measurable (π : Equiv.Perm (Fin n)) (i : ℕ) :
    Measurable fun X : Fin n → ℝ => knot X π i := by
  unfold knot; split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _
  · exact measurable_const

/-- The path at the observations is a measurable function of the sample. The radius r may depend
on the sample. -/
theorem exists_values {r : (Fin n → ℝ) → ℝ} (hn : 0 < n) (hr : Measurable r)
    (hε : ∀ X, 1/n ≤ 2*r X) (π : Equiv.Perm (Fin n)) :
    ∃ V : (Fin n → ℝ) → ℕ → ℝ, Measurable V ∧
      ∀ X ∈ orderCell π, InBox n (r X) (knot X π) (V X) := by
  have hε0 (X) : 0 ≤ r X := by have : 0 ≤ 1/(n:ℝ) := by positivity
                               linarith [hε X]
  have hO {X : Fin n → ℝ} (hX : X ∈ orderCell π) : Order X (knot X π) := by
    obtain ⟨h, rfl⟩ := hX; exact order_sort h.1 h.2
  refine exists_measurable_choice (Γ := {p : (Fin n → ℝ) × (ℕ → ℝ) | InBox n (r p.1) (knot p.1 π) p.2})
    ?_ (orderCell_measurable π) (fun X hX => exists_inBox (hO hX).mono (hε X)) fun X hX V V' h h' => ?_
  · have hs (i : ℕ) : Measurable fun p : (Fin n → ℝ) × (ℕ → ℝ) => cellSlope (knot p.1 π) p.2 i := by
      unfold cellSlope; fun_prop
    have hv (i : ℕ) : Measurable fun p : (Fin n → ℝ) × (ℕ → ℝ) => p.2 i := by fun_prop
    refine measurableSet_setOfPred.mpr (Measurable.and (.forall fun i => ?_)
      (.forall fun i => .imp measurable_const (.and (.imp ?_ ?_) (.imp ?_ ?_))))
    · have hlo : Measurable fun p : (Fin n → ℝ) × (ℕ → ℝ) => boxLo n (r p.1) i := by
        unfold boxLo; split_ifs <;> fun_prop
      have hhi : Measurable fun p : (Fin n → ℝ) × (ℕ → ℝ) => boxHi n (r p.1) i := by
        unfold boxHi; split_ifs <;> fun_prop
      exact measurableSet_setOfPred.mp ((measurableSet_le hlo (hv i)).inter
        (measurableSet_le (hv i) hhi))
    · exact measurableSet_setOfPred.mp (measurableSet_lt (hs i) (hs (i+1)))
    · exact measurableSet_setOfPred.mp (measurableSet_eq_fun (hv (i+1)) (by unfold boxHi; split_ifs <;> fun_prop))
    · exact measurableSet_setOfPred.mp (measurableSet_lt (hs (i+1)) (hs i))
    · exact measurableSet_setOfPred.mp (measurableSet_eq_fun (hv (i+1)) (by unfold boxLo; split_ifs <;> fun_prop))
  · have hg := hX.1.2
    obtain ⟨B, v, h1, -, h2⟩ := InBox.string h (hO hX) hn (hε X)
    obtain ⟨B', v', h1', -, h2'⟩ := InBox.string h' (hO hX) hn (hε X)
    have h3 := (string_unique h1 h1' hg hn (hε0 X)).1
    funext i
    rcases le_or_gt i (n+1) with hi | hi
    · exact (h2 i hi).symm.trans ((congrFun h3 _).trans (h2' i hi))
    · have a := h.1 i
      have b := h'.1 i
      simp only [boxLo, boxHi, show i ≠ 0 by omega, show ¬ i ≤ n by omega, ite_false] at a b
      rw [le_antisymm a.2 a.1, le_antisymm b.2 b.1]

/-- The slope from its values on the cells. -/
def cellSum (n : ℕ) (y s : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (Ico (y i) (y (i+1))).indicator (fun _ => s i) x

theorem stepFn_cells {y V : ℕ → ℝ} (hy : StrictMono y) (x : ℝ) :
    stepFn (cells y (n+1)) (cellFn y V) x = cellSum n y (cellSlope y V) x := by
  classical
  unfold stepFn cells cellSum
  rw [Finset.sum_image fun i _ j _ h => hy.injective (Prod.ext_iff.mp h).1]
  simp only [cellFn_eq hy]

section
variable {y s : (Fin n → ℝ) → ℕ → ℝ} (hy : ∀ i, Measurable fun X => y X i)
  (hs : ∀ i, Measurable fun X => s X i)
include hy hs

omit hs in
theorem indicator_joint {c : (Fin n → ℝ) → ℝ} (hc : Measurable c) (j k : ℕ) :
    Measurable fun p : (Fin n → ℝ) × ℝ => (Ico (y p.1 j) (y p.1 k)).indicator (fun _ => c p.1) p.2 := by
  classical
  simp only [indicator_apply, mem_Ico]
  refine Measurable.ite ?_ (hc.comp measurable_fst) measurable_const
  exact (measurableSet_le ((hy j).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((hy k).comp measurable_fst))

theorem cellSum_measurable : Measurable fun p : (Fin n → ℝ) × ℝ => cellSum n (y p.1) (s p.1) p.2 :=
  Finset.measurable_fun_sum _ fun i _ => indicator_joint hy (hs i) i (i+1)

omit hy in
theorem block_measurable (j k : ℕ) : Measurable fun X => Block n (s X) j k := by
  have h (i j : ℕ) : Measurable fun X => s X i = s X j :=
    measurableSet_setOfPred.mp (measurableSet_eq_fun (hs i) (hs j))
  exact .and (.forall fun i => .imp measurable_const (.imp measurable_const (h i j)))
    (.and (.or measurable_const (h _ _).not) (.or measurable_const (h _ _).not))

theorem blockHeight_measurable (j k : ℕ) : Measurable fun X => blockHeight X (y X) (s X) j k := by
  classical
  have hm (a : Fin n) (j k : ℕ) : Measurable fun X : Fin n → ℝ => X a ∈ Icc (y X j) (y X k) :=
    measurableSet_setOfPred.mp ((measurableSet_le (hy j) (measurable_pi_apply a)).inter
      (measurableSet_le (measurable_pi_apply a) (hy k)))
  unfold blockHeight
  refine Measurable.div ((Finset.measurable_fun_sum _ fun a _ => Measurable.ite
    (measurableSet_setOfPred.mpr (.and (hm a j k) (.forall fun j' => .forall fun k' => .imp
      (.and measurable_const (.and measurable_const (block_measurable hs j' k')))
      (.imp (hm a j' k') ?_)))) measurable_const measurable_const).div_const _) ((hy k).sub (hy j))
  exact measurableSet_setOfPred.mp (measurableSet_le (hs j') (hs j))

theorem blockSum_measurable :
    Measurable fun p : (Fin n → ℝ) × ℝ => blockSum p.1 (y p.1) (s p.1) p.2 := by
  classical
  unfold blockSum
  refine Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ =>
    Measurable.ite ?_ (indicator_joint hy (blockHeight_measurable hy hs j k) j k) measurable_const
  exact measurableSet_setOfPred.mpr
    (.and measurable_const ((block_measurable hs j k).comp measurable_fst))
end

/-- **The slope and the histogram are measurable in (X, x).** The radius may depend on the sample. -/
theorem measurable_rule {r : (Fin n → ℝ) → ℝ} (hn : 0 < n) (hr : Measurable r)
    (hε : ∀ X, 1/n ≤ 2*r X) : ∃ s H : (Fin n → ℝ) → ℝ → ℝ,
    Measurable (fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) ∧
    Measurable (fun p : (Fin n → ℝ) × ℝ => H p.1 p.2) ∧
    ∀ X, Good X → ∀ B v, IsString X (r X) B v →
      (∀ x, stepFn B v x = s X x) ∧ ∀ x, tautHist X B v x = H X x := by
  classical
  have hε0 (X) : 0 ≤ r X := by have : 0 ≤ 1/(n:ℝ) := by positivity
                               linarith [hε X]
  choose V hVm hV using exists_values hn hr hε
  let y (π : Equiv.Perm (Fin n)) (X : Fin n → ℝ) : ℕ → ℝ := knot X π
  let σ (π : Equiv.Perm (Fin n)) (X : Fin n → ℝ) : ℕ → ℝ := cellSlope (y π X) (V π X)
  have hy (π i) : Measurable fun X => y π X i := knot_measurable π i
  have hσ (π i) : Measurable fun X => σ π X i := by
    have h (i : ℕ) : Measurable fun X => V π X i := (measurable_pi_apply i).comp (hVm π)
    exact ((h (i+1)).sub (h i)).div ((hy π (i+1)).sub (hy π i))
  have glue (F : Equiv.Perm (Fin n) → (Fin n → ℝ) → ℝ → ℝ)
      (hF : ∀ π, Measurable fun p : (Fin n → ℝ) × ℝ => F π p.1 p.2) :
      Measurable (fun p : (Fin n → ℝ) × ℝ => ∑ π, if p.1 ∈ orderCell π then F π p.1 p.2 else 0) ∧
      ∀ X, Good X → ∀ x, (∑ π, if X ∈ orderCell π then F π X x else 0) = F (Tuple.sort X) X x := by
    refine ⟨Finset.measurable_fun_sum _ fun π _ => Measurable.ite
      (measurable_fst (orderCell_measurable π)) (hF π) measurable_const, fun X hX x => ?_⟩
    rw [Finset.sum_eq_single (Tuple.sort X)]
    · exact ite_eq_left ⟨hX, rfl⟩
    · exact fun π _ hne => ite_eq_right fun h => hne h.2.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨m1, g1⟩ := glue (fun π X x => cellSum n (y π X) (σ π X) x) fun π =>
    cellSum_measurable (hy π) (hσ π)
  obtain ⟨m2, g2⟩ := glue (fun π X x => blockSum X (y π X) (σ π X) x) fun π =>
    blockSum_measurable (hy π) (hσ π)
  refine ⟨fun X x => ∑ π, if X ∈ orderCell π then cellSum n (y π X) (σ π X) x else 0,
    fun X x => ∑ π, if X ∈ orderCell π then blockSum X (y π X) (σ π X) x else 0, m1, m2,
    fun X hX B v h => ?_⟩
  have hO := order_sort hX.1 hX.2
  obtain ⟨B', v', h', h1, -⟩ := (hV _ X ⟨hX, rfl⟩).string hO hn (hε X)
  obtain ⟨-, rfl, h2⟩ := string_unique h h' hX.2 hn (hε0 X)
  have h3 (x) : stepFn B v x = cellSum n (y (Tuple.sort X) X) (σ (Tuple.sort X) X) x := by
    rw [← stepFn_cells hO.mono, ← h1]
    exact Finset.sum_congr rfl fun e he => by rw [h2 e he]
  refine ⟨fun x => (h3 x).trans (g1 X hX x).symm, fun x => ?_⟩
  refine (hO.hist_eq h hX.2 hn (hε0 X) (s := σ (Tuple.sort X) X) (fun i hi => ?_) x).trans (g2 X hX x).symm
  rw [h3, ← stepFn_cells hO.mono, stepFn_eq (cells_partition hO.mono hO.zero hO.one) _
    (mem_cells.mpr ⟨i, by omega, rfl⟩) ⟨le_rfl, hO.mono (Nat.lt_succ_self i)⟩, cellFn_eq hO.mono]

end OracleCount.TautString

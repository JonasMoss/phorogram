module

public import GeneralPilot.Rule
import Mathlib.Tactic

/-! Finite-state selection on a deterministic pool of intervals.
Admissibility and scores can both depend on the counts. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic
open GeneralPilot

variable {n : ℕ} {D : Bins}

/-- Exact empirical masses, including zero, on the entire pool. -/
def table (D : Bins) (X : Fin n → ℝ) (e : D) := sampleMass X e.val.1 e.val.2

theorem table_finite (D : Bins) (n : ℕ) :
    (range (table (n := n) D)).Finite := by
  classical
  let encode (k : D → Fin (n+1)) := fun e => ((k e).val : ℝ) / n
  refine (finite_range encode).subset ?_
  rintro _ ⟨X,rfl⟩
  let I (e : D) := Finset.univ.filter fun i => X i ∈ Ico e.val.1 e.val.2
  have hi (e : D) : (I e).card ≤ n := by
    simpa using (Finset.card_le_univ (I e))
  refine ⟨fun e => ⟨(I e).card,Nat.lt_succ_of_le (hi e)⟩, ?_⟩
  funext e
  exact (sampleMass_card X e.val.1 e.val.2).symm

theorem table_measurable (D : Bins) (n : ℕ) : Measurable (table (n := n) D) :=
  Measurable.of_eval fun e => measurable_sampleMass n e.val.1 e.val.2

def Reads (D : Bins) {α : Type*} (g : (Fin n → ℝ) → α) : Prop :=
  ∀ X Y, table D X = table D Y → g X = g Y

theorem Reads.finite {α : Type*} {g : (Fin n → ℝ) → α} (hg : Reads D g) :
    (range g).Finite := by
  classical
  have : Finite (range (table (n := n) D)) := (table_finite D n).to_subtype
  refine (finite_range fun z : range (table (n := n) D) => g (Classical.choose z.2)).subset ?_
  rintro _ ⟨X,rfl⟩
  exact ⟨⟨_,X,rfl⟩,hg _ X (Classical.choose_spec (show table D X ∈ range (table (n := n) D)
    from ⟨X,rfl⟩))⟩

theorem Reads.level {α : Type*} {g : (Fin n → ℝ) → α} (hg : Reads D g) (a : α) :
    MeasurableSet {X | g X = a} := by
  have h : {X | g X = a} = table D ⁻¹' (table D '' {X | g X = a}) := by
    ext X
    constructor
    · exact fun hx => ⟨X,hx,rfl⟩
    · rintro ⟨Y,hy,he⟩
      exact (hg Y X he).symm.trans hy
  rw [h]
  exact (table_measurable D n) ((table_finite D n).subset (image_subset_range _ _)).measurableSet

theorem Reads.integrable {g : (Fin n → ℝ) → ℝ} (hg : Reads D g)
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] : Integrable g μ := by
  classical
  have he : g = fun X => ∑ a ∈ hg.finite.toFinset, {Y | g Y = a}.indicator (fun _ => a) X := by
    funext X
    rw [Finset.sum_eq_single (g X)]
    · simp
    · intro b _ hb
      exact indicator_of_notMem (fun h : g X = b => hb h.symm) _
    · simp
  rw [he]
  exact integrable_finsetSum _ fun a _ => (integrable_const _).indicator (hg.level a)

theorem same_hist {X Y : Fin n → ℝ} (he : table D X = table D Y)
    {B : Bins} (hb : B ⊆ D) : histogram X B = histogram Y B := by
  funext x
  refine Finset.sum_congr rfl fun e h => ?_
  have hm : sampleMass X e.1 e.2 = sampleMass Y e.1 e.2 := congrFun he ⟨e,hb h⟩
  simp only [sampleHeight, hm]

theorem Reads.loss {B : (Fin n → ℝ) → Bins} (hb : Reads D B) (hs : ∀ X, B X ⊆ D)
    (f : ℝ → ℝ) : Reads D (fun X => histLoss f X (B X)) := by
  intro X Y he
  dsimp only [histLoss]
  rw [hb X Y he,same_hist he (hs Y)]

/-- Choose from an arbitrary nonempty menu, including a singleton fallback.
Using the same choice function on equal inputs fixes all ties. -/
theorem select_menu (D : Bins) (S : (Fin n → ℝ) → Finset Bins)
    (hs : Reads D S) (hne : ∀ X, (S X).Nonempty)
    (score : (Fin n → ℝ) → Bins → ℝ) (hscore : ∀ X Y, table D X = table D Y →
      ∀ B ∈ S X, score X B = score Y B) :
    ∃ B : (Fin n → ℝ) → Bins, Reads D B ∧ CountableRule B ∧
      ∀ X, B X ∈ S X ∧ ∀ C ∈ S X, score X (B X) ≤ score X C := by
  classical
  let P (X : Fin n → ℝ) (B : Bins) := B ∈ S X ∧ ∀ C ∈ S X, score X B ≤ score X C
  have hex (X) : ∃ B, P X B := Finset.exists_min_image (S X) (score X) (hne X)
  let B (X) := Classical.choose (hex X)
  have hb : Reads D B := by
    intro X Y he
    have eq : P X = P Y := by
      funext b
      unfold P
      by_cases h : b ∈ S X
      · rw [← hs X Y he, hscore X Y he b h]
        exact congrArg (fun p => b ∈ S X ∧ p) (by
          apply propext
          exact forall_congr' fun c => forall_congr' fun hc => by rw [hscore X Y he c hc])
      · simp [← hs X Y he,h]
    unfold B
    have aux (p q : Bins → Prop) (hp : ∃ b, p b) (hq : ∃ b, q b) (e : p = q) :
        Classical.choose hp = Classical.choose hq := by subst q; rfl
    exact aux _ _ (hex X) (hex Y) eq
  exact ⟨B,hb,⟨hb.finite.countable,hb.level⟩,fun X => Classical.choose_spec (hex X)⟩

end OracleCount.Intrinsic

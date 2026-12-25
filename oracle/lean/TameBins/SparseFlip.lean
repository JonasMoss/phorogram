module

public import TameBins.SparseInterface
public import TameBins.NearBasic
import Mathlib.Tactic

/-!
# Reflection of near best fits

The map `x ↦ -x` takes a bin [l,r) to (-r,-l], which is not half-open on the right. So all knots are
moved by one small number as well: `k ↦ min (-k + η) (-m)`, where `m ∈ D` lies below all
observations and not above any knot. Then the bins contain the same observations, and the loss
grows as little as we like. This is Lemma S2' of `oracle/notes/sparse-lean.md`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Step
open OracleCount (Bins LineFit binValue sampleMass sampleMass_card prim)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {C P : Bins} {κ τ m η l r : ℝ}

/-- The new place of a knot. -/
def move (m η k : ℝ) : ℝ := min (-k + η) (-m)

/-- The new bin. -/
def turn (m η : ℝ) (e : ℝ × ℝ) : ℝ × ℝ := (move m η e.2, move m η e.1)

theorem move_mem (hD : D.OrdConnected) (hm : m ∈ D) (hη : 0 < η) {k : ℝ} (hk : k ∈ D)
    (hmk : m ≤ k) : -move m η k ∈ D := by
  refine hD.out hm hk ⟨?_, ?_⟩
  · linarith [min_le_right (-k + η) (-m), show move m η k = min (-k + η) (-m) from rfl]
  · have : -k ≤ move m η k := le_min (by linarith) (by linarith)
    linarith

theorem move_lt (hη : 0 < η) (hm : m ≤ l) (h : η < r - l) : move m η r < move m η l :=
  (min_le_left _ _).trans_lt (lt_of_lt_of_le (by linarith : -r + η < -l)
    (le_min (by linarith) (by linarith)))

theorem lt_move {x k : ℝ} (hη : 0 < η) (hx : m < x) (h : x < k → η < k - x) :
    -x < move m η k ↔ k ≤ x := by
  refine ⟨fun h1 => ?_, fun h1 => lt_min (by linarith) (by linarith)⟩
  by_contra! h2
  linarith [h h2, h1.trans_le (min_le_left _ _)]

theorem mass_eq {X' : Fin n → ℝ} {a b : ℝ} (h : ∀ i, X i ∈ Ico l r ↔ X' i ∈ Ico a b) :
    sampleMass X' a b = sampleMass X l r := by
  rw [sampleMass_card, sampleMass_card]
  simp only [h]

theorem value_eq {f : ℝ → ℝ} (hf : Integrable f) {X : Fin n → ℝ} (h : l ≤ r) :
    binValue f X l r =
      (sampleMass X l r ^ 2 - 2 * sampleMass X l r * (prim f r - prim f l)) / (r - l) := by
  rw [binValue, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h, prim_diff hf]

theorem prim_neg (hf : Integrable f) (l r : ℝ) :
    prim (fun x => f (-x)) (-l) - prim (fun x => f (-x)) (-r) = prim f r - prim f l := by
  rw [prim_diff hf.comp_neg, prim_diff hf, intervalIntegral.integral_comp_neg, neg_neg, neg_neg]

/-- The loss of the new bins converges to the old one. -/
theorem tendsto_loss (hf : Integrable f) (X : Fin n → ℝ) (C : Bins)
    (hC : ∀ e ∈ C, m ≤ e.1 ∧ e.1 < e.2) :
    Tendsto (fun η => ∑ e ∈ C, (sampleMass X e.1 e.2 ^ 2 - 2 * sampleMass X e.1 e.2 *
        (prim (fun x => f (-x)) (move m η e.1) - prim (fun x => f (-x)) (move m η e.2))) /
          (move m η e.1 - move m η e.2)) (𝓝[>] 0) (𝓝 (∑ e ∈ C, binValue f X e.1 e.2)) := by
  refine tendsto_finsetSum _ fun e he => ?_
  obtain ⟨h1, h2⟩ := hC e he
  have hm (k : ℝ) (hk : m ≤ k) : Tendsto (fun η => move m η k) (𝓝[>] 0) (𝓝 (-k)) := by
    have h : Continuous fun η => move m η k := by unfold move; fun_prop
    have h3 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [move, add_zero, min_eq_left (neg_le_neg hk)] at h3
  have hp : Continuous (prim fun x => f (-x)) :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.comp_neg.intervalIntegrable) 0
  have g1 := hm e.1 h1
  have g2 := hm e.2 (h1.trans h2.le)
  rw [value_eq hf h2.le, ← prim_neg hf, show e.2 - e.1 = -e.1 - -e.2 by ring]
  exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul (((hp.tendsto _).comp g1).sub
    ((hp.tendsto _).comp g2)))).div (g1.sub g2) (by linarith)

/-- Finitely many positive numbers are larger than `η`. -/
theorem small_eta {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i ∈ s, 0 < g i → η < g i := by
  rw [Finset.eventually_all]
  intro i _
  by_cases h : 0 < g i
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with η hη _ using hη
  · exact .of_forall fun _ h' => (h h').elim

/-- **Lemma S2'.** A reflected fit, with the same observations in the bins. -/
theorem flip_fit (hf : Integrable f) (hD : D.OrdConnected) (hX : ∀ i, ∃ a ∈ D, a < X i)
    (hC : FitD D X C) (hκ : 0 < κ) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, InjOn g C ∧ (∀ e ∈ C, ∀ i, X i ∈ Ico e.1 e.2 ↔
        -X i ∈ Ico (g e).1 (g e).2) ∧
      FitD {x | -x ∈ D} (fun i => -X i) (C.image g) ∧
      ∑ e ∈ C.image g, binValue (fun x => f (-x)) (fun i => -X i) e.1 e.2 ≤
        ∑ e ∈ C, binValue f X e.1 e.2 + κ := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨id, by simp, by simp, ⟨⟨by simp, by simp, fun k => ?_⟩, by simp⟩, by simp [hκ.le]⟩
    obtain ⟨e, he, -⟩ := hC.1.covers k
    simp at he
  choose a ha1 ha2 using hX
  obtain ⟨m, hmD, hm1, hm2⟩ : ∃ m ∈ D, (∀ e ∈ C, m ≤ e.1) ∧ ∀ i, m < X i := by
    have hA : (C.image Prod.fst ∪ Finset.univ.image a).Nonempty :=
      (hne.image _).mono Finset.subset_union_left
    refine ⟨Finset.min' _ hA, ?_, fun e he => Finset.min'_le _ _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ he)), fun i => (Finset.min'_le _ _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans_lt (ha2 i)⟩
    · rcases Finset.mem_union.1 (Finset.min'_mem _ hA) with h | h
      · obtain ⟨e, he, h⟩ := Finset.mem_image.1 h
        rw [← h]; exact (hC.2 e he).1
      · obtain ⟨i, -, h⟩ := Finset.mem_image.1 h
        rw [← h]; exact ha1 i
  have hp : ∀ e ∈ C, m ≤ e.1 ∧ e.1 < e.2 := fun e he => ⟨hm1 e he, hC.1.proper e he⟩
  obtain ⟨η, hη, e1, e2, e3, e4⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((small_eta C fun e => e.2 - e.1).and ((small_eta (C ×ˢ Finset.univ)
      fun q : (ℝ × ℝ) × Fin n => q.1.1 - X q.2).and ((small_eta (C ×ˢ Finset.univ)
        fun q : (ℝ × ℝ) × Fin n => q.1.2 - X q.2).and
          ((tendsto_loss hf X C hp).eventually_lt_const (lt_add_of_pos_right _ hκ)))))).exists
  have hη : 0 < η := hη
  have hanti {k k' : ℝ} (hk : m ≤ k) (h : k ≤ k') : move m η k' ≤ move m η k :=
    min_le_min (by linarith) le_rfl
  have hlt {e} (he : e ∈ C) : (turn m η e).1 < (turn m η e).2 :=
    move_lt hη (hp e he).1 (e1 e he (sub_pos.2 (hp e he).2))
  have hsep {e d} (he : e ∈ C) (hd : d ∈ C) (h : e ≠ d) :
      (turn m η e).2 ≤ (turn m η d).1 ∨ (turn m η d).2 ≤ (turn m η e).1 := by
    rcases (hC.1.sep e he d hd).resolve_left h with h | h
    · exact .inr (hanti ((hp e he).1.trans (hp e he).2.le) h)
    · exact .inl (hanti ((hp d hd).1.trans (hp d hd).2.le) h)
  have hinj : InjOn (turn m η) C := by
    intro e he d hd h
    by_contra hne
    have h1 := hlt he
    have h2 := hlt hd
    rcases hsep he hd hne with h3 | h3 <;> rw [h] at h3 h1 <;> linarith
  have hobs : ∀ e ∈ C, ∀ i, X i ∈ Ico e.1 e.2 ↔ -X i ∈ Ico (turn m η e).1 (turn m η e).2 := by
    intro e he i
    have h1 := lt_move (k := e.1) hη (hm2 i) fun h => e2 (e, i) (by simp [he]) (sub_pos.2 h)
    have h2 := lt_move (k := e.2) hη (hm2 i) fun h => e3 (e, i) (by simp [he]) (sub_pos.2 h)
    rw [turn, mem_Ico, mem_Ico, h1, ← not_lt (b := move m η e.2), h2, not_le, and_comm]
  refine ⟨turn m η, hinj, hobs, ⟨⟨?_, ?_, fun k => ?_⟩, ?_⟩, ?_⟩
  · exact Finset.forall_mem_image.2 fun e he => hlt he
  · refine Finset.forall_mem_image.2 fun e he => Finset.forall_mem_image.2 fun d hd => ?_
    by_cases h : e = d
    · exact .inl (by rw [h])
    · exact .inr (hsep he hd h)
  · obtain ⟨e, he, hk⟩ := hC.1.covers k
    exact ⟨_, Finset.mem_image_of_mem _ he, (hobs e he k).1 hk⟩
  · exact Finset.forall_mem_image.2 fun e he =>
      ⟨move_mem hD hmD hη (hC.2 e he).2 ((hp e he).1.trans (hp e he).2.le),
        move_mem hD hmD hη (hC.2 e he).1 (hp e he).1⟩
  · rw [Finset.sum_image hinj]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun e he => ?_) e4.le
    rw [value_eq hf.comp_neg (hlt he).le, mass_eq (hobs e he)]
    rfl

/-- **S2.** A near best fit gives a near best fit of the reflected sample. -/
theorem flip_near (hf : Integrable f) (hD : D.OrdConnected) (hX : ∀ i, ∃ a ∈ D, a < X i)
    (hX' : ∀ i, ∃ b ∈ D, X i < b) (hτ : 0 < τ) (hP : NearD D f X τ P) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, InjOn g P ∧ (∀ e ∈ P, ∀ i, X i ∈ Ico e.1 e.2 ↔
        -X i ∈ Ico (g e).1 (g e).2) ∧
      NearD {x | -x ∈ D} (fun x => f (-x)) (fun i => -X i) (2 * τ) (P.image g) := by
  obtain ⟨g, h1, h2, h3, h4⟩ := flip_fit hf hD hX hP.1 (half_pos hτ)
  refine ⟨g, h1, h2, h3, fun C hC => ?_⟩
  have hD' : {x | -x ∈ D}.OrdConnected := ⟨fun x hx y hy z hz =>
    hD.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  obtain ⟨g', -, -, h5, h6⟩ := flip_fit (X := fun i => -X i) (f := fun x => f (-x)) hf.comp_neg hD'
    (fun i => by
      obtain ⟨b, hb, h⟩ := hX' i
      exact ⟨-b, by simpa using hb, neg_lt_neg h⟩) hC (half_pos hτ)
  simp only [mem_ofPred_eq, neg_neg, ofPred_mem_eq] at h5 h6
  linarith [hP.2 _ h5]

end TameBins.Sparse.Step

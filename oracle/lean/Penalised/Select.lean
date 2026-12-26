module
public import Penalised.Comparison
import Mathlib.Tactic

/-! A measurable choice from a countable score-dense family. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {B : Bins} {w δ price : ℝ}

/-- Countably valued, with a measurable index. This avoids any assumption on the
measurable structure of the space of all variable-size partitions. -/
def Coded (fit : (Fin n → ℝ) → Bins) : Prop :=
  ∃ (grid : ℕ → Bins) (index : (Fin n → ℝ) → ℕ), Measurable index ∧
    ∀ X, fit X = grid (index X)

theorem Coded.measurable {fit : (Fin n → ℝ) → Bins} (h : Coded fit)
    (F : (Fin n → ℝ) → Bins → ℝ)
    (hf : ∀ B, Measurable fun X => F X B) :
    Measurable fun X => F X (fit X) := by
  obtain ⟨grid, index, hi, h⟩ := h
  simp_rw [h]
  exact (measurable_from_prod_countable_left
    (f := fun p : (Fin n → ℝ) × ℕ => F p.1 (grid p.2)) fun i => hf (grid i)).comp
    (measurable_id.prodMk hi)

theorem select_near (score : (Fin n → ℝ) → Bins → ℝ)
    (hs : ∀ B, Measurable fun X => score X B)
    (hu : ∃ B, Valid w B)
    (hbound : ∀ X, ∃ M, ∀ B, Valid w B → score X B ≤ M)
    (hdense : ∃ s : Set Bins, s.Countable ∧ (∀ B ∈ s, Valid w B) ∧
      ∀ X B, Valid w B → ∀ t, t < score X B → ∃ C ∈ s, t < score X C)
    (hδ : 0 < δ) :
    ∃ fit, Coded fit ∧ ∀ X, NearMax w δ (score X) (fit X) := by
  classical
  obtain ⟨B₀,h₀⟩ := hu
  obtain ⟨s,hc,hv,hd⟩ := hdense
  obtain ⟨C,hC,-⟩ := hd 0 B₀ h₀ _ (sub_lt_self _ zero_lt_one)
  obtain ⟨grid,rfl⟩ := hc.exists_eq_range ⟨C,hC⟩
  have hgrid (i : ℕ) := hv (grid i) (mem_range_self i)
  let p (X : Fin n → ℝ) (i : ℕ) := ∀ j, score X (grid j) ≤ score X (grid i) + δ
  have hp (X) : ∃ i, p X i := by
    obtain ⟨M,hM⟩ := hbound X
    let V := range (fun i => score X (grid i))
    have hV : BddAbove V := ⟨M, by rintro _ ⟨i,rfl⟩; exact hM _ (hgrid i)⟩
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (s := V) (range_nonempty _)
      (sub_lt_self _ hδ)
    exact ⟨i, fun j => (le_csSup hV (mem_range_self j)).trans (sub_lt_iff_lt_add.mp hi).le⟩
  have hm (i) : MeasurableSet {X | p X i} := by
    unfold p
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hs _) ((hs _).add_const _)
  refine ⟨fun X => grid (Nat.find (hp X)), ⟨grid, _, measurable_find hp hm, fun _ => rfl⟩,
    fun X => ⟨hgrid _, fun B hB => ?_⟩⟩
  by_contra! hlt
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := hd X B hB _ hlt
  exact hj.not_ge (Nat.find_spec (hp X) j)

theorem measurable_lsScore (n : ℕ) (price : ℝ) (B : Bins) :
    Measurable fun X : Fin n → ℝ => lsScore X price B := by
  have hh (e : ℝ × ℝ) : Measurable fun X : Fin n → ℝ => sampleHeight X e.1 e.2 :=
    (measurable_sampleMass n _ _).div_const _
  unfold lsScore energy weight
  exact (measurable_const.mul (Finset.measurable_sum _ fun e _ =>
    measurable_const.mul ((hh e).pow_const (2 : ℕ)))).sub
    (measurable_const.mul (Finset.measurable_sum _ fun e _ =>
      (hh e).mul (measurable_const.sub (measurable_sampleMass n _ _))))

theorem lsScore_bound (hw : 0 < w) (hp : 0 ≤ price) (X : Fin n → ℝ) (h : Valid w B) :
    lsScore X price B ≤ n * (1/w) := by
  have hu := (unit_partition (G := 1) (by decide)).free
  have hs := (refines_unit h.1).sum_sampleMass hu h.1 (b := (0,1)) (by simp) X
  rw [children_unit h.1] at hs
  refine (sub_le_self _ (mul_nonneg hp (weight_bounds h hw X).1)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    energy X B ≤ ∑ e ∈ B, sampleMass X e.1 e.2 * (1/w) := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [sq, ← mul_assoc, height_mass X (h.1.proper e he).2.1]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (mass_bounds X e.1 e.2).2 (hw.le.trans (h.2 e he))).trans
          (div_le_div_of_nonneg_left zero_le_one hw (h.2 e he)))
        (mass_bounds X _ _).1
    _ ≤ 1/w := by
      rw [← Finset.sum_mul, hs]
      exact mul_le_of_le_one_left (by positivity) (mass_bounds X _ _).2

end OracleCount.Penalised

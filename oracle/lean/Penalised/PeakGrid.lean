module
public import Penalised.Template
import Mathlib.Tactic

/-! Construct a sharp peak by passing to the limit from a grid of
deterministic candidate times. The cone need only hold outside a hole. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def Punctured (M ε r δ : ℝ) (b : Block) (τ : Clock) : Prop :=
  |(τ:ℝ)-6| ≤ r ∧
  (∀ x : Clock, |b x / M - tent 6 x| ≤ ε) ∧
  ∀ x : Clock, |(x:ℝ)-6| ≤ r →
    |(τ:ℝ)-x| ≤ δ ∨ |(τ:ℝ)-x|/2 ≤ b τ / M - b x / M

theorem punctured_closed (M ε r δ : ℝ) :
    IsClosed {z : Block × Clock | Punctured M ε r δ z.1 z.2} := by
  unfold Punctured
  simp only [ofPred_and,ofPred_forall,ofPred_or]
  exact (isClosed_le (by fun_prop) continuous_const).inter (IsClosed.inter
    (isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const)
    (isClosed_iInter fun x => isClosed_iInter fun _ =>
      (isClosed_le (by fun_prop) continuous_const).union
        (isClosed_le (by fun_prop) (by fun_prop))))

theorem punctured_unique {M ε r δ : ℝ} {b : Block} {x y : Clock}
    (hx : Punctured M ε r δ b x) (hy : Punctured M ε r δ b y) :
    |(x:ℝ)-y| ≤ δ ∨ x = y := by
  rcases hx.2.2 y hy.1 with h|h
  · exact .inl h
  have h' := hy.2.2 x hx.1
  rw [abs_sub_comm] at h'
  rcases h' with h'|h'
  · exact .inl h'
  exact .inr (Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))))

variable {M ε r : ℝ} {δ : ℕ → ℝ}

theorem peak_of_punctured (hd : Antitone δ) (hz : Tendsto δ atTop (𝓝 0))
    {b : Block} (h : ∀ n, ∃ τ, Punctured M ε r (δ n) b τ) : b ∈ peakEvent M ε r := by
  let T := fun n => {τ | Punctured M ε r (δ n) b τ}
  have hc (n) : IsClosed (T n) :=
    (punctured_closed M ε r (δ n)).preimage (continuous_const.prodMk continuous_id)
  have ha : Antitone T := by
    intro i j hij τ ht
    exact ⟨ht.1,ht.2.1,fun x hx => (ht.2.2 x hx).imp_left (fun h' => h'.trans (hd hij))⟩
  obtain ⟨τ,hτ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n => ha (Nat.le_succ n)) h (hc 0).isCompact hc
  have ht := mem_iInter.mp hτ
  refine ⟨τ,(ht 0).1,(ht 0).2.1,fun x hx => ?_⟩
  by_cases he : (τ:ℝ) = x
  · have : τ = x := Subtype.ext he
    subst x
    simp
  obtain ⟨n,hn⟩ := (hz.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr he))).exists
  exact ((ht n).2.2 x hx).resolve_left hn.not_ge

/-- Only the aggregate lower bound needs to be uniform over grid sizes. -/
theorem peak_grid_sum (hd : Antitone δ) (hz : Tendsto δ atTop (𝓝 0))
    (g : ∀ n : ℕ, Fin (n+1) → Clock)
    (hg : ∀ n, Pairwise (fun i j => δ n < |(g n i:ℝ)-g n j|))
    (hn : ∀ n, 0 ≤ δ n) {c : ℝ}
    (hb : ∀ n : ℕ, c ≤ ∑ i : Fin (n+1),
      wiener.real {W | Punctured M ε r (δ n) (block 0 W) (g n i)}) :
    c ≤ wiener.real (block 0 ⁻¹' peakEvent M ε r) := by
  let A := fun n => {W | ∃ τ, Punctured M ε r (δ n) (block 0 W) τ}
  have hA (n) : MeasurableSet (A n) := by
    have h := isClosedMap_fst_of_compactSpace _ (punctured_closed M ε r (δ n))
    convert (block_measurable 0) h.measurableSet using 1
    ext W
    simp [A]
  have ha : Antitone A := by
    rintro i j hij W ⟨τ,ht⟩
    exact ⟨τ,ht.1,ht.2.1,fun x hx => (ht.2.2 x hx).imp_left (fun h' => h'.trans (hd hij))⟩
  apply le_trans _ (measureReal_mono (μ := wiener) (s₁ := ⋂ n, A n)
    (s₂ := block 0 ⁻¹' peakEvent M ε r) (fun _ hw => peak_of_punctured hd hz (mem_iInter.mp hw)))
  rw [Measure.real,← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    ha.measure_iInter (fun i => (hA i).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  apply le_iInf
  intro n
  let E := fun i => {W | Punctured M ε r (δ n) (block 0 W) (g n i)}
  have hm (i) : MeasurableSet (E i) :=
    ((block_measurable 0).prodMk measurable_const) (punctured_closed M ε r (δ n)).measurableSet
  have hi : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply disjoint_left.mpr
    intro W hw hw'
    have hs : δ n < |(g n i:ℝ)-g n j| := hg n hij
    rcases punctured_unique hw hw' with h|h
    · exact hs.not_ge h
    · rw [h, sub_self,abs_zero] at hs
      exact hs.not_ge (hn n)
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  change c ≤ wiener.real (A n)
  apply le_trans _ (measureReal_mono (μ := wiener) (s₂ := A n) (s₁ := ⋃ i, E i) (iUnion_subset fun i _ h => ⟨g n i,h⟩))
  rw [measureReal_iUnion_fintype hi hm]
  exact hb n

/-- At n+1 separated deterministic times it suffices to lower bound each
candidate probability by c/(n+1). No conditioning on the maximiser. -/
theorem peak_grid (hd : Antitone δ) (hz : Tendsto δ atTop (𝓝 0))
    (g : ∀ n : ℕ, Fin (n+1) → Clock)
    (hg : ∀ n, Pairwise (fun i j => δ n < |(g n i:ℝ)-g n j|))
    (hn : ∀ n, 0 ≤ δ n) {c : ℝ}
    (hb : ∀ (n : ℕ) i, c / ((n:ℝ)+1) ≤
      wiener.real {W | Punctured M ε r (δ n) (block 0 W) (g n i)}) :
    c ≤ wiener.real (block 0 ⁻¹' peakEvent M ε r) := by
  apply peak_grid_sum hd hz g hg hn
  intro n
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb n i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one]
  exact le_of_eq (by field_simp)

end OracleCount.Penalised.Local

module
public import Penalised.FastSlopeSumFit
import Mathlib.Tactic

/-! Borel coding of arbitrary real cuts with fixed endpoints. Testing coverage at the left endpoint and at all right ends is sufficient. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumCode
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue SlopeSumCrude SlopeSumEnvelope SlopeSumSample SlopeSumFit OuterCode
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}
variable {k : ℕ} {u : ℝ}

private def meets (D : Bins) (x : ℝ) := ∃ a ∈ D, a.1 ≤ x ∧ x < a.2

private theorem piece_iff (ht : a < b) (D : Bins) :
    Piece a b D ↔
      (∀ e ∈ D, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b) ∧
      (∀ e ∈ D, ∀ d ∈ D, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1) ∧
      meets D a ∧ ∀ e ∈ D, b ≤ e.2 ∨ meets D e.2 := by
  constructor
  · intro h
    refine ⟨h.proper,h.sep,h.covers _ ⟨le_rfl,ht⟩,fun e he => ?_⟩
    rcases le_or_gt b e.2 with h₁|h₁
    · exact Or.inl h₁
    obtain ⟨hp,hq,_⟩ := h.proper _ he
    exact Or.inr (h.covers _ ⟨hp.trans hq.le,h₁⟩)
  rintro ⟨hp,hs,⟨e,he,he₀,_⟩,hr⟩
  refine ⟨hp,fun _ _ => ⟨trivial,trivial⟩,hs,?_⟩
  intro t ht
  let T := D.filter fun x => x.1 ≤ t
  have hn : T.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨he,he₀.trans ht.1⟩⟩
  obtain ⟨x,hx,hmax⟩ := T.exists_max_image Prod.snd hn
  obtain ⟨hd,hxt⟩ := Finset.mem_filter.mp hx
  refine ⟨x,hd,hxt,?_⟩
  by_contra! hu
  obtain ⟨y,hy,hyx,hxy⟩ := (hr x hd).resolve_left (hu.trans_lt ht.2).not_ge
  exact hxy.not_ge (hmax y (Finset.mem_filter.mpr ⟨hy,hyx.trans hu⟩))

private theorem meets_meas {x : Code → ℝ} (hx : Measurable x) :
    MeasurableSet {q : Code | meets (decode q) (x q)} :=
  exists_meas measurable_id fun _ ha =>
    (measurableSet_le ha.fst hx).inter (measurableSet_lt hx ha.snd)

theorem piece_meas (ht : a < b) :
    MeasurableSet {q : Code | Piece a b (decode q)} := by
  simp only [piece_iff ht]
  refine MeasurableSet.inter (forall_meas measurable_id ?_)
    (MeasurableSet.inter (forall_meas measurable_id ?_)
      (MeasurableSet.inter (meets_meas measurable_const) (forall_meas measurable_id ?_)))
  · intro e he
    exact (measurableSet_le measurable_const he.fst).inter
      ((measurableSet_lt he.fst he.snd).inter (measurableSet_le he.snd measurable_const))
  · intro e he
    exact forall_meas measurable_id fun _ hd => (measurableSet_eq_fun he hd).union
      ((measurableSet_le he.snd hd.fst).union (measurableSet_le hd.snd he.fst))
  · intro e he
    exact (measurableSet_le measurable_const he.snd).union (meets_meas he.snd)

theorem regular_meas (ht : 0 < tileWidth h L) (f : ℝ → ℝ) (α γ p v x : ℝ) :
    MeasurableSet {q : Code | Regular f α γ h L p v x (decode q)} := by
  refine MeasurableSet.inter (piece_meas (lt_add_of_pos_right _ ht)) (forall_meas measurable_id ?_)
  exact fun _ he => (measurableSet_le measurable_const (he.snd.sub he.fst)).inter
    (measurableSet_le (he.snd.sub he.fst) measurable_const)

end OracleCount.Penalised.Extreme.Fast.SlopeSumCode

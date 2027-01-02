module

public import GridCounts.ConeBrownian
public import GridCounts.ConeTrialMeas
import Mathlib.Tactic

/-! # Independent spike tests on Brownian blocks

For oracle/notes/ratio-one-general.md, §3, Lemma 1, rate. The full spike
test on a countable local grid is measurable in the increment path of
its block. Nonoverlapping blocks can therefore be tested independently.
-/

open Set MeasureTheory ProbabilityTheory OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {S : Set ℝ} {Y : Ω → ℝ → ℝ}

/-- A site in the grid passes all the spike tests, including the guards. -/
def hit (S : Set ℝ) (Y : ℝ → ℝ) : Prop := ∃ t, ReferenceSpike S Y t

mk_iff_of_inductive_prop OracleCount.GridCone.ReferenceSpike OracleCount.GridCone.referenceSpike_iff

theorem referenceSpike_meas (hs : S.Countable) (hy : ∀ z, Measurable (fun ω => Y ω z))
    (t : ℝ) : MeasurableSet {ω | ReferenceSpike S (Y ω) t} := by
  simp only [referenceSpike_iff, ofPred_and, ofPred_forall]
  refine .inter (spikeShape_meas hs hy) (.inter ?_ ?_)
  · exact .biInter hs fun z _ => .iInter fun _ =>
      measurableSet_le ((hy t).add measurable_const) (hy z)
  · exact .biInter hs fun r _ => .iInter fun _ => .biInter hs fun z _ =>
      measurableSet_le (continuous_abs.measurable.comp ((hy z).sub (hy r))) measurable_const

theorem hit_meas (hs : S.Countable) (hy : ∀ z, Measurable (fun ω => Y ω z)) :
    MeasurableSet {ω | hit S (Y ω)} := by
  have he : {ω | hit S (Y ω)} = ⋃ t ∈ S, {ω | ReferenceSpike S (Y ω) t} := by
    ext ω
    exact ⟨fun ⟨t,ht⟩ => mem_iUnion₂.mpr ⟨t,ht.site,ht⟩,
      fun h => (mem_iUnion₂.mp h).imp fun _ h' => h'.2⟩
  rw [he]
  exact .biUnion hs fun t _ => referenceSpike_meas hs hy t

/-- Convert a unit-time increment path into local coordinates, subtracting
the value at zero to remove dependence on the origin of the block. -/
def blockPath (A B : ℝ) (f : C(unitInterval, ℝ)) (z : ℝ) : ℝ :=
  f (clamped ((z-A)/(B-A))) - f (clamped ((-A)/(B-A)))

def blockHit (S : Set ℝ) (A B : ℝ) : Set C(unitInterval, ℝ) :=
  {f | hit S (blockPath A B f)}

theorem blockHit_meas (hs : S.Countable) (A B : ℝ) : MeasurableSet (blockHit S A B) :=
  hit_meas hs (fun _ => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))

/-- On the whole window the reconstructed increment path agrees almost
surely with the Brownian path relative to the chosen origin. -/
theorem blockPath_ae (h : IsBrownianReal W P) {A B b : ℝ} (ha : A < 0) (hb : 0 < B) :
    ∀ᵐ ω ∂P, EqOn (blockPath A B (windowMk h (b+A) (B-A) ω))
      (fun z => W (b+z).toNNReal ω - W b.toNNReal ω) (Icc A B) := by
  have hd := sub_pos.mpr (ha.trans hb)
  filter_upwards [windowMk_ae h (b+A) (B-A)] with ω hw
  have time (z : ℝ) (hz : z ∈ Icc A B) :
      b+A+(B-A)*(clamped ((z-A)/(B-A))).val = b+z := by
    have ht : (z-A)/(B-A) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hz.1) hd.le, (div_le_one hd).mpr (sub_le_sub_right hz.2 A)⟩
    rw [clamped, projIcc_of_mem _ ht]
    dsimp
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  have h0 := time 0 ⟨ha.le,hb.le⟩
  rw [zero_sub,add_zero] at h0
  intro z hz
  simp only [blockPath, hw, time z hz, h0, sub_sub_sub_cancel_right]

/-- The test on the continuous window agrees almost surely with the test
on the Brownian increments from the chosen origin. -/
theorem blockHit_ae (h : IsBrownianReal W P) {A B b : ℝ} (ha : A < 0) (hb : 0 < B)
    {S : Set ℝ} (hs : S ⊆ Icc A B) :
    ∀ᵐ ω ∂P, windowMk h (b+A) (B-A) ω ∈ blockHit S A B ↔
      hit S (fun z => W (b+z).toNNReal ω - W b.toNNReal ω) := by
  filter_upwards [blockPath_ae h (b := b) ha hb] with ω hw
  have he := hw.mono hs
  exact exists_congr fun _ => ⟨fun ht => ht.congr he, fun ht => ht.congr he.symm⟩

/-- The failures are independent even if adjacent blocks share an endpoint. -/
theorem independent_blocks (h : IsBrownianReal W P) {r : ℕ} {b : Fin r → ℝ}
    {A B : ℝ} {S : Fin r → Set ℝ} (hs : ∀ i, (S i).Countable) (hab : A < B)
    (hd : ∀ i j, i ≠ j → b i+B ≤ b j+A ∨ b j+B ≤ b i+A) :
    iIndepSet (fun i => (windowMk h (b i+A) (B-A) ⁻¹' blockHit (S i) A B)ᶜ) P := by
  have hi := windowMk_indep h (a := fun i => b i+A) (d := fun _ => B-A)
    (fun _ => (sub_pos.mpr hab).le) (by
      intro i j hij
      simpa only [add_assoc, add_sub_cancel] using hd i j hij)
  refine (iIndepSet_iff_meas_biInter (fun i =>
    ((blockHit_meas (hs i) A B).preimage (windowMk_meas h (b i+A) (B-A))).compl)).mpr ?_
  exact fun s => hi.measure_inter_preimage_eq_mul s (sets := fun i => (blockHit (S i) A B)ᶜ)
    (fun i _ => (blockHit_meas (hs i) A B).compl)

end OracleCount.GridCone

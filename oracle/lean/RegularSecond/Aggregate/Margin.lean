module

public import RegularSecond.Aggregate.Stability
public import RegularSecond.Spline.Main

/-! # Quantitative margins leave only the auxiliary error to control -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

def Separated (f : ℝ → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∃ m ∈ menu n, 0 < m ∧
    (∀ k ∈ menu n, k ≠ m →
      splineCrit (cells n c) m X + Spline.margin n < splineCrit (cells n c) k X) ∧
    ∀ k, 0 < k → k ≠ m → lossAt f m X + Spline.margin n < lossAt f k X

theorem separated_likely (hf : UnitDensity f f') (s : Finset ℝ) (hs : s ⊆ resolutions) :
    Likely f fun _ X => ∀ c ∈ s, Separated f c X := by
  induction s using Finset.induction_on with
  | empty =>
    exact (likely_inside hf.toUnitH1).mono (.of_forall fun n X _ c hc => by simp at hc)
  | @insert c s _ ih =>
    have hc := resolution_pos (hs (Finset.mem_insert_self c s))
    obtain ⟨v, C, h, hp⟩ := hf.slopeData
    obtain ⟨_, _, _, _, _, _, _, hT, hL⟩ := loss_everywhere (noise_facts f f' hf).1 hf
    have one : Likely f fun _ X => Separated f c X :=
      (Spline.good_likely hf h hc hT).mono (Spline.good_enough hf h hp hc hL)
    refine (one.and (ih (fun i hi => hs (Finset.mem_insert_of_mem hi)))).mono
      (.of_forall fun n X hh d hd => ?_)
    rcases Finset.mem_insert.mp hd with rfl | hds
    · exact hh.1
    · exact hh.2 d hds

/-- Take A to be the sum of the unnormalized auxiliary weights. This is
a bound on score differences, with no assumption on the winning count. -/
def SmallAux (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ m ∈ menu n, ∀ k ∈ menu n, k ≠ m →
    |auxiliary n k X - auxiliary n m X - A * (lossAt f k X - lossAt f m X)| <
      ((∑ c ∈ resolutions, globalWeight n X c) + A) * Spline.margin n

theorem exact_unit_of_small_aux (hf : UnitDensity f f')
    (ha : Likely f fun _ X => SmallAux f X) : Exact f empiricalUnit := by
  apply empiricalUnit_exact_of_stable
  refine ((separated_likely hf resolutions (fun _ h => h)).and ha).mono ?_
  filter_upwards [eventually_gt_atTop 0, menu_pos] with n hn hpos X h
  have hd : 0 < Spline.margin n := by unfold Spline.margin; positivity
  obtain ⟨hg, A, hA, herr⟩ := h
  obtain ⟨m, hm, hm0, _, hl⟩ := hg 1 (by simp [resolutions])
  refine ⟨m, hm, hm0, fun k hk hne => by linarith [hl k hk hne],
    Spline.margin n, A, hd, hA, ?_⟩
  intro k hk hne
  have hk0 : 0 < k := hpos k hk
  refine ⟨by linarith [hl k hk0 hne], ?_, herr m hm k hk hne⟩
  intro c hc
  obtain ⟨j, _, hj, hs, hjl⟩ := hg c hc
  have eq : j = m := by
    by_contra ne
    linarith [hl j hj ne, hjl m hm0 (Ne.symm ne)]
  subst j
  linarith [hs k hk hne]

end OracleCount.RegularSecond.Aggregate

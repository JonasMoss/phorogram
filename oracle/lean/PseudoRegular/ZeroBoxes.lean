module

public import PseudoRegular.RunPattern
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A random target misses a null image, even when the target depends on the
field, provided the joint law has a density relative to the reference product. -/
theorem miss_image {X K V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace V] [T2Space V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {μ : Measure X} {ν : Measure V} [SFinite ν]
    {F : X → K → V} (hc : Continuous (Function.uncurry F))
    {Y : Ω → X × V} (hy : AEMeasurable Y P) (hd : P.map Y ≪ μ.prod ν)
    (hn : ∀ᵐ x ∂μ, ν (range (F x)) = 0) :
    ∀ᵐ ω ∂P, ∀ k, F (Y ω).1 k ≠ (Y ω).2 := by
  have hs : IsClosed {p : X × V | p.2 ∈ range (F p.1)} := by
    let S := {q : (X × V) × K | F q.1.1 q.2 = q.1.2}
    have hS : IsClosed S := isClosed_eq
      (hc.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd
    convert isClosedMap_fst_of_compactSpace S hS using 1
    ext p
    simp [S, Set.mem_image, Set.mem_range]
  have h : ∀ᵐ p : X × V ∂μ.prod ν, p.2 ∉ range (F p.1) := by
    refine (Measure.ae_prod_iff_ae_ae hs.measurableSet.compl).2 ?_
    filter_upwards [hn] with x hx
    simpa [ae_iff,Set.range] using hx
  filter_upwards [ae_of_ae_map hy (hd.ae_le h)] with ω hw k hk
  exact hw ⟨k,hk⟩


/-- The step starts at b. Requiring b > 3r separates the four time projections. -/
def fourBox (W : Ω → ℝ → ℝ) (a b r : ℝ) (ω : Ω)
    (u : unitInterval × unitInterval) (i : Fin 4) : ℝ :=
  W ω ((a + r*u.1.val) + i.val * (b + r*u.2.val))

def twoBox (W : Ω → ℝ → ℝ) (b r : ℝ) (ω : Ω)
    (u : unitInterval) (i : Fin 2) : ℝ :=
  W ω ((i.val + 1 : ℝ) * (b + r*u.val))

theorem rational_window {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    ∃ a : ℚ, 0 < (a:ℝ) ∧ ∃ u : unitInterval, (a:ℝ) + r*u.val = x := by
  obtain ⟨a,ha,hax⟩ := exists_rat_btwn (max_lt hx (sub_lt_self x hr))
  obtain ⟨ha0,ha1⟩ := max_lt_iff.mp ha
  refine ⟨a,ha0,⟨(x-a)/r,div_nonneg (by linarith) hr.le,
    (div_le_iff₀ hr).2 (by linarith)⟩,?_⟩
  simp [mul_div_cancel₀ _ hr.ne']

variable {W : Ω → ℝ → ℝ}

theorem no_initial_triple
    (ht : ∀ b r : ℚ, 0 < (r:ℝ) → (r:ℝ) < b →
      ∀ᵐ ω ∂P, ∀ u, twoBox W b r ω u ≠ 0) :
    ∀ᵐ ω ∂P, ∀ d : ℝ, 0 < d → W ω d = 0 → W ω (2*d) ≠ 0 := by
  have h : ∀ᵐ ω ∂P, ∀ b r : ℚ, 0 < (r:ℝ) → (r:ℝ) < b →
      ∀ u, twoBox W b r ω u ≠ 0 := by
    refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun r => ?_
    by_cases hh : 0 < (r:ℝ) ∧ (r:ℝ) < b
    · filter_upwards [ht b r hh.1 hh.2] with ω hw _ _ using hw
    exact Eventually.of_forall fun _ hr hb => (hh ⟨hr,hb⟩).elim
  filter_upwards [h] with ω hw d hd h1 h2
  obtain ⟨r,hr,hrd⟩ := exists_rat_btwn (half_pos hd)
  obtain ⟨b,_,u,hu⟩ := rational_window hd hr
  apply hw b r hr (by nlinarith [u.property.2]) u
  funext i
  fin_cases i <;> norm_num [twoBox,hu,h1,h2]


/-- Countable localization including time zero. Continue the motion past 1
to avoid a separate final-time case. -/
theorem noFour_of_boxes
    (ht : ∀ b r : ℚ, 0 < (r:ℝ) → (r:ℝ) < b →
      ∀ᵐ ω ∂P, ∀ u, twoBox W b r ω u ≠ 0)
    (hf : ∀ a b r : ℚ, 0 < (a:ℝ) → 0 < (r:ℝ) → 3*(r:ℝ) < b →
      ∀ᵐ ω ∂P, ∀ u, fourBox W a b r ω u ≠ 0) :
    ∀ᵐ ω ∂P, NoFour {x | 0 ≤ x ∧ W ω x = 0} := by
  have h : ∀ᵐ ω ∂P, ∀ a b r : ℚ, 0 < (a:ℝ) → 0 < (r:ℝ) → 3*(r:ℝ) < b →
      ∀ u, fourBox W a b r ω u ≠ 0 := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun r => ?_
    by_cases hh : 0 < (a:ℝ) ∧ 0 < (r:ℝ) ∧ 3*(r:ℝ) < b
    · filter_upwards [hf a b r hh.1 hh.2.1 hh.2.2] with ω hw _ _ _ using hw
    exact Eventually.of_forall fun _ ha hr hb => (hh ⟨ha,hr,hb⟩).elim
  filter_upwards [h,no_initial_triple ht] with ω hw ht'
  rintro x d hd ⟨hx,h0⟩ ⟨-,h1⟩ ⟨-,h2⟩ ⟨-,h3⟩
  rcases hx.eq_or_lt with rfl | hx
  · exact ht' d hd (by simpa using h1) (by simpa using h2)
  obtain ⟨r,hr,hrd⟩ := exists_rat_btwn (show 0 < d/4 by positivity)
  obtain ⟨a,ha,u,hu⟩ := rational_window hx hr
  obtain ⟨b,_,v,hv⟩ := rational_window hd hr
  apply hw a b r ha hr (by nlinarith [v.property.2]) (u,v)
  funext i
  fin_cases i <;> norm_num [fourBox,hu,hv,h0,h1,h2,h3]

end OracleCount.PseudoRegular

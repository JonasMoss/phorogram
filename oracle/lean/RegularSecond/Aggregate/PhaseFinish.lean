module

public import RegularSecond.Aggregate.PhaseTie
public import RegularSecond.Aggregate.PhaseLocal

/-! # Exact recovery from sharp score comparisons on competitive grids -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f v f' : ℝ → ℝ} {C : ℝ}

/-- The selected pair is the unique loss minimizer over all positive counts and eight phases. -/
def Recovers (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  0 < pick X ∧ ∀ m : ℕ, 0 < m → ∀ p : Fin 8, (pick X,phase (pick X) X) ≠ (m,p) →
    selected f X < loss f (1/m) (edge m p) X

theorem exact_of_sharp (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')
    (sharp : ∀ η : ℝ, 0 < η → Likely f fun _ X => Sharp f v η X) :
    Likely f fun _ X => Recovers f X := by
  obtain ⟨T,hT0,hT⟩ := gap_eight hf
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he0, heε⟩ : ∃ e > (0:ℝ), ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, (ENNReal.ofReal_toReal hne).le⟩
  set η := min 1 (e / (2 * T)) with hηd
  have hη : 0 < η := by positivity
  have hη2 : T * η ≤ e / 2 := by
    calc _ ≤ T * (e / (2 * T)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hG := ((competitive_likely hf hs D hv).and (near_eight hf)).and (sharp η hη)
  filter_upwards [hT η ⟨hη, min_le_left _ _⟩, Origins.pick_spec edge, Noise.menu_facts,
    eventually_gt_atTop 0, ENNReal.tendsto_nhds_zero.1 hG (ENNReal.ofReal (e / 2))
      (ENNReal.ofReal_pos.mpr (by positivity))] with n h1 hp hn hn0 h3
  refine le_trans ?_ heε
  rw [show e = e / 2 + e / 2 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans
    (add_le_add h3 (h1.trans (ENNReal.ofReal_le_ofReal hη2))))
  apply or_iff_not_imp_left.mpr
  intro hgood
  obtain ⟨⟨hsel, j, hj, q, heq⟩, hsh⟩ := not_not.mp hgood
  obtain ⟨hm,hw⟩ := hp X
  have hm0 := (hn.2 _ hm).1
  have hj0 := (hn.2 _ hj).1
  have hjm : loss f (1/j) (edge j q) X ≤ selected f X :=
    heq.le.trans (bestLoss_eight_le X hm0 (phase (pick X) X))
  obtain ⟨a,ha,hcmp⟩ := Origins.compare_grids edge hf.sq hn0 X hm0 hj0 (phase (pick X) X) q (hw _ hj q).1
  obtain ⟨t,ht⟩ := hsh a ha
  have hmerr := ht (pick X) hm (phase (pick X) X) hsel
  have hjerr := ht j hj q (hjm.trans (show selected f X ≤ _ from hsel))
  have hg : Gap.gapScale (LineSpline.pr v) n = LineGap.gapScale f' n := by
    rw [Gap.gapScale,LineGap.gapScale,pr_count,LineSpline.count_congr hv]
  have hupper : selected f X ≤ bestLoss eightGrids f X + η * LineGap.gapScale f' n := by
    rw [← heq, ← hg]
    unfold selected Origins.selected
    linarith only [hcmp, hmerr, hjerr, le_abs_self (errorAt f a X j q - t),
      neg_le_abs (errorAt f a X (pick X) (phase (pick X) X) - t)]
  by_contra hno
  apply hX
  refine ⟨hm0, fun k hk p hne => ?_⟩
  by_contra! hle
  exact hno ⟨pick X,k,phase (pick X) X,p,hm0,hk,hne,hupper,hle.trans hupper⟩

end OracleCount.RegularSecond.Aggregate.Phases

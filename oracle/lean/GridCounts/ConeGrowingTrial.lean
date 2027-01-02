module
public import GridCounts.ConeDensityGuard
public import GridCounts.ConeUniformTrial
import Mathlib.Tactic

/-! # Coarse trials with arbitrarily long guards

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1 and rate.
Choose a fixed comparison radius before the omitted radius. The coarse
probability is then uniform in the set of tested guard sites. The final
target window U need not agree with the comparison window.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem coarse_failure_extend {S F U : Set ℝ} {g : ℕ → ℝ} {L M : ℕ}
    {Y : Batch → ℝ → ℝ} :
    {b | ¬ coarseTrial S U g L M (Y b)} ⊆
      {b | ¬ coarseTrial S F g L M (Y b)} ∪ distantFailure S F Y := by
  intro b hb
  by_cases h : coarseTrial S F g L M (Y b)
  · obtain ⟨guard,i,hi,hj,shape,hmin,hfar⟩ := h
    refine Or.inr ⟨⟨g i,shape⟩,?_⟩
    intro he
    apply hb
    refine ⟨?_,i,hi,hj,shape,hmin,hfar⟩
    intro r hr hmid z hz _
    by_cases hf : z ∈ F
    · exact guard r hr hmid z hz hf
    · exact he r hr hmid z hz hf
  · exact Or.inl h

private theorem choose_radius {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∃ R : ℝ, 0 < R ∧ 4*exp (-t*(31+R/2)) ≤ p/2 := by
  let R := 2*(|log (p/8)|+1)/t
  have h : t*R = 2*(|log (p/8)|+1) := mul_div_cancel₀ _ ht.ne'
  refine ⟨R,by unfold R; positivity,?_⟩
  have he : exp (-t*(31+R/2)) ≤ p/8 := by
    rw [← Real.le_log_iff_exp_le (by positivity : 0 < p/8)]
    linarith only [h,ht,neg_le_abs (log (p/8))]
  linarith

/-- The probability comes before the choice of density and omitted
radius. One fixed window determines the width and count thresholds.
The guard test can extend to any subset of the observed grid. -/
theorem growing_density_coarse :
    ∃ p : ℝ, 0 < p ∧ ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {m M : ℝ},
      ContinuousOn f (Icc 0 1) → 0 < m → (∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) →
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) → ∃ R : ℝ, 0 < R ∧
      let A := -256-R
      let B := 257+R
      ∀ κ : ℝ, 0 < κ → κ ≤ 1/10^13 → ∃ K : ℝ, 0 < K ∧
      ∀ {N : ℕ} {a w r : ℝ} {S : Set ℝ} {g : ℕ → ℝ} {L : ℕ} {u : ℝ},
      0 ≤ a → 0 < w → a+2*w ≤ 1 → r ∈ Icc a (a+w) →
      w ≤ 1/K → K ≤ (N:ℝ)*w → u ≤ 1/K → S.Finite → SpikeGrid S g L u →
      GuardSites S → (∀ z ∈ S, affineSite A B a w z ∈ Icc 0 1) →
      0 < ⌊κ/u⌋₊ ∧ 128*⌊κ/u⌋₊ ≤ L ∧ ∀ U : Set ℝ,
      (poissonSample (densLaw f) N).real
        {b | ¬ coarseTrial S U g L ⌊κ/u⌋₊
          (relativeCounts (densLaw f) N (√((B-A)/((N:ℝ)*w*f r))) (affineSite A B a w) b)}
        ≤ 1-p := by
  obtain ⟨p,hp,hs⟩ := uniform_density_coarse
  refine ⟨p/2,half_pos hp,?_⟩
  intro f _ m M hf hm hl hu
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hM := hm.trans_le ((hl 0 h0).trans (hu 0 h0))
  obtain ⟨R,hR,hcost⟩ := choose_radius (show 0 < m/(2*M) by positivity) hp
  refine ⟨R,hR,?_⟩
  intro A B κ hk hk'
  have ha : A < -256 := by unfold A; linarith
  have hb : 257 < B := by unfold B; linarith
  obtain ⟨K,hK,hgood⟩ := hs ha hb hf hm hl κ hk hk'
  refine ⟨max K ((B-A)/m),lt_max_of_lt_left hK,?_⟩
  intro N a w r S g L u ha' hw hb' hr hw' hn hmesh hfin hg hanchor hsite
  have hle := one_div_le_one_div_of_le hK (le_max_left K ((B-A)/m))
  obtain ⟨h₁,h₂,he⟩ := hgood ha' hw hb' hr (hw'.trans hle)
    ((le_max_left _ _).trans hn) (hmesh.trans hle) hfin hg
  refine ⟨h₁,h₂,fun U => ?_⟩
  have hr' : r ∈ Icc (0:ℝ) 1 := Icc_subset_Icc ha' (by linarith : a+w ≤ 1) hr
  have htail := density_guard_failure hf hm hl hu (by linarith : A < B) hw hr'
    ((le_max_right _ _).trans hn) hsite hfin hanchor hR.le (U := Icc A B) Subset.rfl
  refine (measureReal_mono (coarse_failure_extend (F := Icc A B))).trans
    ((measureReal_union_le _ _).trans ((add_le_add he htail).trans ?_))
  linarith only [hcost]

end OracleCount.GridCone

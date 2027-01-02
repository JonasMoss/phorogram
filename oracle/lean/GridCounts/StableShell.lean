module
public import GridCounts.StableTransfer
public import GridCounts.StableSiteUnique
import Mathlib.Tactic

/-! # Uniform rarity of almost profitable splits

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Sum the comparison over sites and use the expected number of knots.
All lengths at least one and all band widths share the same range
of meshes. The residual term tends to zero uniformly in the length.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {u D η : ℝ}

def splitEvent (k : ℕ) (u D η z : ℝ) : Set (Path × Path) :=
  {p | splitShell (latticeSites 0 u) 0 (u*k) z D η (linePath p)}

theorem measurableSet_splitEvent (k : ℕ) (hu : 0 < u) (D η z : ℝ) :
    MeasurableSet (splitEvent k u D η z) :=
  measurableSet_splitShell (W := linePath) (sampleSites_finite 0 0 (u*k) hu)
    (fun _ _ => by unfold linePath; fun_prop) z D η

theorem splitEvent_sum :
    ∃ C > (0:ℝ), ∀ A > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u,
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → ∀ η ∈ Icc (0:ℝ) 1,
      let t := (1/u)^((1:ℝ)/5)
      ∑ z ∈ stableGrid k hu, lineLaw.real (splitEvent k u (A/t^4) η z) ≤
        (C*η + 64*(20*A)^4/t^2)*((k:ℝ)*u)*t := by
  obtain ⟨B,hB,hmean⟩ := stable_mean
  refine ⟨exp 1*B,by positivity,?_⟩
  intro A hA
  filter_upwards [stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop (40*A^2),hmean] with u ht ha hm hu k hk hl η hη
  have ht' := zero_lt_one.trans_le ht
  have h5 := (jump_units hu rfl).1
  let F := fun z => {p | splitUsed (latticeSites 0 u) 0 (u*k) z (linePath p)}
  have hf (z) : MeasurableSet (F z) := measurableSet_splitUsed (W := linePath)
    (sampleSites_finite 0 0 (u*k) hu) (fun _ _ => by unfold linePath; fun_prop) z
  have hc := stable_charge hk hu hf fun _ _ h _ _ h₀ hn hbest =>
    h (hbest.route h₀ hn) hbest
  exact stable_scale hA hu ht h5 hk hη.1 (hc.trans (hm k hk hl))
    (splitShell_prob k hu (by positivity) (by positivity) hη.1 hη.2
      (stable_cutoff hA hu ht h5 ha))

def activeSites (k : ℕ) {u : ℝ} (hu : 0 < u) (E : ℝ → Set (Path × Path))
    (p : Path × Path) := (stableGrid k hu).filter fun z => p ∈ E z

theorem activeSites_tail (k : ℕ) (hu : 0 < u) {b q : ℝ} (hb : 0 < b)
    {E : ℝ → Set (Path × Path)} (hE : ∀ z, MeasurableSet (E z))
    (h : ∑ z ∈ stableGrid k hu, lineLaw.real (E z) ≤ q*b) :
    lineLaw.real {p | b < ((activeSites k hu E p).card:ℝ)} ≤ q := by
  let f (z : ℝ) := (E z).indicator (fun _ => (1:ℝ))
  have hi (z : ℝ) (_ : z ∈ stableGrid k hu) : Integrable (f z) lineLaw :=
    (integrable_const _).indicator (hE z)
  have he : (fun p => ((activeSites k hu E p).card:ℝ)) =
      fun p => ∑ z ∈ stableGrid k hu, f z p := by
    ext p
    simp [activeSites,f,Set.indicator]
  have he' (p) := congrFun he p
  have hme : MeasurableSet {p | b < ((activeSites k hu E p).card:ℝ)} := by
    apply measurableSet_lt measurable_const
    rw [he]
    exact Finset.measurable_sum _ fun z _ => measurable_const.indicator (hE z)
  apply le_of_mul_le_mul_right _ hb
  rw [← smul_eq_mul,← integral_indicator_const _ hme]
  refine (integral_mono ((integrable_const _).indicator hme) (integrable_finsetSum _ hi)
    ?_).trans ?_
  · intro p
    dsimp only
    rw [← he' p,Set.indicator]
    split
    · exact le_of_lt (by assumption)
    · exact Nat.cast_nonneg _
  · rw [integral_finsetSum _ hi]
    exact (le_of_eq (Finset.sum_congr rfl fun z _ =>
      integral_indicator_one (μ := lineLaw) (hE z))).trans h

theorem splitEvent_cover (hu : 0 < u) (k : ℕ) (D η : ℝ) :
    ∀ᵐ p ∂lineLaw, ∀ {x : ℕ → ℝ} {j : ℕ}, Route (latticeSites 0 u) 0 (u*k) x j →
      BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
      ∀ z ∈ latticeSites 0 u ∩ Ioo 0 (u*k), ∀ i < j,
        splitBand (linePath p) z D η (x i) (x (i+1)) →
        z ∈ activeSites k hu (splitEvent k u D η) p := by
  have hc : (latticeSites 0 u).Countable := countable_range _
  filter_upwards [uniqueFirst_ae hc 0] with p hf x j hx hb z hz i hi h
  exact Finset.mem_filter.mpr ⟨(sampleSites_finite 0 0 (u*k) hu).mem_toFinset.mpr
    ⟨hz.1,Ioo_subset_Icc_self hz.2⟩,splitShell_of_optimal hf hx hb hi hz.1 h⟩

end OracleCount.GridCone

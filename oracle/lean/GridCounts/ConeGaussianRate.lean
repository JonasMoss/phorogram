module
public import GridCounts.ConeGaussianTrial
public import GridCounts.ConeTranslate
public import GridCounts.ConePacking
import Mathlib.Tactic

/-! # Exact common knots on finite Gaussian lattices

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The path is in natural
units with unit variance and reference slope of magnitude one. All crossing intervals
and prices use the very same site. Only the truncated tests need to be
independent, and the excluded guards cost a single union bound.
-/

open Set MeasureTheory ProbabilityTheory Real OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The centred linear fee, or the actual histogram loss for a target
whose slope stays close to that of the reference on this fit. -/
def latticeFit (Y : ℝ → ℝ) (a u price : ℝ) (x : ℕ → ℝ) (n : ℕ) : Prop :=
  BestPath (latticeSites a u) (fee Y id price) x n ∨
    ∃ (M f q : ℝ → ℝ) (s : ℝ), |s| = 1 ∧
      CentredOn (latticeSites a u ∩ Icc (x 0) (x n)) M f Y ∧
      SlopeOn (x 0) (x n) s f ∧ SlopeOn (x 0) (x n) s q ∧
      BestPath (latticeSites a u) (histogramFee M q price) x n

/-- A site of the original lattice in [L,L+d] is an interior knot of every
optimal fit crossing this interval in [0,T], at every admissible price. -/
def commonSite (Y : ℝ → ℝ) (a u T L d : ℝ) : Prop :=
  ∃ t ∈ latticeSites a u, t ∈ Icc L (L+d) ∧
    ∀ {price : ℝ} {x : ℕ → ℝ} {n : ℕ}, -(u/10^13) ≤ price → price ≤ 1/10^26 →
      latticeFit Y a u price x n →
      0 ≤ x 0 → x n ≤ T → x 0 ≤ L → L+d ≤ x n →
      ∃ k, 0 < k ∧ k < n ∧ x k = t

theorem ReferenceSpike.commonSite_of_block {a u b R T L d t : ℝ} {Y : ℝ → ℝ}
    (e : ReferenceSpike (localSites a u b R) (shiftedPath Y b) t)
    (hD : Distant (shiftedPath Y b) b T R) (hR : 0 < R)
    (hu : 0 < u) (hf : u ≤ 1/10^11)
    (hb : L ≤ b + (-256-R) ∧ b + (257+R) ≤ L+d) :
    commonSite Y a u T L d := by
  have ht := abs_le.mp e.centre
  have hs : t ∈ latticeSites (a-b) u := e.site.1.resolve_right (by
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl) <;> linarith)
  obtain ⟨i,hi⟩ := hs
  refine ⟨b+t, ⟨i,by rw [← hi]; ring⟩, ⟨by linarith, by linarith⟩, ?_⟩
  intro price x n hl hp hx h0 hT ha hc
  rcases hx with hx | ⟨M,f,q,s,hs,hm,hF,hq,hx⟩
  · exact e.shift_knot hD hR hu hf hl hp hx h0 hT (by linarith) (by linarith)
  · exact e.shift_histogram hD hR hu hf hl hp hx h0 hT (by linarith) (by linarith) hm hs hF hq

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- A uniform outer probability bound for failure of the common site.
The constants are independent of the lattice offset and observation horizon. -/
theorem gaussian_common_knot (h : IsBrownianReal W P) :
    ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < u₀ ∧
      ∀ a u T L d : ℝ, 0 < u → u ≤ u₀ → 0 ≤ L → L+d ≤ T → 1 ≤ d →
      P.real {ω | ¬ commonSite (fun z => W z.toNNReal ω) a u T L d} ≤
        C * exp (-c*√d) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨p,u₀,hp,hu₀,hu₁,hfail⟩ := gaussian_block_failure h
  obtain ⟨C,c,hC,hc,hrate⟩ := packed_rate hp
  refine ⟨C,c,u₀,hC,hc,hu₀,?_⟩
  intro a u T L d hu hf hL hT hd
  refine hrate ((measureReal_mono (subset_univ _)).trans_eq probReal_univ) ?_
  intro hlarge
  obtain ⟨r,b,hlo,hhi,hb,hsep⟩ := pack_trials L hlarge
  refine ⟨r,hlo,hhi,?_⟩
  let A := -256-√d
  let B := 257+√d
  let S := fun i => localSites a u (b i) √d
  let Y := fun (ω : Ω) (z : ℝ) => W z.toNNReal ω
  let F := fun i => (windowMk h (b i+A) (B-A) ⁻¹' blockHit (S i) A B)ᶜ
  let G := fun i => {ω | ¬ Distant (shiftedPath (Y ω) (b i)) (b i) T √d}
  have hR : 0 < √d := sqrt_pos.mpr (by linarith)
  have ha : A < 0 := by unfold A; linarith
  have hr : 0 < B := by unfold B; linarith
  have hleft (i) : 256+√d ≤ b i := by linarith [(hb i).1]
  have hi : iIndepSet F P := independent_blocks h
    (S := S) (fun i => localSites_countable _ _ _ _) (ha.trans hr) hsep
  have hf' (i) : P.real (F i) ≤ 1-p := hfail a u (b i) √d hu hf hR (hleft i)
  have hg (i) : P.real (G i) ≤ 4*exp (-(20+√d/2)) :=
    distant_guards h hR (hleft i) (by linarith [(hb i).2])
  let miss := {ω | ∀ i, ω ∈ F i ∨ ω ∈ G i}
  refine le_trans ?_ (repeat_windows hi hf' hg (miss := miss) (fun _ hw => hw))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have he : ∀ᵐ ω ∂P, ∀ i, ω ∈ F i ↔ ¬ hit (S i) (shiftedPath (Y ω) (b i)) :=
    ae_all_iff.mpr fun i => (blockHit_ae h (b := b i) ha hr
      (S := S i) inter_subset_right).mono fun _ he => not_congr he
  filter_upwards [he] with ω hw
  intro hno i
  rw [hw i]
  by_cases hh : hit (S i) (shiftedPath (Y ω) (b i))
  · obtain ⟨t,ht⟩ := hh
    exact Or.inr fun hD => hno (ht.commonSite_of_block hD hR hu (hf.trans hu₁) (hb i))
  · exact Or.inl hh

end OracleCount.GridCone

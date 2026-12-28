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
optimal fit crossing this interval in [D,T], at every admissible price. -/
def commonSiteOn (Y : ℝ → ℝ) (a u D T L d : ℝ) : Prop :=
  ∃ t ∈ latticeSites a u, t ∈ Icc L (L+d) ∧
    ∀ {price : ℝ} {x : ℕ → ℝ} {n : ℕ}, -(u/10^13) ≤ price → price ≤ 1/10^26 →
      latticeFit Y a u price x n →
      D ≤ x 0 → x n ≤ T → x 0 ≤ L → L+d ≤ x n →
      ∃ k, 0 < k ∧ k < n ∧ x k = t

abbrev commonSite (Y : ℝ → ℝ) (a u T L d : ℝ) := commonSiteOn Y a u 0 T L d

theorem ReferenceSpike.commonSite_of_block {a u b R D T L d t : ℝ} {Y : ℝ → ℝ}
    (e : ReferenceSpike (localSites a u b R) (shiftedPath Y b) t)
    (hD : Distant (shiftedPath Y b) (b-D) (T-D) R) (hR : 0 < R)
    (hu : 0 < u) (hf : u ≤ 1/10^11)
    (hb : L ≤ b + (-256-R) ∧ b + (257+R) ≤ L+d) :
    commonSiteOn Y a u D T L d := by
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

/-- The same constants work when a path is viewed from any deterministic
left endpoint D, provided the recentered process is Brownian there. -/
theorem gaussian_translated_rate (h₀ : IsBrownianReal W P) :
    ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < u₀ ∧
      ∀ {V : ℝ≥0 → Ω → ℝ}, IsBrownianReal V P →
      ∀ (Y : Ω → ℝ → ℝ) (v₀ : Ω → ℝ) (a u D T L d : ℝ),
      (∀ ω z, D ≤ z → V (z-D).toNNReal ω = Y ω z - v₀ ω) →
      0 < u → u ≤ u₀ → D ≤ L → L+d ≤ T → 1 ≤ d →
      P.real {ω | ¬ commonSiteOn (Y ω) a u D T L d} ≤ C * exp (-c*√d) := by
  have := (h₀.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨p,u₀,hp,hu₀,hu₁,hfail⟩ := gaussian_block_failure h₀
  obtain ⟨C,c,hC,hc,hrate⟩ := packed_rate hp
  refine ⟨C,c,u₀,hC,hc,hu₀,?_⟩
  intro V h Y v₀ a u D T L d hY hu hf hL hT hd
  refine hrate ((measureReal_mono (subset_univ _)).trans_eq probReal_univ) ?_
  intro hlarge
  obtain ⟨r,b,hlo,hhi,hb,hsep⟩ := pack_trials L hlarge
  refine ⟨r,hlo,hhi,?_⟩
  let A := -256-√d
  let B := 257+√d
  let S := fun i => localSites a u (b i) √d
  let v := fun i => b i-D
  let F := fun i => (windowMk h (v i+A) (B-A) ⁻¹' blockHit (S i) A B)ᶜ
  let G := fun i => {ω | ¬ Distant (shiftedPath (Y ω) (b i)) (v i) (T-D) √d}
  have hR : 0 < √d := sqrt_pos.mpr (by linarith)
  have ha : A < 0 := by unfold A; linarith
  have hr : 0 < B := by unfold B; linarith
  have hleft (i) : 256+√d ≤ v i := by unfold v; linarith [(hb i).1]
  have heq (i z) (hz : -v i ≤ z) :
      V (v i+z).toNNReal = fun ω => Y ω (b i+z) - v₀ ω := by
    funext ω
    unfold v at *
    rw [show b i-D+z = b i+z-D by ring, hY ω _ (by linarith)]
  have hpath (i) (ω) (z) (hz : -v i ≤ z) :
      V (v i+z).toNNReal ω - V (v i).toNNReal ω = shiftedPath (Y ω) (b i) z := by
    rw [heq i z hz, show V (v i).toNNReal ω = Y ω (b i) - v₀ ω from
      hY ω _ (by linarith [(hb i).1])]
    exact sub_sub_sub_cancel_right _ _ _
  have hi : iIndepSet F P := independent_blocks h
    (S := S) (b := v) (fun i => localSites_countable _ _ _ _) (ha.trans hr) (by
      intro i j hij
      unfold v A B
      rcases hsep i j hij with h|h <;> [left; right] <;> linarith)
  have hf' (i) : P.real (F i) ≤ 1-p := by
    have hstep := hfail (a-D) u (v i) √d hu hf hR (hleft i)
    have hs : localSites (a-D) u (v i) √d = S i := by
      simp only [S, localSites, v, sub_sub_sub_cancel_right]
    rw [hs] at hstep
    exact (block_law_eq h h₀ (show 0 ≤ v i+A by unfold A; linarith [hleft i])
      (show 0 < B-A by linarith) (blockHit_meas (localSites_countable _ _ _ _) A B).compl).trans_le
      hstep
  have hg (i) : P.real (G i) ≤ 4*exp (-(20+√d/2)) := by
    refine le_trans (measureReal_mono ?_) (distant_guards h hR (hleft i)
      (T := T-D) (by unfold v; linarith [(hb i).2]))
    intro ω hbad hD
    apply hbad
    constructor
    · intro z hz
      rw [← hpath i ω z hz.1, ← hpath i ω (-256) (by linarith [hleft i])]
      exact hD.1 z hz
    · intro z hz
      rw [← hpath i ω z (by linarith [hz.1,hleft i]), ← hpath i ω 257 (by linarith [hleft i])]
      exact hD.2 z hz
  let miss := {ω | ∀ i, ω ∈ F i ∨ ω ∈ G i}
  refine le_trans ?_ (repeat_windows hi hf' hg (miss := miss) (fun _ hw => hw))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have he : ∀ᵐ ω ∂P, ∀ i, ω ∈ F i ↔ ¬ hit (S i) (shiftedPath (Y ω) (b i)) :=
    ae_all_iff.mpr fun i => (blockHit_ae h (b := v i) ha hr
      (S := S i) inter_subset_right).mono fun ω he => by
        have eq : EqOn (fun z => V (v i+z).toNNReal ω - V (v i).toNNReal ω)
            (shiftedPath (Y ω) (b i)) (S i) := fun z hz =>
          hpath i ω z (by linarith [hz.2.1,hleft i])
        exact not_congr (he.trans (exists_congr fun _ =>
          ⟨fun e => e.congr eq, fun e => e.congr eq.symm⟩))
  filter_upwards [he] with ω hw
  intro hno i
  rw [hw i]
  by_cases hh : hit (S i) (shiftedPath (Y ω) (b i))
  · obtain ⟨t,ht⟩ := hh
    exact Or.inr fun hD => hno (ht.commonSite_of_block hD hR hu (hf.trans hu₁) (hb i))
  · exact Or.inl hh

/-- A uniform outer probability bound for failure of the common site.
The constants are independent of the lattice offset and observation horizon. -/
theorem gaussian_common_knot (h : IsBrownianReal W P) :
    ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < u₀ ∧
      ∀ a u T L d : ℝ, 0 < u → u ≤ u₀ → 0 ≤ L → L+d ≤ T → 1 ≤ d →
      P.real {ω | ¬ commonSite (fun z => W z.toNNReal ω) a u T L d} ≤
        C * exp (-c*√d) := by
  obtain ⟨C,c,u₀,hC,hc,hu₀,hr⟩ := gaussian_translated_rate h
  exact ⟨C,c,u₀,hC,hc,hu₀,fun a u T L d => hr h (fun ω z => W z.toNNReal ω)
    (fun _ => 0) a u 0 T L d (by simp)⟩

end OracleCount.GridCone

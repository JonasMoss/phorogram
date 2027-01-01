module

public import SquareRisk.Block.Average

/-! # The roughness of the bins in the cut blocks

The bins that meet the flat set add at most θ. The others have a small total length: they lie near
the flat set or in one of the few bad blocks. So condition (A) for f² bounds their roughness. -/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk

variable {f : ℝ → ℝ} {θ η ρ : ℝ} {k N : ℕ} {S S' : Finset (ℝ × ℝ)}

theorem family_sub (hS : Family S) (h : S' ⊆ S) : Family S' :=
  ⟨fun I hI => hS.sub I (h hI), hS.disj.subset (by exact_mod_cast h)⟩

theorem family_len (hS : Family S) : len S ≤ 1 := by
  simpa [len] using hS.sum_mono (w := fun x => x) monotoneOn_id

/-- Bins inside of few blocks have a small total length. -/
theorem block_len (hS : Family S) (B : Finset ℕ)
    (h : ∀ I ∈ S, ∃ J ∈ B, (J:ℝ)/N ≤ I.1 ∧ I.2 ≤ ((J:ℝ)+1)/N) : len S ≤ (B.card:ℝ)/N := by
  have h3 : ∑ I ∈ S, volume.real (Ioc I.1 I.2) = len S := Finset.sum_congr rfl fun I hI => by
    rw [Real.volume_real_Ioc_of_le (hS.sub I hI).2.1.le]
  have h4 (J : ℕ) : volume.real (block N J) = 1/N := by
    rw [block, Real.volume_real_Icc_of_le (by gcongr; linarith)]; ring
  have h5 : volume (⋃ J ∈ B, block N J) ≠ ⊤ :=
    (B.isCompact_biUnion fun _ _ => isCompact_Icc).measure_lt_top.ne
  rw [← h3, ← measureReal_biUnion_finset hS.disj fun _ _ => measurableSet_Ioc]
  refine (measureReal_mono (iUnion₂_subset fun I hI x hx => ?_) h5).trans
    ((measureReal_biUnion_finset_le B _).trans_eq ?_)
  · obtain ⟨J, hJ, a, b⟩ := h I hI
    exact mem_biUnion (Finset.mem_coe.mpr hJ) ⟨a.trans hx.1.le, hx.2.trans b⟩
  · simp only [h4, Finset.sum_const, nsmul_eq_mul]; ring

/-- **The roughness in the cut blocks.** Z are the blocks that meet the flat set, and B the bad
blocks. -/
theorem LDens.gather (h : LDens f) (hS : Family S) (hθ : 0 < θ) (hw : 1/(N:ℝ) ≤ 1/((k:ℝ)+1))
    {Z B : Finset ℕ} (hZ : ∀ J ∈ Z, (block N J ∩ flat f θ k).Nonempty)
    (hI : ∀ I ∈ S, ∃ J ∈ Z ∪ B, (J:ℝ)/N ≤ I.1 ∧ I.2 ≤ ((J:ℝ)+1)/N)
    (hA : ∀ S, Family S → len S ≤ η → rough (sq f) S ≤ ρ)
    (h1 : volume.real (cthickening (1/N) (flat f θ k) \ flat f θ k) + (B.card:ℝ)/N ≤ η) :
    rough (sq f) S ≤ θ + ρ := by
  classical
  have hJw (J : ℕ) : ((J:ℝ)+1)/N - (J:ℝ)/N = 1/N := by ring
  let far (I : ℝ × ℝ) : Prop := Disjoint (Icc I.1 I.2) (flat f θ k)
  let inZ (I : ℝ × ℝ) : Prop := ∃ J ∈ Z, (J:ℝ)/N ≤ I.1 ∧ I.2 ≤ ((J:ℝ)+1)/N
  have e1 : rough (sq f) S = rough (sq f) (S.filter fun I => ¬ far I) +
      rough (sq f) (S.filter far) := by
    rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hF := family_sub hS (S.filter_subset far)
  have e2 : len (S.filter far) = len ((S.filter far).filter inZ) +
      len ((S.filter far).filter fun I => ¬ inZ I) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : len ((S.filter far).filter inZ) ≤
      volume.real (cthickening (1/N) (flat f θ k) \ flat f θ k) := by
    refine near_len (h.flat_compact θ k) (family_sub hF (Finset.filter_subset _ _))
      (fun I hI => (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2) fun I hI => ?_
    obtain ⟨J, hJ, a, b⟩ := (Finset.mem_filter.mp hI).2
    exact ⟨_, _, a, b, (hJw J).le, hZ J hJ⟩
  have h3 : len ((S.filter far).filter fun I => ¬ inZ I) ≤ (B.card:ℝ)/N := by
    refine block_len (family_sub hF (Finset.filter_subset _ _)) B fun I hI' => ?_
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hI'
    obtain ⟨J, hJ, a⟩ := hI I (Finset.mem_filter.mp h4).1
    rcases Finset.mem_union.mp hJ with hJ | hJ
    exacts [absurd ⟨J, hJ, a⟩ h5, ⟨J, hJ, a⟩]
  have h4 := hA _ hF (by linarith)
  have hN := family_sub hS (S.filter_subset fun I => ¬ far I)
  have h5 : rough (sq f) (S.filter fun I => ¬ far I) ≤
      θ * len (S.filter fun I => ¬ far I) := by
    rw [rough, len, Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI' => ?_
    obtain ⟨h6, h7⟩ := Finset.mem_filter.mp hI'
    obtain ⟨x, hx, hxC⟩ := not_disjoint_iff.mp h7
    obtain ⟨J, -, a, b⟩ := hI I h6
    exact h.flat_bias (hS.sub I h6).2.1 hxC hx hθ (by linarith [hJw J])
  have h6 := mul_le_mul_of_nonneg_left (family_len hN) hθ.le
  rw [e1]; linarith

end OracleCount.SquareRisk.Block

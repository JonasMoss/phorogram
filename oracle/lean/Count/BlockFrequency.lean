module

public import Count.BlockLaw
public import Count.PackScale
public import Count.PackSuccess
public import Count.Lower

/-! Groups of m independent trials, with m³ groups. One maximal inequality
on the full interval extends every truncated guard. The failure probability
still vanishes after conditioning on the total count. -/

open MeasureTheory Set ProbabilityTheory Real Filter
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {T A L p d γ η β R : ℝ}

theorem LocalBlock.extend {X : Fin n → ℝ}
    (h : LocalBlock n T A L d γ η β R p (sampleTimes n X))
    (hA : 0 ≤ A) (hL : 0 < L) (hd : 0 < d)
    (hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |blockCenter X T s - blockCenter X T t| ≤ R) :
    BufferTubes (blockCenter X T) T A L p d γ ∧
      GoodCrossings η β (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (sampleTimes n X)) := by
  have hl := h.left
  have hr := h.right
  refine ⟨⟨hl,hr,h.before,h.back,h.after,?_,?_⟩,h.center⟩
  · rintro t ⟨ht,ht'⟩
    rcases le_total (p-4*L-R) t with he|he
    · have hs := h.guardL t ⟨he,ht'⟩
      rw [abs_of_nonpos (sub_nonpos.mpr ht')] at hs
      exact hs.trans (by linarith)
    · exact (hg t ⟨ht,by linarith⟩ _ ⟨hl,by linarith⟩).trans (by linarith)
  · rintro t ⟨ht,ht'⟩
    rcases le_total t (p+2*d+4*L+R) with he|he
    · have hs := h.guardR t ⟨ht,he⟩
      rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hs
      exact hs
    · exact (hg t ⟨by linarith,ht'⟩ _ ⟨by linarith,hr⟩).trans (by linarith)

/-- The central windows of a positive multiple of T successful blocks
are pairwise disjoint on a common high-probability event. -/
theorem block_frequency (hA : 0 ≤ A) (hL : 0 < L) (hd : 0 < d)
    (hb : BlockLaw A L d γ η β) :
    ∃ α : ℝ, 0 < α ∧ WithHighProbability
      (fun n X => ManyTubeBlocks X ((n:ℝ)^(1/3:ℝ)) A L d γ η β α) := by
  obtain ⟨q,N,hq,hlocal⟩ := hb
  obtain ⟨C,hC,hfail⟩ := fixed_sample_failure
  let W := 2*(8*L+2*d)
  have hW : 0 < W := by unfold W; positivity
  refine ⟨q/(64*W),by positivity,?_⟩
  intro δ hδ
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pack_scale hW hq (zero_lt_one.trans_le hC) hδ,
    ht.eventually_ge_atTop (max 1 N),eventually_gt_atTop 0] with n hs hn' hn0
  let T := (n:ℝ)^(1/3:ℝ)
  obtain ⟨m,hm,hlo,hhi,hr,hδ'⟩ := hs
  obtain ⟨hT1,hN⟩ := max_le_iff.mp hn'
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hn : (n:ℝ) = T^3 := (cube_scale n).2.1
  let R := W*(m:ℝ)^3/4
  obtain ⟨E,he,hprob,hE⟩ := pack_success (n := n) (P := LocalBlock n T A L d γ η β R)
    hL hd (le_refl W) hm hlo hq (fun p => hlocal n T R p hT1 hN hn (by unfold R; positivity))
  obtain ⟨F,hf,hprob',hF⟩ := zone_max hT hn le_rfl hT le_rfl (by positivity : (0:ℝ) < m)
  have hf' : MeasurableSet F := region_le measurableSet_Ioc _ hf
  refine ⟨sampleTimes n ⁻¹' (F ∩ E),measurable_sampleTimes n (hf'.inter he),?_,?_⟩
  · rw [← preimage_compl]
    refine (hfail n hn0 _ (hf'.inter he).compl).trans (le_trans ?_ hδ')
    rw [compl_inter]
    exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hprob' hprob))
      (by have := zero_lt_one.trans_le hC; positivity)
  · rintro X ⟨hfX,heX⟩
    obtain ⟨s,hcard,hlocal',hdis⟩ := hE _ heX
    refine ⟨s,le_trans ?_ hcard,hdis,?_⟩
    · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hhi hq.le]
    intro p hp
    apply (hlocal' p hp).extend hA hL hd
    have hosc := hF _ hfX
    rw [sub_zero, batchZ_sample] at hosc
    intro s hs t ht'
    refine (abs_sub_le _ (blockCenter X T 0) _).trans ?_
    rw [abs_sub_comm (blockCenter X T 0)]
    exact (add_le_add (hosc s hs) (hosc t ht')).trans (by rw [← two_mul]; exact hr)

/-- Part 2 of the bin-count theorem for the linear density. Simultaneously
for all sufficiently fine grids, all ties, and all unrestricted near-fits. -/
theorem occupied_lower :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ WithHighProbability (fun _ X => LargeCounts X D c) := by
  obtain ⟨η,β,hη,hβ,hcore⟩ := core_law
  obtain ⟨A,hA,hlaw⟩ := block_law
  let L := 100*(A+131)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨d,ρ,γ,a⟩ := buffer_params hη (show 1 ≤ A+131 by linarith) (le_refl L)
  obtain ⟨α,hα,hf⟩ := block_frequency hA hL a.hd
    (hlaw L d γ η β hL a.hd a.tube (hcore d a.hd a.hd1))
  exact lower_of_tube_frequency hA a hβ hα hf

end OracleCount

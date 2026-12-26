module

public import PilotCv.Slope
public import GridPilot.Main
public import PilotFine.Kernel

/-! # The cross-validated pilot on grids

Theorem 1 and Theorem 2(b) of notes/grid-pilots.md for the reflected Gaussian kernel estimate with a
bandwidth from least-squares cross-validation. The hypotheses are on f and on the grid only. All
statements hold for all minimizers of the criterion at once. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PilotCv
open GeneralPilot KernelSlope GridPilot SharpRisk GridGeneral PilotFine
variable {f : ℝ → ℝ} {G : ℕ → ℕ} {l : ℝ}

/-- **The slope of the cross-validated pilot is consistent**, for every density in H¹[0,1]. -/
theorem cv_slopeConsistent (h : H1Density f) {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hbh : ∀ n X, CvMin X (bh n X)) : SlopeConsistent f fun n X => kernelPilot (bh n X) X := by
  have hJ : ∀ᶠ n : ℕ in atTop, 1 * (n:ℝ)^(1/3:ℝ) ≤ (⌈(n:ℝ)^(1/3:ℝ)⌉₊ : ℕ) :=
    Eventually.of_forall fun n => by rw [one_mul]; exact Nat.le_ceil _
  obtain ⟨r, ν, hS⟩ := cv_condS (J := fun n => ⌈(n:ℝ)^(1/3:ℝ)⌉₊) h one_pos hJ hbh
  exact ⟨fun n X => (kernelPilot_contDiff (hbh n X).pos X).continuous.continuousOn,
    fun _ hη => hS.variation h (blocks_pos one_pos hJ)
      (fun n X => kernelPilot_deriv_memLp (hbh n X).pos X) hη⟩

/-- **On a critical grid the cross-validated pilot has the cuts and the count of the oracle.** With
probability tending to one this holds for all minimizers of the criterion and all best fits. -/
theorem cv_cuts (h : H1Density f) (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => iidLaw (densLaw f) n {X | ∃ b, CvMin X b ∧ ∃ B C,
      GridFit (kernelPilot b X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((cutDiff (G n) B C : ℝ) ≤ ε * occupied X C ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)}) atTop (𝓝 0) :=
  all_minimizers (Q := fun n X b => Off f (kernelPilot b X) X (G n) ε) fun _ hbh =>
    pilot_critical h (cv_slopeConsistent h hbh) hz hne hl hG hε

/-- **The limit of the count on a critical grid**, also for the uniform density. There the limit is 0,
and the pilot has o(G) bins, like the oracle. -/
theorem cv_limit (h : H1Density f) (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    let Ψ := ∫ x in (0:ℝ)..1, {x | deriv f x ≠ 0}.indicator
      (fun x => psi (deriv f x ^ 2 / (l^3 * f x))) x
    Tendsto (fun n => iidLaw (densLaw f) n {X | ∃ b, CvMin X b ∧ ∃ B C,
      GridFit (kernelPilot b X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((cutDiff (G n) B C : ℝ) ≤ ε * G n ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * G n ∧
        |(occupied X B : ℝ) / G n - Ψ| ≤ ε ∧ |(occupied X C : ℝ) / G n - Ψ| ≤ ε)}) atTop (𝓝 0) :=
  all_minimizers fun _ hbh => pilot_critical_limit h (cv_slopeConsistent h hbh) hz hl hG hε

/-- **On coarser grids** almost all grid points are knots, if f' ≠ 0 almost everywhere. -/
theorem cv_coarse (h : H1Density f) (hs : volume {x ∈ Icc (0:ℝ) 1 | deriv f x = 0} = 0)
    (hG : Tendsto G atTop atTop)
    (hG0 : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => iidLaw (densLaw f) n {X | ∃ b, CvMin X b ∧ ∃ B C,
      GridFit (kernelPilot b X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((uncut (G n) B : ℝ) ≤ ε * G n ∧ (uncut (G n) C : ℝ) ≤ ε * G n ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)}) atTop (𝓝 0) :=
  all_minimizers fun _ hbh => pilot_coarse h (cv_slopeConsistent h hbh) hs hG hG0 hε

/-! ### Finer grids -/

/-- The cross-validated pilots at the sample X. -/
def cvPilots {n : ℕ} (X : Fin n → ℝ) : Set (ℝ → ℝ) :=
  (fun b => kernelPilot b X) '' {b | CvMin X b}

/-- The hypotheses of `pilot_upper_probability`, for all cross-validated pilots at once. -/
theorem cv_near (h : H1Density f) : ∃ (r : ℕ → ℝ → ℝ) (dn : ℕ → ℕ)
    (a : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℝ),
    (∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ)) ∧
    (∀ n, MemLp (r n) 2 unitVol) ∧ (∀ᶠ n in atTop, ∫ x in (0:ℝ)..1, r n x ^ 2 ≤ 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop, (iidLaw (densLaw f) n).real
      {X | ¬ (∑ i ∈ Finset.range (2^dn n), a n X i ^ 2 ≤ K*2^dn n ∧
        ∀ p ∈ cvPilots X, SlopeNear f p (r n) (dn n) (a n X))} ≤ ε := by
  have := h.prob
  have hdep (n : ℕ) : ∃ d : ℕ, 0 < n → (n:ℝ)^(1/3:ℝ) ≤ 2^d ∧ (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) := by
    by_cases hn : 0 < n
    · obtain ⟨d, hd⟩ := exists_depth hn
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose dn hdn using hdep
  have hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn => hdn n hn
  obtain ⟨b₁, b₂, r, h1, h2, h3, h4, -, r2, r3, r4⟩ := cv_slope_range h
  refine ⟨r, dn, fun n X => blockSup (dn n) (noiseSup f (b₁ n) (b₂ n) X), hd, r2,
    r3.eventually_le_const one_pos, fun ε hε => ⟨1, ?_⟩⟩
  have h5 := h4.add (noise_small (J := fun n => 2^dn n) h h1 h2 h3 one_pos
    (hd.mono fun n hn => by rw [one_mul]; push_cast; exact hn.1) one_pos)
  rw [add_zero] at h5
  filter_upwards [r4, (ENNReal.tendsto_nhds_zero.mp h5) _ (ENNReal.ofReal_pos.mpr hε)] with n k1 k2
  refine ENNReal.toReal_le_of_le_ofReal hε.le
    (((measure_mono fun X hX => ?_).trans (measure_union_le _ _)).trans k2)
  by_contra h6
  simp only [mem_union, not_or] at h6
  obtain ⟨h7, h8⟩ := blockSup_spec zero_le_one (not_lt.mp h6.2)
  refine hX ⟨h7, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have hbr : b ∈ Icc (b₁ n) (b₂ n) := by
    by_contra h9; exact h6.1 ⟨b, hb, h9⟩
  refine ⟨kernelPilot_ac hb.pos X, ?_⟩
  filter_upwards [k1, error_deriv h hb.pos X, ae_restrict_mem measurableSet_Ioc] with x h9 h10 h11
  rw [h10]
  exact (slope_bound h (h1 n) hbr X (h9 b hb.pos hbr.2)).trans (add_le_add le_rfl (h8 x h11))

/-- **The upper bound on fine grids.** If f > 0 on [0,1] the best fits to the cross-validated pilot
have O_P(n^(4/15) G^(1/5)) occupied bins, uniformly for n^(1/3) ≤ G ≤ E n^(3/4). The density may be
uniform. -/
theorem cv_upper (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
      (iidLaw (densLaw f) n).real {X | ∃ b, CvMin X b ∧
        C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) < gridMaxOf (kernelPilot b X) G X} ≤ ε := by
  obtain ⟨r, dn, a, h1, h2, h3, h4⟩ := cv_near h
  simpa only [cvPilots, mem_image, mem_ofPred_eq, exists_exists_and_eq_and] using
    pilot_upper_probability (pil := fun n X => cvPilots X) h h0 E h1 h2 h3 h4 hε

/-- **At most a constant times the count of the oracle**, if f > 0 on [0,1] is not uniform. -/
theorem cv_vs_oracle (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
      (iidLaw (densLaw f) n).real {X | ∃ b, CvMin X b ∧
        C*gridMinOf f G X < gridMaxOf (kernelPilot b X) G X} ≤ ε := by
  obtain ⟨r, dn, a, h1, h2, h3, h4⟩ := cv_near h
  simpa only [cvPilots, mem_image, mem_ofPred_eq, exists_exists_and_eq_and] using
    pilot_vs_oracle (pil := fun n X => cvPilots X) h h0 hne h1 h2 h3 h4 hε

end OracleCount.PilotCv

module

public import SquareRisk.Facts.Cut

/-! # Fact (F1): few points have a large roughness

`Flat g 0 1 K x` says that the roughness of g at x is at most K. The other points have measure at
most 5 V K^(-p). So a bound φ(k) at the points of roughness at most 8^k has a finite integral, if
φ(k+1) 8^(-kp) has a finite sum. -/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {g : ℝ → ℝ} {p V K : ℝ}

/-- A steep interval is short, for the order p. -/
theorem steep_term {L b : ℝ} (hp : 0 < p) (hK : 0 < K) (hL : 0 < L) (h : K^2 * L^3 ≤ b) :
    L ≤ K ^ (-p) * ((b/L) ^ (p/2) * L ^ (1-p)) := by
  have h1 : (K*L)^2 ≤ b/L := by rw [le_div_iff₀ hL]; linarith
  have h2 : ((K*L)^2) ^ (p/2) ≤ (b/L) ^ (p/2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow hK.le hL.le] at h2
  rw [show ((2:ℕ):ℝ)*(p/2) = p by push_cast; ring] at h2
  calc L = K^(-p) * (K^p * L^p * L^(1-p)) := by
        rw [mul_assoc (K^p), ← Real.rpow_add hL, ← mul_assoc, ← Real.rpow_add hK]; simp
    _ ≤ _ := by gcongr

/-- **The points with a large roughness**, by Vitali's covering lemma. -/
theorem steep_measure_p (hV : RoughLE g p V) (hp : 0 < p) (hK : 0 < K) :
    volume {x | x ∈ Ioo (0:ℝ) 1 ∧ ¬ Flat g 0 1 K x} ≤ ENNReal.ofReal (5 * K ^ (-p) * V) := by
  let t : Set (ℝ × ℝ) := {I | 0 ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ 1 ∧ K^2 * (I.2-I.1)^3 < bias g I.1 I.2}
  have hb (I : ℝ × ℝ) : closedBall ((I.1+I.2)/2) ((I.2-I.1)/2) = Icc I.1 I.2 := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
  obtain ⟨u, hut, hd, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t
    (fun I => (I.1+I.2)/2) (fun I => (I.2-I.1)/2) 1
    (fun I hI => by have := hI.1; have := hI.2.2.1; linarith) 5 (by norm_num)
  have hu : u.Countable := hd.countable_of_nonempty_interior fun I hI => by
    rw [hb, interior_Icc]; exact nonempty_Ioo.mpr (hut hI).2.1
  have hsub : {x | x ∈ Ioo (0:ℝ) 1 ∧ ¬ Flat g 0 1 K x} ⊆
      ⋃ I ∈ u, closedBall ((I.1+I.2)/2) (5*((I.2-I.1)/2)) := by
    rintro x ⟨_, hx⟩
    simp only [Flat, not_forall, not_le] at hx
    obtain ⟨l, r, h1, h2, h3, h4, h5, h6⟩ := hx
    obtain ⟨I, hI, hJ⟩ := hcov (l, r) ⟨h1, h2, h3, h6⟩
    rw [hb] at hJ
    exact mem_biUnion hI (hJ ⟨h4, h5⟩)
  refine (measure_mono hsub).trans ((measure_biUnion_le volume hu _).trans ?_)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hmem : ∀ I ∈ s.map (Function.Embedding.subtype _), I ∈ u := by
    intro I hI
    obtain ⟨J, _, rfl⟩ := Finset.mem_map.mp hI
    exact J.2
  have hF : Family (s.map (Function.Embedding.subtype _)) := by
    refine ⟨fun I hI => ?_, fun I hI J hJ hIJ => ?_⟩
    · have := hut (hmem I hI)
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · have := hd (hmem I hI) (hmem J hJ) hIJ
      simp only [Function.onFun, hb] at this
      exact this.mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have h1 := hV _ hF
  rw [Finset.sum_map] at h1
  simp only [Real.volume_closedBall]
  rw [← ENNReal.ofReal_sum_of_nonneg fun I _ => by
    have := (hut I.2).2.1; linarith]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ I ∈ s, 2 * (5 * ((I.1.2 - I.1.1)/2))
      ≤ ∑ I ∈ s, 5 * K ^ (-p) * ((bias g I.1.1 I.1.2 / (I.1.2 - I.1.1)) ^ (p/2) *
          (I.1.2 - I.1.1) ^ (1-p)) := by
        refine Finset.sum_le_sum fun I _ => ?_
        have h2 := hut I.2
        have := steep_term hp hK (sub_pos.mpr h2.2.1) h2.2.2.2.le
        linarith
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Integrals over the shells.** -/
theorem shell (hV : RoughLE g p V) (hp : 0 < p) {φ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ φ k)
    (hs : Summable fun k : ℕ => φ (k+1) * ((8:ℝ)^(-p))^k) :
    ∃ Φ : ℝ → ℝ≥0∞, Measurable Φ ∧ ∫⁻ x, Φ x ∂unitVol ≠ ⊤ ∧
      ∀ᵐ x ∂unitVol, ∃ k : ℕ, Flat g 0 1 (8^k) x ∧ ENNReal.ofReal (φ k) ≤ Φ x := by
  have hV0 : 0 ≤ V := by simpa using hV ∅ family_empty
  let E : ℕ → Set ℝ := fun k => {x | x ∈ Ioo (0:ℝ) 1 ∧ ¬ Flat g 0 1 (8^k) x}
  have hq : (8:ℝ)^(-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hE (k : ℕ) : volume (E k) ≤ ENNReal.ofReal (5 * ((8:ℝ)^(-p))^k * V) := by
    have := steep_measure_p hV hp (K := 8^k) (by positivity)
    have e : ((8:ℝ)^k)^(-p) = ((8:ℝ)^(-p))^k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    rwa [e] at this
  have hm (k : ℕ) : Measurable ((toMeasurable volume (E k)).indicator
      fun _ => ENNReal.ofReal (φ (k+1))) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  refine ⟨fun x => ENNReal.ofReal (φ 0) + ∑' k, (toMeasurable volume (E k)).indicator
    (fun _ => ENNReal.ofReal (φ (k+1))) x, measurable_const.add (Measurable.tsum hm), ?_, ?_⟩
  · have : IsFiniteMeasure unitVol := by rw [unitVol]; infer_instance
    rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_tsum fun k => (hm k).aemeasurable]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _), ?_⟩
    refine ne_top_of_le_ne_top (hs.mul_left (5*V)).tsum_ofReal_ne_top
      (tsum_le_tsum fun k => ?_)
    rw [lintegral_indicator_const (measurableSet_toMeasurable _ _)]
    calc _ ≤ ENNReal.ofReal (φ (k+1)) * ENNReal.ofReal (5 * ((8:ℝ)^(-p))^k * V) := by
          gcongr
          exact (Measure.restrict_apply_le _ _).trans ((measure_toMeasurable _).trans_le (hE k))
      _ = _ := by rw [← ENNReal.ofReal_mul (h0 _)]; congr 1; ring
  · have hN : volume (⋂ k, E k) = 0 := by
      have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (5 * ((8:ℝ)^(-p))^k * V)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul 5).mul_const V
        simpa using ENNReal.tendsto_ofReal this
      exact le_antisymm (ge_of_tendsto h1 (Eventually.of_forall fun k =>
        (measure_mono (iInter_subset _ k)).trans (hE k))) zero_le
    have h2 : ∀ᵐ x ∂unitVol, x ∉ ⋂ k, E k := ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hN)
    filter_upwards [h2, ae_Ioo] with x hx hx1
    have h3 : ∃ k : ℕ, Flat g 0 1 (8^k) x := by
      by_contra h
      exact hx (mem_iInter.mpr fun k => ⟨hx1, not_exists.mp h k⟩)
    classical
    refine ⟨Nat.find h3, Nat.find_spec h3, ?_⟩
    rcases hk : Nat.find h3 with _ | k
    · exact le_self_add
    · have h4 : x ∈ toMeasurable volume (E k) :=
        subset_toMeasurable _ _ ⟨hx1, Nat.find_min h3 (by omega)⟩
      refine le_trans ?_ (le_trans (le_tsum _ k) le_add_self)
      rw [indicator_of_mem h4]

end OracleCount.SquareRisk.Facts

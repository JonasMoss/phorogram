module

public import SharpCount.ThinFlat
public import SharpCount.PerturbedSum

/-! # Steep and flat pieces of an interval

The interval [l,r] is cut into finitely many pieces on which f' is close to one number each. The
pieces with a number of size at least c form an atlas. They contain few zeros of f'. The other
pieces contain few points with f' ≠ 0, and the constant of the risk over them is small. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {l r : ℝ}

/-- Small nonzero slopes are rare. -/
theorem small_slopes (hg : Measurable g) (l r : ℝ) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ≤ c₀, volume.real {x ∈ Icc l r | 0 < |g x| ∧ |g x| < c} ≤ ϱ := by
  let S (n : ℕ) : Set ℝ := {x ∈ Icc l r | 0 < |g x| ∧ |g x| < 1/((n:ℝ)+1)}
  have hga : Measurable fun x => |g x| := continuous_abs.measurable.comp hg
  have hS (n) : MeasurableSet (S n) := measurableSet_Icc.inter
    ((measurableSet_lt measurable_const hga).inter (measurableSet_lt hga measurable_const))
  have hanti : Antitone S := fun i j hij x hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le (by
    have : (i:ℝ) ≤ j := by exact_mod_cast hij
    gcongr)⟩
  have hfin (n) : volume (S n) ≠ ⊤ := measure_ne_top_of_subset (fun x hx => hx.1)
    (by simp : volume (Icc l r) ≠ ⊤)
  have h := tendsto_measure_iInter_atTop (fun n => (hS n).nullMeasurableSet) hanti ⟨0, hfin 0⟩
  have he : ⋂ n, S n = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have hx := mem_iInter.mp hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hx 0).2.1
    exact (hx n).2.2.not_gt hn
  rw [he, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const (ENNReal.ofReal_pos.mpr hϱ)).exists
  refine ⟨1/((n:ℝ)+1), by positivity, fun c hc => ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal hϱ.le ((measure_mono fun x hx => ?_).trans hn.le)
  exact ⟨hx.1, hx.2.1, hx.2.2.trans_le hc⟩

/-- Markov's inequality on one piece. -/
theorem piece_markov (hi : Integrable g) {p : ℝ × ℝ} (hp : p.1 < p.2) {c : ℝ} (hc : 0 < c)
    (α : ℝ) : volume.real {x ∈ Icc p.1 p.2 | c ≤ |g x - α|} ≤
      (∫ x in p.1..p.2, |g x - α|)/c := by
  have h1 : IntegrableOn (fun x => |g x - α|) (Icc p.1 p.2) :=
    (hi.integrableOn.sub (integrableOn_const (by simp))).abs
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Icc p.1 p.2))
    (Eventually.of_forall fun x => abs_nonneg (g x - α)) h1 c
  have h3 : volume.real {x ∈ Icc p.1 p.2 | c ≤ |g x - α|} ≤
      (volume.restrict (Icc p.1 p.2)).real {x | c ≤ |g x - α|} := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    refine le_trans (le_of_eq ?_) (Measure.le_restrict_apply _ _)
    congr 1; ext x; exact and_comm
  rw [intervalIntegral.integral_of_le hp.le, ← integral_Icc_eq_integral_Ioc, le_div_iff₀ hc]
  nlinarith

/-- **Steep and flat pieces.** -/
theorem exists_split (hD : Dens f g) (hgm : Measurable g) (hgi : Integrable g) (hl : 0 ≤ l)
    (hlr : l < r) (hr : r ≤ 1) {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ c : ℝ, 0 < c ∧ ∀ ς : ℝ, 0 < ς →
      ∃ (I : Finset (ℝ × ℝ)) (α : ℝ × ℝ → ℝ), Family I ∧ cover I = Icc l r ∧
        ∑ p ∈ I, (∫ x in p.1..p.2, |g x - α p|) ≤ ς ∧
        volume.real {x ∈ cover (steepPieces I α c) | g x = 0} ≤ ϱ ∧
        volume.real {x ∈ cover (flatPieces I α c) | g x ≠ 0} ≤ ϱ ∧
        ∫ x in cover (flatPieces I α c), (f x * |g x|)^(2/3:ℝ) ≤ ϱ := by
  classical
  obtain ⟨hi, hhi⟩ := (isCompact_Icc.image hD.cont).bddAbove (s := f '' Icc (0:ℝ) 1)
  have hhi' (x) (hx : x ∈ Icc (0:ℝ) 1) : f x ≤ hi := hhi ⟨x, hx, rfl⟩
  have hi0 : 0 ≤ hi := (hD.nonneg 0).trans (hhi' 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨c₀, hc₀, hsm⟩ := small_slopes hgm l r (half_pos hϱ)
  let y := min 1 (ϱ/2)
  have hy : 0 < y := by positivity
  let c := min (c₀/2) (y^2/(2*(hi+1)))
  have hc : 0 < c := by positivity
  have hc1 : 2*c ≤ c₀ := by have := min_le_left (c₀/2) (y^2/(2*(hi+1))); linarith
  have hc2 : (hi*(2*c))^(2/3:ℝ) ≤ ϱ/2 := by
    have h1 : c ≤ y^2/(2*(hi+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : hi*(2*c) ≤ y^2 := by nlinarith
    calc (hi*(2*c))^(2/3:ℝ) ≤ (y^2)^(2/3:ℝ) := by gcongr
      _ = y^(4/3:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
      _ ≤ y^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hy (min_le_left _ _) (by norm_num)
      _ ≤ ϱ/2 := by rw [Real.rpow_one]; exact min_le_right _ _
  refine ⟨c, hc, fun ς₀ hς₀ => ?_⟩
  let K := 1/c + 2*hi
  have hK : 0 < K := by positivity
  let ς := min ς₀ (ϱ/(2*K))
  have hς : 0 < ς := by positivity
  have hςK : K*ς ≤ ϱ/2 := by
    have h1 : ς ≤ ϱ/(2*K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hςc : ς/c ≤ ϱ/2 := by
    refine le_trans ?_ hςK
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hς.le
  have hs : Family {((l,r) : ℝ × ℝ)} := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
    · rw [Finset.mem_singleton] at hp; subst hp; exact ⟨hl, hlr, hr⟩
    · rw [Finset.mem_singleton] at hp hq; exact (hpq (hp.trans hq.symm)).elim
  obtain ⟨I, α, hI, hcov, -, hdev⟩ := exists_pieces hs hgi hς
  have hcov' : cover I = Icc l r := by rw [hcov]; simp [cover]
  let v (p : ℝ × ℝ) := ∫ x in p.1..p.2, |g x - α p|
  have hv (p) (hp : p ∈ I) : 0 ≤ v p :=
    intervalIntegral.integral_nonneg_of_forall (hI.mem p hp).2.1.le fun _ => abs_nonneg _
  have hsub (J : Finset (ℝ × ℝ)) (hJ : J ⊆ I) : ∑ p ∈ J, v p ≤ ς :=
    (Finset.sum_le_sum_of_subset_of_nonneg hJ fun p hp _ => hv p hp).trans hdev
  -- the points far from the number of their piece
  let D (J : Finset (ℝ × ℝ)) : Set ℝ := ⋃ p ∈ J, {x ∈ Icc p.1 p.2 | c ≤ |g x - α p|}
  have hDf (J) : volume (D J) ≠ ⊤ := by
    refine ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun p _ => ?_)).ne
    exact (measure_mono (show {x ∈ Icc p.1 p.2 | c ≤ |g x - α p|} ⊆ Icc p.1 p.2 from
      fun x hx => hx.1)).trans_lt (by simp : volume (Icc p.1 p.2) < ⊤)
  have hDv (J) (hJ : J ⊆ I) : volume.real (D J) ≤ ϱ/2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ p ∈ J, v p/c :=
          Finset.sum_le_sum fun p hp => piece_markov hgi (hI.mem p (hJ hp)).2.1 hc _
      _ = (∑ p ∈ J, v p)/c := by rw [Finset.sum_div]
      _ ≤ ς/c := by have := hsub J hJ; gcongr
      _ ≤ _ := hςc
  refine ⟨I, α, hI, hcov', hdev.trans (min_le_left _ _), ?_, ?_, ?_⟩
  · refine (measureReal_mono (fun x hx => ?_) (hDf (steepPieces I α c))).trans
      ((hDv _ (Finset.filter_subset _ _)).trans (by linarith))
    obtain ⟨p, hp, hxp⟩ := mem_cover.mp hx.1
    refine mem_iUnion₂.mpr ⟨p, hp, hxp, ?_⟩
    rw [hx.2, zero_sub, abs_neg]
    exact (Finset.mem_filter.mp hp).2
  · have hfin : volume {x ∈ Icc l r | 0 < |g x| ∧ |g x| < 2*c} ≠ ⊤ :=
      measure_ne_top_of_subset (fun x hx => hx.1) (by simp : volume (Icc l r) ≠ ⊤)
    refine (measureReal_mono (s₂ := {x ∈ Icc l r | 0 < |g x| ∧ |g x| < 2*c} ∪
      D (flatPieces I α c)) (fun x hx => ?_)
      (measure_union_ne_top hfin (hDf _))).trans ((measureReal_union_le _ _).trans ?_)
    · obtain ⟨p, hp, hxp⟩ := mem_cover.mp hx.1
      obtain ⟨hpI, hpc⟩ := Finset.mem_filter.mp hp
      by_cases h1 : |g x| < 2*c
      · exact .inl ⟨by rw [← hcov']; exact mem_cover.mpr ⟨p, hpI, hxp⟩, abs_pos.mpr hx.2, h1⟩
      · refine .inr (mem_iUnion₂.mpr ⟨p, hp, hxp, ?_⟩)
        have := abs_sub_abs_le_abs_sub (g x) (α p)
        linarith [not_lt.mp h1, not_le.mp hpc]
    · linarith [hsm (2*c) hc1, hDv (flatPieces I α c) (Finset.filter_subset _ _)]
  · set F := flatPieces I α c with hF
    have hFf : Family F := hI.filter _
    have hu0 (x : ℝ) : 0 ≤ (f x * |g x|)^(2/3:ℝ) :=
      Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _
    have hpt (p) (hp : p ∈ F) (x) (hx : x ∈ Icc p.1 p.2) :
        (f x * |g x|)^(2/3:ℝ) ≤ ϱ/2 + K*|g x - α p| := by
      obtain ⟨hpI, hpc⟩ := Finset.mem_filter.mp hp
      have hm := hI.mem p hpI
      have hfx := hhi' x ⟨hm.1.trans hx.1, hx.2.trans hm.2.2⟩
      have hf0 := hD.nonneg x
      have hd := abs_nonneg (g x - α p)
      rcases le_or_gt (|g x|) (2*c) with h1 | h1
      · have : (f x * |g x|)^(2/3:ℝ) ≤ (hi*(2*c))^(2/3:ℝ) := by gcongr
        have := mul_nonneg hK.le hd
        linarith
      · have h2 := abs_sub_abs_le_abs_sub (g x) (α p)
        have h3 : c ≤ |g x - α p| := by linarith [not_le.mp hpc]
        have h4 : |g x| ≤ 2*|g x - α p| := by linarith [not_le.mp hpc]
        have h5 : f x * |g x| ≤ hi*(2*|g x - α p|) := by gcongr
        have h6 : (f x * |g x|)^(2/3:ℝ) ≤ 1 + f x * |g x| := by
          have h0 : 0 ≤ f x * |g x| := by positivity
          rcases le_total (f x * |g x|) 1 with h | h
          · linarith [Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)]
          · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
            rw [Real.rpow_one] at this; linarith
        have h7 : 1 ≤ 1/c*|g x - α p| := by
          rw [one_div_mul_eq_div, le_div_iff₀ hc]; linarith
        have e : K*|g x - α p| = 1/c*|g x - α p| + hi*(2*|g x - α p|) := by simp only [K]; ring
        linarith
    have hbi (p) : IntervalIntegrable (fun x => ϱ/2 + K*|g x - α p|) volume p.1 p.2 :=
      intervalIntegrable_const.add
        ((hgi.intervalIntegrable.sub intervalIntegrable_const).abs.const_mul K)
    have hum : Measurable fun x => (f x * |g x|)^(2/3:ℝ) :=
      (hD.cont.measurable.mul (continuous_abs.measurable.comp hgm)).pow_const _
    have hui : IntegrableOn (fun x => (f x * |g x|)^(2/3:ℝ)) (Icc 0 1) := by
      have h1 : Integrable (fun x => 1 + hi*|g x|) (volume.restrict (Icc (0:ℝ) 1)) :=
        (integrable_const _).add (hgi.integrableOn.abs.const_mul hi)
      refine h1.mono' hum.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_of_nonneg (hu0 x)]
      have h0 : 0 ≤ f x * |g x| := mul_nonneg (hD.nonneg x) (abs_nonneg _)
      have h2 : f x * |g x| ≤ hi*|g x| := mul_le_mul_of_nonneg_right (hhi' x hx) (abs_nonneg _)
      rcases le_total (f x * |g x|) 1 with h | h
      · linarith [Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)]
      · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
        rw [Real.rpow_one] at this; linarith
    rw [← hFf.sum_integral_eq hui]
    have hterm (p) (hp : p ∈ F) : ∫ x in p.1..p.2, (f x * |g x|)^(2/3:ℝ) ≤
        ϱ/2*(p.2-p.1) + K*v p := by
      have hm := hFf.mem p hp
      refine (intervalIntegral.integral_mono_on hm.2.1.le ?_ (hbi p) (hpt p hp)).trans_eq ?_
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hm.2.1.le).mpr
          (hui.mono_set (Icc_subset_Icc hm.1 hm.2.2))
      · rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hgi.intervalIntegrable.sub intervalIntegrable_const).abs.const_mul K),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
        ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hFf.sum_length (half_pos hϱ).le
    have h2 := mul_le_mul_of_nonneg_left (hsub F (Finset.filter_subset _ _)) hK.le
    linarith

end OracleCount.SharpCount

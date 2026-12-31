module

public import SlopeNeeded.Rules
import Mathlib.Tactic

/-! # Consistency of the slope is necessary and sufficient

`enough`: if sₙ → f' in L² in probability, then the fits to sₙ with a slowly growing bound on the bins
are sharp. `slope_iff`: if f' ≠ 0 almost everywhere and the slopes are tight in L², then this is also
necessary. -/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule PilotFine GeneralPilot SharpRisk SlopeRule

variable {f : ℝ → ℝ} {δ η : ℝ} {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}

/-- There are partitions with short bins. -/
theorem exists_fine {w : ℝ} (hw : 0 < w) : ∃ B, Short w B := by
  let X : Fin 0 → ℝ := fun _ => 0
  obtain ⟨C, hC⟩ := fit_equal (X := X) (w := w) (ϱ := 0) (u := 0) (v := 1) (Φ := fun _ => 0)
    continuous_const (h := min w 1) (lt_min hw one_pos) (by simp)
    fun l r _ _ h1 h2 => by
      have h0 : 0 < min w 1 := lt_min hw one_pos
      refine ⟨by linarith, h2.trans (min_le_left _ _), 0, 0, le_rfl, le_rfl, by simp, by simp, ?_⟩
      simp [massErr, prim, sampleMass]
  exact ⟨C, ⟨hC.patch.proper, hC.patch.knots, hC.patch.sep, hC.patch.covers⟩, hC.short⟩

/-- Convergence in probability to zero with a rate. -/
theorem exists_level (h : H1Density f) {Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hY : ∀ η > 0, Likely f fun n X => Y n X ≤ η) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ Likely f fun n X => Y n X ≤ ε n := by
  have := sampleLaw_prob h
  let S (n : ℕ) : Set ℝ := {e | 0 ≤ e ∧ (sampleLaw f n).real {X | ¬ Y n X ≤ e} ≤ e}
  have hS (n) : (S n).Nonempty := ⟨1, zero_le_one, measureReal_le_one⟩
  have hb (n) : BddBelow (S n) := ⟨0, fun e he => he.1⟩
  have hex (n : ℕ) : ∃ e ∈ S n, e < sInf (S n) + 1/((n:ℝ)+1) :=
    exists_lt_of_csInf_lt (hS n) (lt_add_of_pos_right _ (by positivity))
  choose ε h1 h2 using hex
  have hlim : Tendsto ε atTop (𝓝 0) := by
    refine Metric.tendsto_atTop'.mpr fun ρ hρ => ?_
    have h3 := (hY (ρ/2) (half_pos hρ)).le (half_pos hρ)
    have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hρ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h3.and h4)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h5, h6⟩ := hN n (le_of_lt hn)
    have h7 : sInf (S n) ≤ ρ/2 := csInf_le (hb n) ⟨(half_pos hρ).le, h5⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h1 n).1]
    linarith [h2 n]
  exact ⟨ε, fun n => (h1 n).1, hlim,
    squeeze_zero (fun _ => measureReal_nonneg) (fun n => (h1 n).2) hlim⟩

/-- **A consistent slope is enough**, with a slowly growing bound on the bins. -/
theorem enough (h : H1Density f) (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    (hc : ∀ η > 0, Likely f fun n X => sqDist (s n X) (deriv f) ≤ η) :
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧ ∀ τ : ℕ → ℝ,
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) → ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
        (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
          SlopeFit X (β n/cbrt n) (s n X) (τ n) (B n X)) → Sharp f B := by
  classical
  have := sampleLaw_prob h
  obtain ⟨ε, hε0, hε, hεs⟩ := exists_level h hc
  obtain ⟨β, hβ, hβε⟩ := exists_grow hε (.of_forall hε0)
  refine ⟨β, hβ, fun τ hτ B hB η hη => likely_of fun ν hν => ?_⟩
  -- a slope that is always close to f', and a positive tolerance
  let s' (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := if sqDist (s n X) (deriv f) ≤ ε n then s n X else deriv f
  have hs' (n X) : MemLp (s' n X) 2 unitVol := by
    simp only [s']; split_ifs; exacts [hs n X, deriv_memLp h]
  have hd (n X) : sqDist (s' n X) (deriv f) ≤ ε n := by
    simp only [s']; split_ifs with hc
    · exact hc
    · simpa [sqDist] using hε0 n
  let τ' (n : ℕ) : ℝ := |τ n| + 1/((n:ℝ)+1)/(n:ℝ)^(2/3:ℝ)
  have hτ' : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ' n) atTop (𝓝 0) := by
    have h1 := hτ.abs.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [abs_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h2 : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
    simp only [τ']
    rw [mul_add, mul_div_cancel₀ _ h2.ne', abs_mul, abs_of_pos h2]
  have hη' : 0 < η*ν/4 := by positivity
  obtain ⟨β₀, -, H⟩ := slope_fits_cap h hs' (E := fun n _ => ε n) (.of_forall hd)
    (.of_forall fun n => integrable_const _) hτ' hη'
  obtain ⟨U, u1, u2, u3⟩ := H β (hβ.eventually_ge_atTop β₀) (by
    simpa only [integral_const, probReal_univ, one_smul] using hβε)
  obtain ⟨C, -, hC⟩ := oracle_risk h
  filter_upwards [u1, u2, u3, hB, oracle_lower h hη', likely_reg h, hεs.le (half_pos hν),
    eventually_ge_atTop 1, hβ.eventually_gt_atTop 0] with n u1 u2 u3 hB hlow hreg h1 hn hβn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
  have hio := (hC n hn).1
  have hw : 0 < β n/cbrt n := div_pos hβn (lt_of_lt_of_le one_pos (cbrt_ge_one hn))
  have hpos : 0 ≤ᵐ[sampleLaw f n] fun X => (n:ℝ)^(2/3:ℝ) * (U n X - oracleLoss f X) := by
    filter_upwards [u3, hreg] with X hU hX
    obtain ⟨A, hA⟩ := exists_slopeFit (τ := τ' n) hX.1 hX.2 (hs' n X) (by positivity) (exists_fine hw)
    exact mul_nonneg hp.le (sub_nonneg.mpr ((oracleLoss_le f X hA.1.1).trans (hU A hA)))
  have k1 := mul_meas_ge_le_integral_of_nonneg hpos ((u1.sub hio).const_mul _) η
  have k2 : ∫ X, (n:ℝ)^(2/3:ℝ) * (U n X - oracleLoss f X) ∂sampleLaw f n ≤ η*(ν/2) := by
    rw [integral_const_mul, integral_sub u1 hio, mul_sub]
    change limitRisk f - _ ≤ _ at hlow
    linarith
  have k3 := le_of_mul_le_mul_left (k1.trans k2) hη
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (t :=
    {X | ¬ sqDist (s n X) (deriv f) ≤ ε n} ∪
      {X | η ≤ (n:ℝ)^(2/3:ℝ) * (U n X - oracleLoss f X)}) ?_))
    ((measureReal_union_le _ _).trans (by linarith : _ ≤ ν))
  filter_upwards [u3, hB] with X hU hX hno
  by_cases hc : sqDist (s n X) (deriv f) ≤ ε n
  · right
    have e : s' n X = s n X := by simp only [s', hc, ite_true]
    have hτn : τ n ≤ τ' n := (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
    have k4 := hU (B n X) ⟨hX.1, fun A hA => by
      rw [e]; exact (hX.2 A hA).trans (add_le_add le_rfl hτn)⟩
    exact (not_le.mp hno).le.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)
  · exact .inl hc

/-- On a compact set convergence in measure on {f' ≠ 0} is convergence in L², if f' ≠ 0 almost
everywhere. -/
theorem compact_measure (h : H1Density f) (h0 : volume {x ∈ Ioc (0:ℝ) 1 | deriv f x = 0} = 0)
    {K : Set (Lp ℝ 2 unitVol)} (hK : IsCompact K) (hη : 0 < η) :
    ∃ δ > 0, ∃ ρ > 0, ∀ (s : ℝ → ℝ) (hs : MemLp s 2 unitVol), hs.toLp s ∈ K →
      volume.real (farSet f s δ) < ρ → sqDist s (deriv f) ≤ η := by
  have hfin (s : ℝ → ℝ) (δ : ℝ) : volume (farSet f s δ) ≠ ⊤ :=
    measure_ne_top_of_subset (fun x hx => hx.1) (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤)
  have hmono (s : ℝ → ℝ) {δ δ' : ℝ} (hd : δ' ≤ δ) :
      volume.real (farSet f s δ) ≤ volume.real (farSet f s δ') :=
    measureReal_mono (fun x hx => ⟨hx.1, hx.2.1, hd.trans hx.2.2⟩) (hfin _ _)
  have hf := deriv_memLp h
  refine hK.induction_on (p := fun U => ∃ δ > 0, ∃ ρ > 0, ∀ (s : ℝ → ℝ) (hs : MemLp s 2 unitVol),
    hs.toLp s ∈ U → volume.real (farSet f s δ) < ρ → sqDist s (deriv f) ≤ η) ?_
    (fun U V hUV hV => ?_) (fun U V hU hV => ?_) fun x _ => ?_
  · exact ⟨1, one_pos, 1, one_pos, fun s hs hsU => hsU.elim⟩
  · obtain ⟨δ, hδ, ρ, hρ, H⟩ := hV
    exact ⟨δ, hδ, ρ, hρ, fun s hs hsU => H s hs (hUV hsU)⟩
  · obtain ⟨δ, hδ, ρ, hρ, H⟩ := hU
    obtain ⟨δ', hδ', ρ', hρ', H'⟩ := hV
    refine ⟨min δ δ', lt_min hδ hδ', min ρ ρ', lt_min hρ hρ', fun s hs hsU hf => ?_⟩
    rcases hsU with hsU | hsU
    · exact H s hs hsU (((hmono s (min_le_left _ _)).trans_lt hf).trans_le (min_le_left _ _))
    · exact H' s hs hsU (((hmono s (min_le_right _ _)).trans_lt hf).trans_le (min_le_right _ _))
  · have hx := Lp.memLp x
    have ex : hx.toLp x = x := Lp.toLp_coeFn x hx
    by_cases hc : dist x (hf.toLp (deriv f)) < √η
    · refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hc)),
        1, one_pos, 1, one_pos, fun s hs hsU _ => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, ← sqrt_sqDist hs hf] at hsU
      exact (Real.sqrt_lt_sqrt_iff (sqDist_nonneg _ _)).mp hsU |>.le
    -- x differs from f' on a set of positive measure
    obtain ⟨δ, hδ, hv⟩ : ∃ δ > 0, volume.real (farSet f x δ) ≠ 0 := by
      by_contra! hno
      have h1 : ∀ᵐ y ∂unitVol, x y = deriv f y := by
        have h2 (k : ℕ) : volume (farSet f x (1/((k:ℝ)+1))) = 0 := by
          have := hno (1/((k:ℝ)+1)) (by positivity)
          rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at this
          exact this.resolve_right (hfin _ _)
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_iff.mpr ?_)
        refine measure_mono_null (t := {y ∈ Ioc (0:ℝ) 1 | deriv f y = 0} ∪
          ⋃ k : ℕ, farSet f x (1/((k:ℝ)+1))) (fun y hy => ?_)
          (measure_union_null h0 (measure_iUnion_null h2))
        simp only [mem_ofPred_eq, Classical.not_imp] at hy
        by_cases hy0 : deriv f y = 0
        · exact .inl ⟨hy.1, hy0⟩
        · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hy.2))
          exact .inr (mem_iUnion.mpr ⟨k, hy.1, hy0, hk.le⟩)
      refine hc ?_
      have h3 : hx.toLp x = hf.toLp (deriv f) := (MemLp.toLp_eq_toLp_iff hx hf).mpr h1
      rw [← ex, h3, dist_self]; exact Real.sqrt_pos.mpr hη
    have hv0 : 0 < volume.real (farSet f x δ) := lt_of_le_of_ne measureReal_nonneg hv.symm
    set ρ := volume.real (farSet f x δ)/2 with hρd
    have hρ : 0 < ρ := half_pos hv0
    have hr : 0 < √((δ/2)^2*ρ) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨Metric.ball x √((δ/2)^2*ρ), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr),
      δ/2, half_pos hδ, ρ, hρ, fun s hs hsU hsf => ?_⟩
    exfalso
    have h1 := far_cheb hs hx (δ/2)
    rw [ex, ← dist_eq_norm] at h1
    have h2 := pow_lt_pow_left₀ (Metric.mem_ball.mp hsU) dist_nonneg two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at h2
    have h3 := lt_of_mul_lt_mul_left (h1.trans_lt h2) (sq_nonneg (δ/2))
    have h4 : volume.real (farSet f x δ) ≤ volume.real (farSet f s (δ/2)) +
        unitVol.real {y | (δ/2)^2 ≤ (s y - x y)^2} := by
      have h5 : unitVol.real {y | (δ/2)^2 ≤ (s y - x y)^2} =
          volume.real ({y | (δ/2)^2 ≤ (s y - x y)^2} ∩ Ioc 0 1) :=
        measureReal_restrict_apply' measurableSet_Ioc
      rw [h5]
      refine (measureReal_mono (s₂ := farSet f s (δ/2) ∪
        ({y | (δ/2)^2 ≤ (s y - x y)^2} ∩ Ioc 0 1)) (fun y hy => ?_) (measure_union_ne_top
        (hfin _ _) (measure_ne_top_of_subset inter_subset_right (by simp)))).trans
        (measureReal_union_le _ _)
      obtain ⟨hy1, hy2, hy3⟩ := hy
      by_cases hc : δ/2 ≤ |s y - deriv f y|
      · exact .inl ⟨hy1, hy2, hc⟩
      · refine .inr ⟨?_, hy1⟩
        have := abs_sub_le (x y) (s y) (deriv f y)
        rw [abs_sub_comm (x y) (s y)] at this
        rw [mem_ofPred_eq, ← sq_abs (s y - x y)]
        exact pow_le_pow_left₀ (half_pos hδ).le (by linarith) 2
    linarith

/-- **Equivalence.** Let f' ≠ 0 almost everywhere, and let the slopes sₙ be tight in L². The fits to sₙ
with some slowly growing bound on the bins are sharp if and only if sₙ → f' in L², in probability. -/
theorem slope_iff (h : H1Density f) (h0 : volume {x ∈ Ioc (0:ℝ) 1 | deriv f x = 0} = 0)
    (hs : ∀ n X, MemLp (s n X) 2 unitVol) (ht : TightSlopes f hs) :
    (∀ η > 0, Likely f fun n X => sqDist (s n X) (deriv f) ≤ η) ↔
      ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧ ∀ τ : ℕ → ℝ,
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) → ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
          (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
            SlopeFit X (β n/cbrt n) (s n X) (τ n) (B n X)) → Sharp f B := by
  classical
  refine ⟨enough h hs, fun ⟨β, hβ, H⟩ η hη => ?_⟩
  have := sampleLaw_prob h
  let τ (n : ℕ) : ℝ := 1/((n:ℝ)+1)/(n:ℝ)^(2/3:ℝ)
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel₀ _ (by positivity)).symm
  let B (n : ℕ) (X : Fin n → ℝ) : Bins :=
    if hc : ∃ B, SlopeFit X (β n/cbrt n) (s n X) (τ n) B then hc.choose else ∅
  have hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      SlopeFit X (β n/cbrt n) (s n X) (τ n) (B n X) := by
    filter_upwards [likely_reg h, eventually_ge_atTop 1, hβ.eventually_gt_atTop 0] with n hreg hn hβn
    filter_upwards [hreg] with X hX
    have hc : ∃ B, SlopeFit X (β n/cbrt n) (s n X) (τ n) B :=
      exists_slopeFit hX.1 hX.2 (hs n X) (by have := hX.1; positivity)
        (exists_fine (div_pos hβn (lt_of_lt_of_le one_pos (cbrt_ge_one hn))))
    simp only [B, dite_eq_left hc]
    exact hc.choose_spec
  have hsharp := H τ hτ B hB
  refine likely_of fun ν hν => ?_
  obtain ⟨K, hK, hKs⟩ := ht (ν/2) (half_pos hν)
  obtain ⟨δ, hδ, ρ, hρ, hKf⟩ := compact_measure h h0 hK hη
  have htriv : Likely f fun _ _ => True := by simp [Likely]
  have key := needed (w := fun n _ => β n/cbrt n) h hs ht (fun b => htriv.mono h ?_)
    (fun η hη => htriv.mono h ?_) hsharp hδ hρ
  · filter_upwards [hKs, key.le (half_pos hν)] with n h1 h2
    refine (measureReal_mono (s₂ := {X | (hs n X).toLp (s n X) ∉ K} ∪
      {X | ¬ volume.real (farSet f (s n X) δ) < ρ}) fun X hX => ?_).trans
      ((measureReal_union_le _ _).trans (by linarith))
    by_contra hno
    simp only [mem_union, not_or, not_not, mem_ofPred_eq] at hno
    exact hX (hKf _ (hs n X) hno.1 hno.2)
  · filter_upwards [hβ.eventually_ge_atTop b] with n hn
    exact .of_forall fun X _ => div_le_div_of_nonneg_right hn (by unfold cbrt; positivity)
  · filter_upwards [hB, hτ.eventually_le_const hη, eventually_gt_atTop 0] with n hB hτ hn
    filter_upwards [hB] with X hX _
    refine ⟨hX.1, fun C hC => (hX.2 C hC).trans (add_le_add le_rfl ?_)⟩
    rwa [le_div_iff₀' (by positivity)]

end OracleCount.SlopeNeeded

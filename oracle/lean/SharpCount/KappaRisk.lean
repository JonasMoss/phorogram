module

public import SharpCount.KappaSandwich
public import SharpCount.KappaCompare
public import SharpRisk.Main
public import GeneralPilot.Excess

/-! # Means for the tube limit

The slack of the block comparison has a small mean, since the sum of the block optima and the
oracle loss have the same constant. The gains have second moments. The blocks inside an atlas miss
only a small part of its intervals. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g w : ℝ → ℝ} {n N T k : ℕ} {a θ : ℝ}

/-- The constant of the risk. -/
def riskC (f : ℝ → ℝ) : ℝ := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)

theorem riskC_nonneg (h : H1Density f) : 0 ≤ riskC f := by
  rw [riskC, ← ext_integral]
  exact mul_nonneg sharpC_nonneg (intervalIntegral.integral_nonneg_of_forall zero_le_one fun x =>
    Real.rpow_nonneg (mul_nonneg (h.dens.nonneg x) (abs_nonneg _)) _)

/-- **The mean of the slack.** -/
theorem slack_mean (h : H1Density f) (hT : 0 < T) (hk : 0 < k) {ε ς : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/3) (hς : 0 < ς) : ∀ᶠ n : ℕ in atTop, ∀ Err : (Fin n → ℝ) → ℝ,
      Integrable Err (sampleLaw f n) → (∫ X, Err X ∂sampleLaw f n) ≤ ς*(n:ℝ)^(1/3:ℝ) →
      Integrable (fun X => slack f X ε (blocks T n) (T*k) (Err X)) (sampleLaw f n) ∧
      (∫ X, slack f X ε (blocks T n) (T*k) (Err X) ∂sampleLaw f n) ≤
        (3*ε*riskC f + 4*ς)*(n:ℝ)^(1/3:ℝ) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have h1 := (oracle_tendsto h).eventually_lt_const (lt_add_of_pos_right (riskC f) hς)
  have hge : riskC f ≤ (∫ x in (0:ℝ)..1, modelRisk |(Ioc (0:ℝ) 1).indicator (deriv f) x|
      (ext f x) (1/k) (T*k)) / T := by
    rw [riskC, ← ext_integral]; exact mesh_ge h.dens hT hk
  have h2 := (blockSum_tendsto h.dens hT hk).eventually_const_lt
    (lt_of_lt_of_le (sub_lt_self (riskC f) hς) hge)
  obtain ⟨C, -, hC⟩ := oracle_risk h
  filter_upwards [h1, h2, eventually_gt_atTop 0] with n h1 h2 hn Err hErr hEm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have hN := blocks_pos hT hn
  rw [scaled_eq hn, div_lt_iff₀ ht] at h1
  rw [h.law_ext, lt_div_iff₀ ht] at h2
  have hb (J : ℕ) (hJ : J ∈ Finset.range (blocks T n)) :
      Integrable (fun X => blockOpt f X (blocks T n) (T*k) J) (sampleLaw f n) := by
    have := integrable_blockOpt h.dens hn hm (Finset.mem_range.mp hJ)
    rw [h.law_ext] at this
    exact this.congr (ae_of_all _ fun X => Ext.blockOpt_ext X (Finset.mem_range.mp hJ) hm)
  have i1 : Integrable (fun X => (1+3*ε)*(n*oracleLoss f X)) (sampleLaw f n) :=
    ((hC n hn).1.const_mul _).const_mul _
  have i2 : Integrable (fun X => ∑ J ∈ Finset.range (blocks T n),
      blockOpt f X (blocks T n) (T*k) J) (sampleLaw f n) := integrable_finsetSum _ hb
  have i3 : Integrable (fun X => (1+3*ε)*(n*oracleLoss f X) - ∑ J ∈ Finset.range (blocks T n),
      blockOpt f X (blocks T n) (T*k) J) (sampleLaw f n) := i1.sub i2
  refine ⟨i3.add hErr, ?_⟩
  unfold slack
  rw [integral_add i3 hErr, integral_sub i1 i2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ hb]
  have e : ∑ J ∈ Finset.range (blocks T n), ∫ X, blockOpt f X (blocks T n) (T*k) J
      ∂sampleLaw f n = ∑ J ∈ Finset.range (blocks T n),
        ∫ X, blockOpt (ext f) X (blocks T n) (T*k) J ∂sampleLaw f n :=
    Finset.sum_congr rfl fun J hJ => integral_congr_ae
      (ae_of_all _ fun X => (Ext.blockOpt_ext X (Finset.mem_range.mp hJ) hm).symm)
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ 1+3*ε)
  have h4 : (1+3*ε)*((riskC f + ς)*(n:ℝ)^(1/3:ℝ)) ≤
      (riskC f + 3*ε*riskC f + 2*ς)*(n:ℝ)^(1/3:ℝ) := by
    have : 3*ε*ς ≤ ς := by nlinarith
    calc _ = (riskC f + 3*ε*riskC f + ς + 3*ε*ς)*(n:ℝ)^(1/3:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ht.le
  linarith

/-- The squared deviation of the mean gain is integrable. -/
theorem gain_sq_integrable (h : H1Density f) (hT : 0 < T) (hk : 0 < k) (ha : 0 < a) (hθ : θ ≠ 0)
    (I : Finset (ℝ × ℝ × ℝ)) (n : ℕ) (hn : 0 < n) (c : ℝ) :
    Integrable (fun X => ((∑ J ∈ insideBlocks I (blocks T n),
      (tiltOpt a θ f X (blocks T n) (T*k) J - blockOpt f X (blocks T n) (T*k) J) / θ) /
        (n:ℝ)^(1/3:ℝ) - c)^2) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hN := blocks_pos hT hn
  have e (X : Fin n → ℝ) : ∑ J ∈ insideBlocks I (blocks T n),
      (tiltOpt a θ f X (blocks T n) (T*k) J - blockOpt f X (blocks T n) (T*k) J) / θ =
      ∑ J ∈ insideBlocks I (blocks T n), blockGain a θ (ext f) X (blocks T n) (T*k) J :=
    Finset.sum_congr rfl fun J hJ => by
      rw [blockGain, Ext.tiltOpt_ext a θ X (mem_insideBlocks.mp hJ).1 hm,
        Ext.blockOpt_ext X (mem_insideBlocks.mp hJ).1 hm]
  simp only [e]
  have h1 (J : ℕ) (hJ : J ∈ insideBlocks I (blocks T n)) : MemLp (fun X : Fin n → ℝ =>
      blockGain a θ (ext f) X (blocks T n) (T*k) J) 2 (sampleLaw f n) := by
    obtain ⟨C, h3⟩ : ∃ C : ℝ, ∀ X : Fin n → ℝ,
        |blockGain a θ (ext f) X (blocks T n) (T*k) J| ≤ C :=
      ⟨_, blockGain_bound h.dens (fun x hx => dens_sup h.dens hx) hT hm
        (mem_insideBlocks.mp hJ).1 ha hθ⟩
    exact MemLp.of_bound (blockGain_measurable h.dens.cont a θ n hN hm J).aestronglyMeasurable C
      (ae_of_all _ h3)
  have h4 : MemLp (fun X : Fin n → ℝ => ∑ J ∈ insideBlocks I (blocks T n),
      blockGain a θ (ext f) X (blocks T n) (T*k) J) 2 (sampleLaw f n) := memLp_finsetSum _ h1
  have h2 := (h4.mul_const (((n:ℝ)^(1/3:ℝ))⁻¹)).sub (memLp_const c)
  simp only [div_eq_mul_inv]
  exact h2.integrable_sq

/-- **The blocks inside a family cover it up to its ends.** -/
theorem inside_sum {G : Finset (ℝ × ℝ)} (hG : Family G) (α : ℝ × ℝ → ℝ) (hN : 0 < N)
    (hw : IntegrableOn w (Icc 0 1)) {K : ℝ} (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ w x)
    (hK : ∀ x ∈ Icc (0:ℝ) 1, w x ≤ K) :
    |(∑ J ∈ insideBlocks (atlasOf G α) N, ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, w x) -
      ∑ p ∈ G, ∫ x in p.1..p.2, w x| ≤ K*(2*G.card/N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hK0 : 0 ≤ K := (h0 0 ⟨le_rfl, zero_le_one⟩).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  set S := insideBlocks (atlasOf G α) N
  let U : Set ℝ := ⋃ J ∈ S, Ioc ((J:ℝ)/N) (((J:ℝ)+1)/N)
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc
  have hUG : U ⊆ cover G := by
    intro x hx
    obtain ⟨J, hJ, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨-, e, he, h1, h2⟩ := mem_insideBlocks.mp hJ
    obtain ⟨p, hp, rfl⟩ := mem_atlasOf.mp he
    exact mem_cover.mpr ⟨p, hp, h1.trans hx.1.le, hx.2.trans h2⟩
  have hiG : IntegrableOn w (cover G) := hw.mono_set hG.sub
  have e1 : ∑ J ∈ S, ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, w x = ∫ x in U, w x := by
    rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) ?_ fun J hJ => ?_]
    · refine Finset.sum_congr rfl fun J _ => intervalIntegral.integral_of_le ?_
      gcongr; linarith
    · intro i _ j _ hij
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      rw [mem_Ioc, div_lt_iff₀ hN', le_div_iff₀ hN'] at hx hy
      have h1 : (i:ℝ) < j+1 := by linarith
      have h2 : (j:ℝ) < i+1 := by linarith
      have h1 : i < j+1 := by exact_mod_cast h1
      have h2 : j < i+1 := by exact_mod_cast h2
      omega
    · exact hiG.mono_set (subset_trans (subset_biUnion_of_mem (u := fun J : ℕ =>
        Ioc ((J:ℝ)/N) (((J:ℝ)+1)/N)) hJ) hUG)
  rw [e1, hG.sum_integral_eq hw, abs_sub_comm, ← setIntegral_sdiff hU hiG hUG]
  let E : Set ℝ := ⋃ p ∈ G, (Icc p.1 (p.1+1/N) ∪ Icc (p.2-1/N) p.2)
  have hEf : volume E ≤ ENNReal.ofReal (2*G.card/N) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p _ =>
      (measure_union_le _ _)).trans ?_)
    simp only [Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel, Finset.sum_const,
      nsmul_eq_mul]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hsub : (cover G \ U : Set ℝ) ≤ᵐ[volume] E := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx0 hx
    obtain ⟨hxG, hxU⟩ := hx
    obtain ⟨p, hp, hxp⟩ := mem_cover.mp hxG
    have hm := hG.mem p hp
    have hx1 : 0 < x := (hm.1.trans hxp.1).lt_of_ne hx0.symm
    -- the block J with J/N < x ≤ (J+1)/N
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, ⌈(N:ℝ)*x⌉₊ = J+1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (by positivity)).ne'
    have h1 : (N:ℝ)*x ≤ J+1 := by have := Nat.le_ceil ((N:ℝ)*x); rw [hJ] at this; simpa using this
    have h2 : (J:ℝ) < N*x := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)*x)
      rw [hJ] at this; push_cast at this; linarith
    have h3 : (J:ℝ)/N < x := by rw [div_lt_iff₀ hN']; linarith
    have h4 : x ≤ ((J:ℝ)+1)/N := by rw [le_div_iff₀ hN']; linarith
    have h5 : ((J:ℝ)+1)/N = J/N + 1/N := by ring
    have hJN : J < N := by
      have : (J:ℝ) < N := h2.trans_le (by nlinarith [hxp.2.trans hm.2.2])
      exact_mod_cast this
    refine mem_iUnion₂.mpr ⟨p, hp, ?_⟩
    by_cases h6 : p.1 ≤ (J:ℝ)/N
    · by_cases h7 : ((J:ℝ)+1)/N ≤ p.2
      · exact (hxU (mem_iUnion₂.mpr ⟨J, mem_insideBlocks.mpr
          ⟨hJN, _, mem_atlasOf.mpr ⟨p, hp, rfl⟩, h6, h7⟩, h3, h4⟩)).elim
      · exact .inr ⟨by linarith [not_le.mp h7], hxp.2⟩
    · exact .inl ⟨hxp.1, by linarith [not_le.mp h6]⟩
  have hfinE : volume E ≠ ⊤ := (hEf.trans_lt ENNReal.ofReal_lt_top).ne
  have hmE : volume.real (cover G \ U) ≤ 2*G.card/N :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono_ae hsub).trans hEf)
  have hin : ∀ x ∈ cover G \ U, x ∈ Icc (0:ℝ) 1 := fun x hx => hG.sub hx.1
  have hmeas : MeasurableSet (cover G \ U) := (cover_closed G).measurableSet.diff hU
  rw [abs_of_nonneg (setIntegral_nonneg hmeas fun x hx => h0 x (hin x hx))]
  have hfin : volume (cover G \ U) ≠ ⊤ := measure_ne_top_of_subset hin (by simp)
  refine (setIntegral_mono_on (hiG.mono_set sdiff_subset) (integrableOn_const hfin) hmeas
    fun x hx => hK x (hin x hx)).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  gcongr

end OracleCount.SharpCount

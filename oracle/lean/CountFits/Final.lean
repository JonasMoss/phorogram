module
public import CountFits.Counts
public import SharpRisk.DyadicPool
public import ManyFits.Final
import Mathlib.Tactic

/-! A sharp fit, and many sharp fits, from the counts of a grid alone. -/
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.CountFits
open GeneralPilot SharpRisk ManyFits

variable {f : ℝ → ℝ} {G : ℕ → ℕ}

/-- The averaged splines with 1, 2, 4, …, 2^{top n} cells. -/
def menu (G : ℕ → ℕ) (n : ℕ) (j : Unit × Fin (top n+0+1)) : ℝ → ℝ → ℝ := avgKernel (2^(j.2:ℕ)) (G n)

theorem level_le {n : ℕ} (hn : 1 ≤ n) (j : Fin (top n+0+1)) : ((2^(j:ℕ) : ℕ):ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
  (Nat.cast_le.mpr (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.mp j.2))).trans (top_le hn)

theorem menu_ok (hG : ∀ n, 0 < G n) : MenuOK (menu G) where
  meas _ _ := avgKernel_meas _ _
  cols n j t := avgKernel_cols _ _ t
  small := dyadic_small Unit 0
  good := ⟨1,4,fun n hn j => relaxColumn (avgKernel_good (hG n) (by positivity)) (by
    have h1 := level_le (n := n) (by omega) j.2
    have h2 : (n:ℝ)^(1/3:ℝ) ≤ n := by
      calc _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        _ = n := Real.rpow_one _
    linarith)⟩

/-- Some deterministic level is accurate enough. -/
theorem good_level (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ j : Fin (top n+0+1),
    (n:ℝ)^(2/3:ℝ)*(2*sqDist (nodal (2^(j:ℕ)) f) f+4*(2^(j:ℕ) : ℕ)/n) < ε := by
  obtain ⟨a,ha⟩ : ∃ a : ℕ, 4/(2:ℝ)^a < ε/2 := by
    obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (8/ε) (one_lt_two (α := ℝ))
    refine ⟨a,?_⟩
    rw [div_lt_iff₀ (by positivity)] at ha ⊢
    linarith
  have hJ : Tendsto (fun n : ℕ => 2^(top n-a)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)).comp
      ((tendsto_sub_atTop_nat a).comp top_tendsto)
  have hb := ((nodal_error h.ac h.sq).comp hJ).const_mul (8*((2:ℝ)^a)^2)
  rw [mul_zero] at hb
  filter_upwards [eventually_ge_atTop 1,top_tendsto.eventually_ge_atTop a,
    hb.eventually (gt_mem_nhds (half_pos hε))] with n hn hna hb
  refine ⟨⟨top n-a,by omega⟩,?_⟩
  simp only [Function.comp_apply] at hb
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hT1 := top_le hn
  have hT2 := lt_top n
  have hT3 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]; norm_num
  have hT4 : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]; norm_num
  have hJa : ((2^top n : ℕ):ℝ) = (2:ℝ)^a*((2^(top n-a) : ℕ):ℝ) := by
    push_cast; rw [← pow_add,Nat.add_sub_cancel' hna]
  have hz := sqDist_nonneg (nodal (2^(top n-a)) f) f
  rw [hJa] at hT1 hT2
  rw [hT3]
  set T := (n:ℝ)^(1/3:ℝ)
  have hQ : (0:ℝ) < ((2^(top n-a) : ℕ):ℝ) := by positivity
  set Q := ((2^(top n-a) : ℕ):ℝ)
  have h2a : (0:ℝ) < 2^a := by positivity
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT1
  set z := sqDist (nodal (2^(top n-a)) f) f
  have h1 : T^2*(2*z) ≤ 8*((2:ℝ)^a)^2*(Q^2*z) := by
    have : T^2 ≤ (2*((2:ℝ)^a*Q))^2 := pow_le_pow_left₀ hT.le hT2.le 2
    nlinarith
  have h2 : T^2*(4*Q/n) ≤ 4/(2:ℝ)^a := by
    have e : T^2*(4*Q/n) = 4*Q/T := by rw [hT4]; field_simp
    rw [e,div_le_div_iff₀ hT h2a]
    linarith
  change T^2*(2*z+4*Q/n) < ε
  linarith

/-- One deterministic level for each n is accurate enough. -/
theorem level_risk (h : H1Density f) (hG : ∀ n, 0 < G n)
    (hG1 : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop atTop) :
    ∃ j : ∀ n, Fin (top n+0+1), PilotRisk f fun n => linPilot (avgKernel (2^(j n:ℕ)) (G n)) := by
  let b := fun (n : ℕ) (j : Fin (top n+0+1)) =>
    (n:ℝ)^(2/3:ℝ)*(2*sqDist (nodal (2^(j:ℕ)) f) f+4*(2^(j:ℕ) : ℕ)/n)
  have hex (n) : ∃ j, ∀ i, b n j ≤ b n i := Finite.exists_min (b n)
  choose j hj using hex
  have hb0 (n i) : 0 ≤ b n i := by have := sqDist_nonneg (nodal (2^(i:ℕ)) f) f; positivity
  have hb : Tendsto (fun n => b n (j n)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hb0 _ _),fun ε hε => ?_⟩
    filter_upwards [good_level h hε] with n ⟨i,hi⟩ using (hj n i).trans_lt hi
  have hgood (n) := avgKernel_good (J := 2^(j n:ℕ)) (hG n) (by positivity)
  set S := ∫ x in (0:ℝ)..1, (Ioc (0:ℝ) 1).indicator (deriv f) x^2
  have hS : 0 ≤ S := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hr (n : ℕ) (hn : 0 < n) := linPilot_risk_le h (hgood n) hn
  refine ⟨j,fun n => ⟨linPilot_meas (avgKernel_meas _ _),fun X =>
    (memLp_finsetSum Finset.univ fun i _ => avgKernel_cols _ _ (X i)).mul_const _⟩,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn using (hr n hn).1
  have hG2 : Tendsto (fun n : ℕ => 4*S*(((G n:ℝ)/(n:ℝ)^(1/3:ℝ))⁻¹)^2) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero.comp hG1).pow 2).const_mul (4*S)
    simpa using this
  have hu := hG2.add hb
  rw [add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (integral_nonneg fun X => sqDist_nonneg _ _)) ?_ hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G n := by exact_mod_cast hG n
  have h1 := (hr n hn).2
  have h2 := avgKernel_bias (J := 2^(j n:ℕ)) (h1_memLp h) (hG n) (by positivity)
  have h3 : sqDist (avg (G n) f) f ≤ S/(G n:ℝ)^2 := by
    have := avg_error h.dens (hG n)
    refine le_trans (le_of_eq ?_) this
    have e : avg (G n) f = avg (G n) (ext f) := by
      funext x
      unfold avg cellMean
      split_ifs with hi
      · congr 1
        refine cell_congr fun y hy => (ext_eq ?_).symm
        exact cell_subset hi ⟨hy.1.le,hy.2.le⟩
      · rfl
    rw [e]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [ext_eq hx]
  have h4 : (∫ X, sqDist (linPilot (avgKernel (2^(j n:ℕ)) (G n)) X) f ∂sampleLaw f n) ≤
      4*(S/(G n:ℝ)^2)+(2*sqDist (nodal (2^(j n:ℕ)) f) f+4*(2^(j n:ℕ) : ℕ)/n) := by linarith
  refine (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))).trans_eq ?_
  rw [mul_add]
  congr 1
  have hT3 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]; norm_num
  rw [hT3]
  field_simp

/-- **A sharp fit from grid counts.** One rule for every density in H¹[0,1]. -/
theorem count_rule (hG0 : ∀ n, 0 < G n)
    (hG1 : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop atTop) :
    ∃ B : ∀ n : ℕ, (Fin (G n) → ℕ) → Bins,
      (∀ n (X : Fin n → ℝ), PartitionOn (OnGrid (G n)) (B n (counts (G n) X))) ∧
      (∀ n, CountableRule fun X : Fin n → ℝ => B n (counts (G n) X)) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (counts (G n) X))) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*∫ X, histLoss f X (B n (counts (G n) X)) ∂sampleLaw f n) atTop
          (𝓝 (sharpC*∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ))) := by
  have hk := menu_ok hG0
  choose s hs hmin using fun n => exists_cv_index (hk.meas n) n
  let rep := fun (n : ℕ) (X : Fin n → ℝ) => sampleOf n (G n) (counts (G n) X)
  have hrep (n) (X : Fin n → ℝ) : counts (G n) X = counts (G n) (rep n X) := (counts_sampleOf X).symm
  have hrr (n) (X : Fin n → ℝ) : rep n (rep n X) = rep n X := by simp only [rep,counts_sampleOf]
  let s' := fun (n : ℕ) (X : Fin n → ℝ) => s n (rep n X)
  have hc : ChoosesCV (menu G) s' := by
    refine ⟨fun n j => countable_counts (fun c => s n (sampleOf n (G n) c)) j,fun n X j => ?_⟩
    change cvScore (avgKernel _ _) X ≤ cvScore (avgKernel _ _) X
    rw [score_counts (hG0 n) (hrep n X),score_counts (hG0 n) (hrep n X)]
    exact hmin n (rep n X) j
  have hpool (n) (X : Fin n → ℝ) : pooled (menu G) s' n (rep n X) = pooled (menu G) s' n X := by
    unfold pooled
    simp only [s',hrr]
    exact (pilot_counts (hG0 n) (hrep n X)).symm
  choose B hB hR using fun n => exists_grid_rule (hk.l2 hc n) (hG0 n)
  let B' := fun (n : ℕ) (c : Fin (G n) → ℕ) => B n (sampleOf n (G n) c)
  have hfit (n) (X : Fin n → ℝ) : GridFit (pooled (menu G) s' n X) X (G n) (B' n (counts (G n) X)) := by
    have := gridFit_counts (hG0 n) (hrep n X) (hB n (rep n X))
    rwa [hpool] at this
  have hrule (n) : CountableRule fun X : Fin n → ℝ => B' n (counts (G n) X) :=
    ⟨(hR n).countable.mono (by rintro _ ⟨X,rfl⟩; exact ⟨rep n X,rfl⟩),countable_counts (B' n)⟩
  refine ⟨B',fun n X => (hfit n X).1,hrule,fun f h => ?_⟩
  obtain ⟨j,hj⟩ := level_risk h hG0 hG1
  have hcont : ContinuousOn f (Icc 0 1) := by
    have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  exact grid_pilot_sharp h (hk.risk hc h hj fun n X => ⟨((),j n),le_rfl⟩) hG0 hG1 hfit
    fun n => (hrule n).measurable_comp (measurable_histLoss_fixed hcont)

/-- **Many sharp fits from grid counts alone.** As `many_sharp_fits`, but the family is a function of
the numbers of observations in the G cells. -/
theorem many_count_fits {p : ℕ → ℕ}
    (hp : Tendsto (fun n : ℕ => Real.log (p n)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) (hG0 : ∀ n, 0 < G n)
    (hG1 : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop atTop)
    (hG2 : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(2/3:ℝ)) atTop (𝓝 0)) :
    ∃ A : ∀ n : ℕ, (Fin (G n) → ℕ) → Finset Bins,
      (∀ n (X : Fin n → ℝ), (A n (counts (G n) X)).Nonempty ∧
        ∀ C ∈ A n (counts (G n) X), PartitionOn (OnGrid (G n)) C) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ᶠ n in atTop, Integrable (fun X => worst f X (A n (counts (G n) X))) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*∫ X, worst f X (A n (counts (G n) X)) ∂sampleLaw f n) atTop
          (𝓝 (sharpC*∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ))) ∧
        Tendsto (fun n : ℕ => (sampleLaw f n).real
          {X | p n ≤ ((A n (counts (G n) X)).image (fit X)).card}) atTop (𝓝 1) := by
  obtain ⟨B,hgrid,hR,hB⟩ := count_rule hG0 hG1
  obtain ⟨q,s,L,K,hl,hs,hK,hKs,hL,hw⟩ := scales hp hG1 hG2
  refine ⟨fun n c => choices (G n) (q n) (s n) (L n) (K n) (B n c),fun n X =>
    ⟨Finset.insert_nonempty _ _,fun C hC => choices_grid density_h1.dens (hgrid n X) hC⟩,fun f h => ?_⟩
  obtain ⟨hi,hV⟩ := hB f h
  obtain ⟨-,w1,w2⟩ := worst_risk h hl hG2 hKs (hw.mono fun _ h => h.1) hgrid hR hi hV
  exact ⟨w1,w2,many_different h hl hs hK hL hw hgrid⟩

end OracleCount.CountFits

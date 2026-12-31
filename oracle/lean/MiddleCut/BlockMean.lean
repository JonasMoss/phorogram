import MiddleCut.Clt

/-! # The mean charge of a block that is close to a Brownian bridge -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MiddleCut
open OracleCount OracleCount.HaarRisk OracleCount.Cart
open OracleCount.Penalised.Local (Path wiener wiener_brownian)

theorem dueOf_congr {N : ℕ} {x y : ℝ → ℝ} (h : ∀ p ∈ Icc (0:ℝ) 1, x p = y p) : dueOf N x = dueOf N y := by
  have h1 := gap_le (N := N) (x := x) (y := y) (e := 0) fun p hp => by rw [h p hp, sub_self, abs_zero]
  have h2 := dueOf_lip N x y
  have h3 : |dueOf N x - dueOf N y| ≤ 0 := h2.trans (by linarith)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h3)

/-- The sign of the path does not matter on average. -/
theorem due_sign (N : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∫ W : Path, dueOf N (fun p => σ*W p) ∂wiener = ∫ W, due N W ∂wiener := by
  rcases hσ with rfl | rfl
  · simp only [one_mul]; rfl
  rw [← Penalised.Extreme.Fast.WienerClock.avg Penalised.flip_law (due_int N)]
  refine integral_congr_ae ?_
  filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W hW
  change W 0 = 0 at hW
  rw [due_eq]
  refine dueOf_congr fun p hp => ?_
  change -1*W p = -(W (max p 0) - W 0)
  rw [max_eq_left hp.1, hW]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ → Ω → ℝ} {a d σ : ℝ} {κ : ℝ → ℝ}
  {y : Ω → ℝ → ℝ} {E : Ω → ℝ}

theorem piece_mean (h : StandardBridge μ B) (ha : 0 ≤ a) (hd : 0 < d) (h1 : a+d ≤ 1) (hσ : σ = 1 ∨ σ = -1)
    (hκ : ∀ p ∈ Icc (0:ℝ) 1, κ p ∈ Icc (0:ℝ) 1) (κ1 : κ 1 = 1) (N : ℕ) :
    |∫ p, dueOf N (fun t => σ*piece B a d (κ t) p) ∂(μ.prod (gaussianReal 0 1)) - ∫ W, due N W ∂wiener| ≤
      12*∑ i ∈ Finset.range (N+1), √|κ (spot i) - spot i| := by
  have := h.gaussian.isProbabilityMeasure
  have sa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  let Ψ : (Icc (0:ℝ) 1 → ℝ) → ℝ := fun u => dueOf N (fun t => σ*u (projIcc 0 1 zero_le_one (κ t)))
  have hΨ : Measurable Ψ := dueOf_meas N fun p _ => (measurable_pi_apply _).const_mul _
  have m1 : Measurable fun (p : Ω × ℝ) (t : Icc (0:ℝ) 1) => piece B a d t p := Measurable.of_eval fun t => piece_meas h t
  have m2 : Measurable fun (W : Path) (t : Icc (0:ℝ) 1) => W t := Measurable.of_eval fun t => ContinuousMap.measurable_eval _
  have e1 : ∫ p, dueOf N (fun t => σ*piece B a d (κ t) p) ∂(μ.prod (gaussianReal 0 1)) =
      ∫ W : Path, dueOf N (fun t => σ*W (κ t)) ∂wiener := by
    have q := congrArg (fun ν => ∫ u, Ψ u ∂ν) (piece_law h ha hd h1)
    rw [integral_map m1.aemeasurable hΨ.aestronglyMeasurable, integral_map m2.aemeasurable hΨ.aestronglyMeasurable] at q
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (q.trans (integral_congr_ae (ae_of_all _ fun W => ?_)))
    · exact dueOf_congr fun t ht => by simp only [projIcc_of_mem zero_le_one (hκ t ht)]
    · exact dueOf_congr fun t ht => by simp only [projIcc_of_mem zero_le_one (hκ t ht)]
  have sm (i : ℕ) : spot i ∈ Icc (0:ℝ) 1 := ⟨by linarith [(spot_mem i).1], by linarith [(spot_mem i).2]⟩
  have wi (t : ℝ) : Measurable fun W : Path => W t := ContinuousMap.measurable_eval t
  have j1 : Integrable (fun W : Path => dueOf N (fun t => σ*W (κ t))) wiener := dueOf_int N fun p _ => (wi _).const_mul _
  have j2 : Integrable (fun W : Path => dueOf N (fun t => σ*W t)) wiener := dueOf_int N fun p _ => (wi _).const_mul _
  have wn {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Integrable (fun W : Path => W t) wiener :=
    wiener_brownian.toIsPreBrownianReal.integrable_eval ⟨t, ht.1⟩
  have j3 (i : ℕ) : Integrable (fun W : Path => |W (κ (spot i)) - W (spot i)|) wiener := ((wn (hκ _ (sm i))).sub (wn (sm i))).abs
  rw [e1, ← due_sign N hσ, ← integral_sub j1 j2]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ W : Path, |dueOf N (fun t => σ*W (κ t)) - dueOf N (fun t => σ*W t)| ∂wiener
      ≤ ∫ W : Path, 12*∑ i ∈ Finset.range (N+1), |W (κ (spot i)) - W (spot i)| ∂wiener := by
        refine integral_mono (j1.sub j2).abs ((integrable_finsetSum _ fun i _ => j3 i).const_mul _) fun W => ?_
        refine (dueOf_lip N _ _).trans_eq ?_
        unfold gap
        simp only [κ1]
        rw [ sub_self, abs_zero, mul_zero, zero_add]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, abs_mul, sa, one_mul]
    _ = 12*∑ i ∈ Finset.range (N+1), ∫ W : Path, |W (κ (spot i)) - W (spot i)| ∂wiener := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => j3 i]
    _ ≤ _ := by
        gcongr with i _
        exact moves (hκ _ (sm i)).1 (sm i).1

/-- **The mean charge.** Let the path y be within E of a piece of a bridge with a slightly changed clock.
Then its charge is on average close to that of a Brownian path. -/
theorem block_mean (h : StandardBridge μ B) (ha : 0 ≤ a) (hd : 0 < d) (h1 : a+d ≤ 1) (hσ : σ = 1 ∨ σ = -1)
    (hκ : ∀ p ∈ Icc (0:ℝ) 1, κ p ∈ Icc (0:ℝ) 1) (κ1 : κ 1 = 1) (N : ℕ)
    (hy : ∀ p ∈ Icc (0:ℝ) 1, Measurable fun ω => y ω p) (hE : Integrable E μ)
    (near : ∀ᵐ ω ∂μ, ∀ p ∈ Icc (0:ℝ) 1, |y ω p - (√d)⁻¹*(B (a+d*κ p) ω - B a ω)| ≤ E ω) :
    |∫ ω, dueOf N (fun t => σ*y ω t) ∂μ - ∫ W, due N W ∂wiener| ≤
      12*(2*N+3)*(∫ ω, E ω ∂μ + √d) + 12*∑ i ∈ Finset.range (N+1), √|κ (spot i) - spot i| := by
  have := h.gaussian.isProbabilityMeasure
  have sa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  let ν := gaussianReal 0 1
  have i1 : Integrable (fun p : Ω × ℝ => dueOf N (fun t => σ*y p.1 t)) (μ.prod ν) :=
    dueOf_int N fun p hp => ((hy p hp).comp measurable_fst).const_mul _
  have i2 : Integrable (fun p => dueOf N (fun t => σ*piece B a d (κ t) p)) (μ.prod ν) :=
    dueOf_int N fun p hp => (piece_meas h _).const_mul _
  have z1 : Integrable (fun x : ℝ => |x|) ν := ((IsGaussian.memLp_two_id (μ := ν)).integrable (by norm_num)).abs
  have z2 : ∫ x : ℝ, |x| ∂ν ≤ 1 := by
    have hm := moves (s := 1) (t := 0) zero_le_one le_rfl
    have law := wiener_brownian.toIsPreBrownianReal.hasLaw_sub 1 0
    have e : ∫ W : Path, |W 1 - W 0| ∂wiener = ∫ x : ℝ, |x| ∂gaussianReal 0 (nnDist (1:NNReal) 0) :=
      law.integral_comp (f := fun x : ℝ => |x|) (by fun_prop)
    have e2 : nnDist (1:NNReal) 0 = 1 := NNReal.eq (by change dist (1:ℝ) 0 = 1; simp)
    rw [e, e2] at hm
    simpa using hm
  have e1 : ∫ ω, dueOf N (fun t => σ*y ω t) ∂μ = ∫ p : Ω × ℝ, dueOf N (fun t => σ*y p.1 t) ∂(μ.prod ν) := by
    rw [integral_fun_fst (fun ω => dueOf N (fun t => σ*y ω t)), probReal_univ, one_smul]
  have b1 : |∫ p : Ω × ℝ, dueOf N (fun t => σ*y p.1 t) ∂(μ.prod ν) -
      ∫ p, dueOf N (fun t => σ*piece B a d (κ t) p) ∂(μ.prod ν)| ≤ 12*(2*N+3)*(∫ ω, E ω ∂μ + √d) := by
    have i3 : Integrable (fun p : Ω × ℝ => 12*(2*(N:ℝ)+3)*(E p.1 + √d*|p.2|)) (μ.prod ν) :=
      ((hE.comp_fst ν).add ((z1.comp_snd μ).const_mul _)).const_mul _
    rw [← integral_sub i1 i2]
    refine (abs_integral_le_integral_abs).trans ((integral_mono_ae (i1.sub i2).abs i3 ?_).trans ?_)
    · filter_upwards [(measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae near] with p hp
      refine (dueOf_lip N _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (gap_le fun t ht => ?_) (by norm_num)
      rw [← mul_sub, abs_mul, sa, one_mul]
      have k := hκ t ht
      have e : y p.1 t - piece B a d (κ t) p = (y p.1 t - (√d)⁻¹*(B (a+d*κ t) p.1 - B a p.1)) - √d*κ t*p.2 := by
        unfold piece; ring
      rw [e]
      refine (abs_sub _ _).trans (add_le_add (hp t ht) ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) k.1)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) k.2) (abs_nonneg _)
    · rw [integral_const_mul, integral_add (hE.comp_fst ν) ((z1.comp_snd μ).const_mul _), integral_const_mul,
        integral_fun_fst, integral_fun_snd (fun x : ℝ => |x|)]
      simp only [probReal_univ, one_smul]
      have : √d*∫ x : ℝ, |x| ∂ν ≤ √d := mul_le_of_le_one_right (Real.sqrt_nonneg _) z2
      gcongr
  have b2 := piece_mean h ha hd h1 hσ hκ κ1 N
  rw [e1]
  have := abs_sub_le (∫ p : Ω × ℝ, dueOf N (fun t => σ*y p.1 t) ∂(μ.prod ν))
    (∫ p, dueOf N (fun t => σ*piece B a d (κ t) p) ∂(μ.prod ν)) (∫ W, due N W ∂wiener)
  linarith

end MiddleCut

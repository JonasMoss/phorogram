import MenuOrder.Ends

/-! # The mean of the weight of the flagged knots -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {k m L p : ℕ} {A κ : ℝ}

theorem ranges_meas (A : ℝ) (α : ℕ → ℝ) (M : ℕ) : Measurable fun g => ranges A α g M :=
  knotSum_measurable (h := fun _ i k j => (osc α i k + osc α k j)^2)
    (fun i j => taxed_meas A α i j) (fun _ _ _ => measurable_const) M

theorem weight_meas (A : ℝ) (α : ℕ → ℝ) (M : ℕ) : Measurable fun g => weight A α g M :=
  knotSum_measurable (h := fun g i k j => (osc α i k + osc α k j) * cell2 g k)
    (fun i j => taxed_meas A α i j) (fun _ _ _ => by unfold cell2; fun_prop) M

theorem chainBase_meas (A : ℝ) (α : ℕ → ℝ) (M : ℕ) : Measurable fun g => chainBase A α g M :=
  binSum_measurable (fun i j => taxed_meas A α i j) (fun i j => base_meas α i j) M

theorem ranges_nonneg (A : ℝ) (α g : ℕ → ℝ) (M : ℕ) : 0 ≤ ranges A α g M :=
  knotSum_nonneg fun _ _ _ _ _ _ => sq_nonneg _

theorem weight_nonneg (A : ℝ) (α g : ℕ → ℝ) (M : ℕ) : 0 ≤ weight A α g M :=
  knotSum_nonneg fun _ _ _ _ _ _ => mul_nonneg (pair_nonneg _ _ _ _) (cell2_nonneg _ _)

theorem chainBase_nonneg (A : ℝ) (α g : ℕ → ℝ) (M : ℕ) : 0 ≤ chainBase A α g M :=
  binSum_nonneg fun _ _ h _ => base_nonneg α g h

theorem ranges_int [IsProbabilityMeasure (densLaw f)] (A : ℝ) (α : ℕ → ℝ) (N : ℕ) :
    Integrable (fun X : Fin n → ℝ => ranges A α (noi f X N) N) (iidLaw (densLaw f) n) := by
  have hV := var_nonneg α N
  refine Integrable.of_bound ((ranges_meas A α N).comp (noi_meas f n N)).aestronglyMeasurable
    (var α N * (2*var α N)) (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (ranges_nonneg _ _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (jumps_le (taxed A α (noi f X N)) α N) hV)
  rw [← knotSum_mul]
  refine knotSum_mono fun i k j h1 h2 h3 => ?_
  rw [sq]
  refine mul_le_mul_of_nonneg_right ?_ (pair_nonneg _ _ _ _)
  have := pair_le_var (α := α) h1 h2
  have := var_nonneg α i
  have := var_mono α h3
  linarith

theorem levelT_int (hD : Dens f f') (hn : 0 < n) (hk : k ∈ Finset.Ico 1 N) (A Λ : ℝ) (α : ℕ → ℝ)
    (Re : ℕ → Prop) (m : ℕ) :
    Integrable (fun X => levelT A Λ α Re N k m (noi f X N)) (iidLaw (densLaw f) n) := by
  refine ((cell2_int hD hn hk 1).const_mul (2*var α N)).mono'
    ((levelT_meas A Λ α Re N k m).comp (noi_meas f n N)).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (levelT_nonneg _ _ _ _ _ _ _ _), pow_one]
  unfold levelT; split_ifs
  · exact mul_le_mul_of_nonneg_right (jump_le_var _ _ _ _ _) (cell2_nonneg _ _)
  · have := var_nonneg α N; have := cell2_nonneg (noi f X N) k; positivity

theorem geo_sum (n : ℕ) : ∑ m ∈ Finset.Icc 1 n, (1/2:ℝ)^m = 1 - (1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring

/-- **The mean of the weight.** -/
theorem weight_mean (hD : Dens f f') (hNn : (N:ℝ) ≤ wid σ * n) (hN : 0 < N) (h400 : A = 400 * (wid σ * top f'))
    (hL : 1 ≤ L) (hκ1 : 2^(8*L) ≤ κ) (hκ2 : κ < 2^(8*(L+1))) :
    Integrable (fun X => weight A (lev f n N) (noi f X N) N) (iidLaw (densLaw f) n) ∧
    ∫ X, weight A (lev f n N) (noi f X N) N ∂iidLaw (densLaw f) n ≤
      (4*A^2 + 48*cmo f' σ 2/nu n N + clv f' σ A) * var (lev f n N) N +
      κ * ∫ X, ranges A (lev f n N) (noi f X N) N ∂iidLaw (densLaw f) n +
      2^16 * cbd f' σ * (N/κ^3) := by
  have hprob := hD.prob
  have hn : 0 < n := pos_of_wid (by omega) hNn
  have ht := top_ge f'
  have hq := wid_ge σ
  have hqt : 2 ≤ wid σ * top f' := by nlinarith
  have hA : 1 ≤ A := by rw [h400]; linarith
  have hκ : 0 < κ := lt_of_lt_of_le (by positivity) hκ1
  have hν := nu_pos hn hN
  have hc2 := cmo_pos f' σ 2
  have hcb := cbd_pos f' σ
  have hcl := clv_pos f' σ (by linarith : (0:ℝ) ≤ A)
  set α := lev f n N with hα
  have hV := var_nonneg α N
  set Λ : ℝ := 4^L/κ with hΛ
  have e4 : (4:ℝ)^L = 2^(2*L) := by rw [pow_mul]; norm_num
  have e16 : (16:ℝ)^L = 2^(4*L) := by rw [pow_mul]; norm_num
  have h2L : (4:ℝ) ≤ 2^(2*L) := by
    rw [pow_mul]; norm_num; simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) hL
  have hr : 2*Λ*(16^L+1) ≤ 1 := by
    have h1 : (1:ℝ) ≤ 16^L := one_le_pow₀ (by norm_num)
    have h2 : 4 * 2^(6*L) ≤ κ := by
      refine le_trans ?_ hκ1
      rw [show 8*L = 2*L + 6*L by ring, pow_add]; gcongr
    rw [hΛ]
    calc 2*(4^L/κ)*(16^L+1) ≤ 2*(4^L/κ)*(2*16^L) := by gcongr; linarith
      _ = 4*2^(6*L)/κ := by rw [e4, e16, show 6*L = 2*L+4*L by ring, pow_add]; ring
      _ ≤ 1 := (div_le_one hκ).2 h2
  have hrm : ∀ m ∈ Finset.Icc 1 L, 2*Λ*(16^m+1) ≤ 1 := fun m hm => by
    refine le_trans ?_ hr
    have hm := (Finset.mem_Icc.1 hm).2
    have : 0 ≤ Λ := by positivity
    gcongr
    norm_num
  -- the bound for every sample
  let U (X : Fin n → ℝ) : ℝ := 4*A^2 * var α N + (κ * ranges A α (noi f X N) N +
    (1/κ * ∑ k ∈ Finset.Ico 1 N, (badL A (Steady f n N L) N k L).indicator (fun g => cell2 g k ^ 2) (noi f X N) +
    ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Ico 1 N, levelT A Λ α (Steady f n N L) N k m (noi f X N)))
  have ir := ranges_int (n := n) (f := f) A α N
  have hbad := fun k hk => bad_mean (L := L) hD hNn hA (Steady f n N L) (k := k) hk
  have ib := integrable_finsetSum (Finset.Ico 1 N) fun k hk => (hbad k hk).1
  have il := fun m (_ : m ∈ Finset.Icc 1 L) => integrable_finsetSum (Finset.Ico 1 N) fun k hk =>
    levelT_int hD hn hk A Λ α (Steady f n N L) m
  have ill := integrable_finsetSum (Finset.Icc 1 L) il
  have i3 : Integrable (fun X => 1/κ * ∑ k ∈ Finset.Ico 1 N,
      (badL A (Steady f n N L) N k L).indicator (fun g => cell2 g k ^ 2) (noi f X N) +
      ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Ico 1 N, levelT A Λ α (Steady f n N L) N k m (noi f X N)) (iidLaw (densLaw f) n) :=
    (ib.const_mul _).add ill
  have i2 : Integrable (fun X => κ * ranges A α (noi f X N) N + (1/κ * ∑ k ∈ Finset.Ico 1 N,
      (badL A (Steady f n N L) N k L).indicator (fun g => cell2 g k ^ 2) (noi f X N) +
      ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Ico 1 N, levelT A Λ α (Steady f n N L) N k m (noi f X N))) (iidLaw (densLaw f) n) :=
    (ir.const_mul _).add i3
  have iU : Integrable U (iidLaw (densLaw f) n) := (integrable_const _).add i2
  have hle : ∀ X, weight A α (noi f X N) N ≤ U X := fun X => by
    have := weight_le (α := α) (A := A) hκ (by linarith) hL hr (Steady f n N L) (noi f X N) N
    simp only [U]; linarith
  have iw : Integrable (fun X => weight A α (noi f X N) N) (iidLaw (densLaw f) n) := by
    refine iU.mono' ((weight_meas A α N).comp (noi_meas f n N)).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (weight_nonneg _ _ _ _)]
    exact hle X
  refine ⟨iw, (integral_mono iw iU hle).trans ?_⟩
  have e : ∫ X, U X ∂iidLaw (densLaw f) n = 4*A^2 * var α N + (κ * ∫ X, ranges A α (noi f X N) N ∂iidLaw (densLaw f) n +
      (1/κ * ∑ k ∈ Finset.Ico 1 N, ∫ X, (badL A (Steady f n N L) N k L).indicator
        (fun g => cell2 g k ^ 2) (noi f X N) ∂iidLaw (densLaw f) n +
      ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Ico 1 N,
        ∫ X, levelT A Λ α (Steady f n N L) N k m (noi f X N) ∂iidLaw (densLaw f) n)) := by
    have e1 : ∫ X, ∑ k ∈ Finset.Ico 1 N, (badL A (Steady f n N L) N k L).indicator
        (fun g => cell2 g k ^ 2) (noi f X N) ∂iidLaw (densLaw f) n = ∑ k ∈ Finset.Ico 1 N,
          ∫ X, (badL A (Steady f n N L) N k L).indicator (fun g => cell2 g k ^ 2) (noi f X N) ∂iidLaw (densLaw f) n :=
      integral_finsetSum _ fun k hk => (hbad k hk).1
    have e2 : ∫ X, ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Ico 1 N,
        levelT A Λ α (Steady f n N L) N k m (noi f X N) ∂iidLaw (densLaw f) n = ∑ m ∈ Finset.Icc 1 L,
          ∑ k ∈ Finset.Ico 1 N, ∫ X, levelT A Λ α (Steady f n N L) N k m (noi f X N) ∂iidLaw (densLaw f) n :=
      (integral_finsetSum _ il).trans (Finset.sum_congr rfl fun m _ =>
        integral_finsetSum _ fun k hk => levelT_int hD hn hk A Λ α (Steady f n N L) m)
    simp only [U]
    rw [integral_add (integrable_const _) i2, integral_add (ir.const_mul _) i3,
      integral_add (ib.const_mul _) ill, integral_const_mul, integral_const_mul, integral_const_mul,
      e1, e2]
    simp
  rw [e]
  -- the levels
  have b2 : ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Ico 1 N,
      ∫ X, levelT A Λ α (Steady f n N L) N k m (noi f X N) ∂iidLaw (densLaw f) n ≤ clv f' σ A * var α N := by
    have h3 : ∀ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Ico 1 N,
        ∫ X, levelT A Λ α (Steady f n N L) N k m (noi f X N) ∂iidLaw (densLaw f) n ≤ clv f' σ A * var α N * (1/2)^m := by
      intro m hm
      have hm' := Finset.mem_Icc.1 hm
      exact (level_sum hD hNn h400 hm'.1 hm'.2 (hrm m hm)).trans_eq (by ring)
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum, geo_sum]
    have : (0:ℝ) < (1/2)^L := by positivity
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  -- the bad points
  have b1 : 1/κ * ∑ k ∈ Finset.Ico 1 N, ∫ X, (badL A (Steady f n N L) N k L).indicator
      (fun g => cell2 g k ^ 2) (noi f X N) ∂iidLaw (densLaw f) n ≤
      48*cmo f' σ 2/nu n N * var α N + 2^16 * cbd f' σ * (N/κ^3) := by
    have h3 := Finset.sum_le_sum fun k hk => (hbad k hk).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h3
    have h4 : ∑ k ∈ Finset.Ico 1 N, (if Steady f n N L k then 0 else
        2 * cmo f' σ 2 * ((lev f n N (k-1) + lev f n N k) / nu n N)) ≤
        2 * cmo f' σ 2 / nu n N * (24*16^L * var α N) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (irr_sum hD (L := L)) (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [mul_zero]
      · ring
    have h5 : ((N-1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have h6 : ((N-1:ℕ):ℝ) * (cbd f' σ * (1/2^(16*L))) ≤ N * (cbd f' σ * (1/2^(16*L))) := by gcongr
    have h7 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h4 h6)) (one_div_pos.2 hκ).le
    refine h7.trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have h8 : (16:ℝ)^L ≤ κ := by
        rw [e16]; exact (pow_le_pow_right₀ one_le_two (by omega)).trans hκ1
      calc 1/κ * (2 * cmo f' σ 2 / nu n N * (24*16^L * var α N)) =
          48*cmo f' σ 2/nu n N * var α N * (16^L/κ) := by ring
        _ ≤ 48*cmo f' σ 2/nu n N * var α N * 1 := by
            refine mul_le_mul_of_nonneg_left ((div_le_one hκ).2 h8) (by positivity)
        _ = _ := by ring
    · have h9 : κ^2 ≤ 2^16 * 2^(16*L) := by
        have := pow_le_pow_left₀ hκ.le hκ2.le 2
        refine this.trans (le_of_eq ?_)
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have h10 : 1/(2:ℝ)^(16*L) ≤ 2^16/κ^2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc 1/κ * (N * (cbd f' σ * (1/2^(16*L)))) ≤ 1/κ * (N * (cbd f' σ * (2^16/κ^2))) := by gcongr
        _ = _ := by field_simp
  have : (4*A^2 + 48*cmo f' σ 2/nu n N + clv f' σ A) * var α N =
    4*A^2 * var α N + 48*cmo f' σ 2/nu n N * var α N + clv f' σ A * var α N := by ring
  rw [this]
  linarith

end OracleCount.MenuOrder

module

public import SlopeRule.CapSharp
public import SharpRisk.GridRisk

/-! # Bins with ends on a grid

`Rich.grid`: the partitions with knots in {0, 1/G, …, 1} are rich enough for the comparison, if G is
a power of two and G/n^{1/3} → ∞. So a program that minimizes the criterion over a grid has the
constant of the unrestricted oracle. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f g : ℝ → ℝ} {n N m G : ℕ}

/-- `round_blocks` with the length of the bins. -/
theorem round_short (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    (hGm : N*m ≤ G) (J : ℕ) (hJ : J ≤ N) :
    ∃ C, Patch (OnGrid G) 0 (down G ((J:ℝ)/N)) C ∧
      n * lossOf f X C = ∑ i ∈ Finset.range J, opt (roundCost f X G N m i) m ∧
      ∀ e ∈ C, e.2 - e.1 ≤ 1/(N:ℝ) + 1/G := by
  induction J with
  | zero => exact ⟨∅, by simp only [Nat.cast_zero, zero_div, down_zero]; constructor <;> simp,
      by simp [lossOf], by simp⟩
  | succ J ih =>
    obtain ⟨C, hC, hl, hs⟩ := ih (Nat.le_of_succ_le hJ)
    obtain ⟨C', hC', hl'⟩ := round_patch f X hN hm hG hGm hJ m le_rfl
    have h1 := (down_node hN hm hG hGm J hm).le
    rw [node_first, node_end N J hm] at hC' h1
    refine ⟨C ∪ C', by push_cast; exact hC.append hC' (down_nonneg _ _) h1, ?_, fun e he => ?_⟩
    · rw [hC.lossOf_append hC', mul_add, hl, hl', Finset.sum_range_succ]
    · rcases Finset.mem_union.mp he with he | he
      · exact hs e he
      · obtain ⟨a, -, b⟩ := hC'.proper e he
        have h2 := down_gt hG ((J:ℝ)/N)
        have h3 := down_le hG (show 0 ≤ ((J:ℝ)+1)/N by positivity)
        have : ((J:ℝ)+1)/N - (J:ℝ)/N = 1/N := by ring
        linarith

/-- The bound on the rounded blocks. -/
def gridMajor (f g : ℝ → ℝ) (G N m : ℕ) (ε : ℝ) (X : Fin n → ℝ) : ℝ :=
  ∑ J ∈ Finset.range N, ((1+3*ε) * blockOpt f X N m J +
    m * (2*n/((G:ℝ)*N) * (∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) +
      8*n*N*m/ε * roundErr f X G N m J))

theorem gridMajor_nonneg {ε : ℝ} (hε : 0 < ε) (X : Fin n → ℝ) : 0 ≤ gridMajor f g G N m ε X := by
  refine Finset.sum_nonneg fun J _ => ?_
  have h1 := blockOpt_nonneg f X N m J
  have h2 : 0 ≤ roundErr f X G N m J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by gcongr; linarith) fun _ => sq_nonneg _
  positivity

/-- Its mean. The proof is that of `grid_mean`. -/
theorem gridMajor_mean (hD : Dens f g) (hn : 0 < n) (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    {ε : ℝ} (hε : 0 < ε) : Integrable (gridMajor (n := n) f g G N m ε) (iidLaw (densLaw f) n) ∧
    ∫ X, gridMajor (n := n) f g G N m ε X ∂iidLaw (densLaw f) n ≤
      (1+3*ε) * (∑ J ∈ Finset.range N, ∫ X, blockOpt f X N m J ∂iidLaw (densLaw f) n) +
      m * (4*n/((G:ℝ)*N) * (∫ x in (-1:ℝ)..1, g x ^ 2) +
        8*(N:ℝ)^2*m*(m+1)/(ε*G) * (2 + ∫ x in (0:ℝ)..1, g x ^ 2)) := by
  have := hD.prob
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let W (J : ℕ) : ℝ := ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2
  have hb (J : ℕ) (hJ : J ∈ Finset.range N) :
      Integrable (fun X => blockOpt f X N m J) (iidLaw (densLaw f) n) :=
    integrable_blockOpt hD hn hm (Finset.mem_range.mp hJ)
  have he (J : ℕ) (hJ : J ∈ Finset.range N) := roundErr_mean (G := G) (m := m) hD hn hm hG
    (Finset.mem_range.mp hJ)
  have hterm (J : ℕ) (hJ : J ∈ Finset.range N) : Integrable (fun X =>
      (1+3*ε) * blockOpt f X N m J + m * (2*n/((G:ℝ)*N) * W J +
        8*n*N*m/ε * roundErr f X G N m J)) (iidLaw (densLaw f) n) :=
    ((hb J hJ).const_mul _).add (((integrable_const _).add ((he J hJ).1.const_mul _)).const_mul _)
  refine ⟨integrable_finsetSum _ hterm, ?_⟩
  unfold gridMajor
  rw [integral_finsetSum _ hterm]
  have hval (J : ℕ) (hJ : J ∈ Finset.range N) : (∫ X, ((1+3*ε) * blockOpt f X N m J +
      m * (2*n/((G:ℝ)*N) * W J + 8*n*N*m/ε * roundErr f X G N m J)) ∂iidLaw (densLaw f) n) ≤
      (1+3*ε) * (∫ X, blockOpt f X N m J ∂iidLaw (densLaw f) n) + m * (2*n/((G:ℝ)*N) * W J +
        8*n*N*m/ε * (((m:ℝ)+1) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/((G:ℝ)*n)))) := by
    have hi2 : Integrable (fun X => 2*n/((G:ℝ)*N) * W J + 8*n*N*m/ε * roundErr f X G N m J)
        (iidLaw (densLaw f) n) := (integrable_const _).add ((he J hJ).1.const_mul _)
    rw [integral_add ((hb J hJ).const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul, integral_add (integrable_const _) ((he J hJ).1.const_mul _),
      integral_const, integral_const_mul, probReal_univ, one_smul]
    have := (he J hJ).2
    gcongr
  refine (Finset.sum_le_sum hval).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hw := window_sum hD hN
  have h1 : 2*n/((G:ℝ)*N) * ∑ J ∈ Finset.range N, W J ≤
      4*n/((G:ℝ)*N) * ∫ x in (-1:ℝ)..1, g x ^ 2 := by
    calc _ ≤ 2*n/((G:ℝ)*N) * (2 * ∫ x in (-1:ℝ)..1, g x ^ 2) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have h2 : (N:ℝ) * (8*n*N*m/ε * (((m:ℝ)+1) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/((G:ℝ)*n)))) =
      8*(N:ℝ)^2*m*(m+1)/(ε*G) * (2 + ∫ x in (0:ℝ)..1, g x ^ 2) := by
    field_simp
  rw [h2]
  gcongr

theorem two_pow_grid {a b : ℕ} (h : a ≤ b) {i : ℕ} (hi : i ≤ 2^a) :
    OnGrid (2^b) ((i:ℝ)/((2^a : ℕ):ℝ)) := by
  refine ⟨i * 2^(b-a), ?_, ?_⟩
  · calc i * 2^(b-a) ≤ 2^a * 2^(b-a) := Nat.mul_le_mul_right _ hi
      _ = 2^b := by rw [← pow_add, Nat.add_sub_cancel' h]
  · have : (2:ℝ)^b = 2^a * 2^(b-a) := by rw [← pow_add, Nat.add_sub_cancel' h]
    push_cast
    rw [this]
    field_simp

/-- **A fine dyadic grid is enough.** -/
theorem Rich.grid (h : H1Density f) {b : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    Rich f fun n => PartitionOn (OnGrid (2 ^ b n)) := by
  have hD := h.dens
  let G (n : ℕ) : ℕ := 2 ^ b n
  have hG0 (n : ℕ) : 0 < G n := by positivity
  change Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop at hG
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  refine ⟨fun δ hδ => ?_, ?_⟩
  · set ℓ := sharpC * ∫ x in (0:ℝ)..1, (ext f x * |g x|)^(2/3:ℝ) with hℓ
    have eℓ : ℓ = limitRisk f := by rw [hℓ, ext_integral]; rfl
    obtain ⟨q, h1, hq⟩ := (((mesh_limit hD).eventually_lt_const
      (show ℓ < ℓ + δ/3 by linarith)).and (eventually_gt_atTop 0)).exists
    have hc : Tendsto (fun ε : ℝ => (1+3*ε)*(ℓ+δ/3)) (𝓝[>] 0) (𝓝 (ℓ+δ/3)) := by
      have : Tendsto (fun ε : ℝ => (1+3*ε)*(ℓ+δ/3)) (𝓝 0) (𝓝 ((1+3*0)*(ℓ+δ/3))) :=
        Continuous.tendsto (by fun_prop) 0
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, he, hε1, hε⟩ := ((hc.eventually_lt_const
      (show ℓ + δ/3 < ℓ + 2*δ/3 by linarith)).and
      ((eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds (by norm_num : (0:ℝ) < 1/3))).and self_mem_nhdsWithin)).exists
    have hε0 : 0 < ε := hε
    have hm : 0 < q*q := Nat.mul_pos hq hq
    have hfine : ∀ᶠ n : ℕ in atTop, (blocks q n:ℝ)*((q*q:ℕ):ℝ) ≤ ε*G n := by
      have h := ((blocks_ratio q).mul hG.inv_tendsto_atTop).mul_const ((q*q:ℕ):ℝ)
      rw [mul_zero, zero_mul] at h
      filter_upwards [h.eventually_lt_const hε0, eventually_gt_atTop 0] with n h1 hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
      have hG' : (0:ℝ) < G n := by exact_mod_cast hG0 n
      simp only [Pi.inv_apply] at h1
      have e : (blocks q n:ℝ) / (n:ℝ)^(1/3:ℝ) * ((G n:ℝ)/(n:ℝ)^(1/3:ℝ))⁻¹ * ((q*q:ℕ):ℝ) =
          (blocks q n:ℝ) * ((q*q:ℕ):ℝ) / G n := by field_simp
      rw [e, div_lt_iff₀ hG'] at h1
      exact h1.le
    refine ⟨q, hq, fun n X => gridMajor (ext f) g (G n) (blocks q n) (q*q) ε X / n,
      fun n X => div_nonneg (gridMajor_nonneg hε0 X) (Nat.cast_nonneg n), ?_, ?_, ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have := (gridMajor_mean hD hn (blocks_pos hq hn) hm (hG0 n) hε0).1
      rw [h.law_ext] at this
      exact this.div_const _
    · filter_upwards [(blockSum_tendsto hD hq hq).eventually_lt_const h1, eventually_gt_atTop 0,
        (grid_err hG q (q*q) hq ε (∫ x in (-1:ℝ)..1, g x ^ 2)
          (2 + ∫ x in (0:ℝ)..1, g x ^ 2)).eventually_lt_const (show 0 < δ/3 by linarith)]
        with n h2 hn h4
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have ht : (0:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by positivity
      have h5 := div_le_div_of_nonneg_right
        (gridMajor_mean hD hn (blocks_pos hq hn) hm (hG0 n) hε0).2 ht
      rw [h.law_ext] at h2 h5
      rw [integral_div, scaled_eq hn, mul_div_cancel₀ _ hn', ← eℓ]
      rw [add_div, mul_div_assoc (1+3*ε)] at h5
      have h6 := mul_le_mul_of_nonneg_left h2.le (by linarith : 0 ≤ 1+3*ε)
      linarith
    · filter_upwards [hfine, eventually_ge_atTop 1, hG.eventually_ge_atTop 1] with n h3 hn h7 X
      have hN := blocks_pos hq hn
      have hG' : (0:ℝ) < G n := by exact_mod_cast hG0 n
      have hGm : blocks q n * (q*q) ≤ G n := by
        have : (blocks q n:ℝ)*((q*q:ℕ):ℝ) ≤ G n := by nlinarith
        exact_mod_cast this
      obtain ⟨C, hC, hl, hs⟩ := round_short (ext f) X hN hm (hG0 n) hGm _ le_rfl
      rw [div_self (by exact_mod_cast hN.ne' : (blocks q n:ℝ) ≠ 0), down_one (hG0 n)] at hC
      have hP : PartitionOn (OnGrid (G n)) C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
      refine ⟨C, hP, ⟨hP.free, fun e he => (hs e he).trans ?_⟩, ?_⟩
      · have hT := cbrt_ge_one hn
        have h0 : (0:ℝ) < q := by exact_mod_cast hq
        have k1 : 1 / (blocks q n : ℝ) ≤ q / cbrt n := by
          calc 1 / (blocks q n : ℝ) ≤ 1 / (cbrt n / q) :=
                one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)
            _ = q / cbrt n := by rw [one_div_div]
        have k2 : 1 / (G n : ℝ) ≤ 1 / cbrt n :=
          one_div_le_one_div_of_le (by linarith) ((one_le_div (by linarith)).mp h7)
        have k3 : (q:ℝ) + 1 ≤ 2 ^ q := by exact_mod_cast Nat.lt_two_pow_self
        calc _ ≤ q / cbrt n + 1 / cbrt n := add_le_add k1 k2
          _ = (q + 1) / cbrt n := by ring
          _ ≤ _ := by gcongr
      · rw [← histLoss_ext, hP.histLoss_cont X hD.cont,
          le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),
          mul_comm, hl]
        exact Finset.sum_le_sum fun J _ => round_block hD X hN hm (hG0 n) hε0 hε1 h3
  · obtain ⟨F₀, hF₀⟩ :=
      (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hD.cont.continuousOn
    let F := max F₀ 0
    have hF0 : 0 ≤ F := le_max_right _ _
    have hF : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ F := fun x hx =>
      (hF₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    set I := ∫ x in (0:ℝ)..1, g x ^ 2 with hI
    let a (n : ℕ) : ℕ := Nat.clog 2 ⌈cbrt n⌉₊
    refine ⟨2*I^2 + 288*16*(4+F)^2, by positivity, fun n => evenBins (2 ^ a n), ?_⟩
    filter_upwards [eventually_ge_atTop 1, hG.eventually_ge_atTop 2] with n hn h7
    have hN : 0 < 2 ^ a n := by positivity
    have hT := cbrt_ge_one hn
    have hT0 : 0 < cbrt n := by linarith
    have n1 : cbrt n ≤ ((2 ^ a n : ℕ):ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
    have hab : a n ≤ b n := by
      refine Nat.clog_le_of_le_pow ?_
      refine Nat.ceil_le.mpr ?_
      have := (le_div_iff₀ hT0).mp h7
      change cbrt n ≤ (G n : ℝ)
      linarith
    have n2 : ((2 ^ a n : ℕ):ℝ) ≤ 4*cbrt n := by
      rcases Nat.eq_zero_or_pos (a n) with h0 | h0
      · rw [h0]; norm_num; linarith
      have h1 : 2 ^ (a n - 1) < ⌈cbrt n⌉₊ := by
        have h2 : 1 < ⌈cbrt n⌉₊ := by
          by_contra h3
          exact h0.ne' (Nat.clog_of_right_le_one (not_lt.mp h3) 2)
        exact Nat.pow_pred_clog_lt_self 2 h2
      have h2 : ((2 ^ (a n - 1) : ℕ):ℝ) ≤ ⌈cbrt n⌉₊ := by exact_mod_cast h1.le
      have h3 : ((2 ^ a n : ℕ):ℝ) = 2 * ((2 ^ (a n - 1) : ℕ):ℝ) := by
        obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hc]; push_cast; simp [pow_succ, mul_comm]
      rw [h3]
      linarith [Nat.ceil_lt_add_one hT0.le]
    have hS := evenBins_short hN
    have hP : PartitionOn (OnGrid (2 ^ b n)) (evenBins (2 ^ a n)) := by
      refine ⟨hS.1.proper, ?_, hS.1.sep, hS.1.covers⟩
      simp only [evenBins, Finset.forall_mem_image, Finset.mem_range]
      intro i hi
      refine ⟨two_pow_grid hab hi.le, ?_⟩
      have := two_pow_grid hab (Nat.succ_le_of_lt hi)
      rwa [Nat.cast_succ] at this
    refine ⟨hP, hS.mono (one_div_le_one_div_of_le hT0 n1), ?_⟩
    have e (X : Fin n → ℝ) : histLoss f X (evenBins (2 ^ a n)) =
        lossOf (ext f) X (evenBins (2 ^ a n)) := by
      rw [← histLoss_ext, hS.1.histLoss_cont X hD.cont]
    obtain ⟨-, h2, h3⟩ := evenBins_second hD hF hN hn
    rw [h.law_ext] at h2 h3
    simp only [e]
    refine ⟨h2, h3.trans ?_⟩
    rw [← hI]
    set N : ℝ := ((2 ^ a n : ℕ) : ℝ)
    have hN0 : 0 < N := by linarith
    have hTT : cbrt n ≤ cbrt n ^ 3 := le_self_pow₀ hT (by norm_num)
    rw [cbrt_cube n]
    set T := cbrt n
    calc 2*(I/N^2)^2 + 288*(N^2*(N+T^3*F)^2)/(T^3)^4
        ≤ 2*(I^2/T^4) + 288*((4*T)^2*(4*T^3+T^3*F)^2)/(T^3)^4 := by
          rw [div_pow, ← pow_mul]
          gcongr
          linarith
      _ = _ := by field_simp; ring

end OracleCount.SlopeRule

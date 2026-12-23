module

public import GridH1.VisitBound
public import Tolerance.CalmCount
public import Tolerance.CalmScales
import Mathlib.Tactic

/-! # Few bins with almost the same loss

For every density with f ≥ lam > 0 and f' in L² and every h in (0,1] there is one variable V with
mean at most A √T min(h^(-1/2), n^(1/2)), T = n^(1/3). Each partition B with a loss of the usual
order can be replaced by one with at most V bins, and each of its bins costs at most h^3 more. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
variable {f g : ℝ → ℝ} {lam : ℝ}

/-- The share of the cells in probability time that meet a cell that is not calm. -/
theorem rough_time (hf : PosDens f g lam) {hi h : ℝ} (sp : Spot f lam hi 0 1) (hh : 0 < h)
    (N p : ℕ) : ((timeCells f N p (roughCells g h N)).card:ℝ) ≤
      min 1 ((hi+2)*((∫ x in (0:ℝ)..1, g x ^ 2)+1)/h^3/8^N)*2^(N+p) := by
  have hhi := sp.hi_pos
  have hΓ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have h1 := timeCells_card (f := f) hf sp N p (A := roughCells g h N)
    fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  obtain ⟨h2, h3⟩ := le_min_iff.mp h1
  rw [min_mul_of_nonneg _ _ (by positivity), one_mul]
  refine le_min h2 (h3.trans ?_)
  have h4 := (rough_card hf.sq hh N).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  calc _ ≤ (Γ+1)/h^3/8^N*2^N*((hi+2)*2^p) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- The depths for a sample of size n. -/
theorem depths {p n : ℕ} {T : ℝ} (hT : 2 ≤ T) (hn : (n:ℝ) = T^3) (hp : 2*(2:ℝ)^p ≤ n) :
    ∃ d J M : ℕ, Scales n T d J ∧ T ≤ 2^d ∧ M+p = d+J ∧ (n:ℝ)*width (M+p) ≤ 2 ∧
      (2:ℝ)^(M+p) ≤ n ∧ ((M:ℝ)+1) ≤ 3*(1+log n) := by
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  obtain ⟨d, J, hd, hJ, hj⟩ := upper_scales hT hn
  have hTd : T ≤ 2^d := by
    have h := (hj 0 (Nat.zero_le _)).2.2
    rw [Nat.add_zero, pow_zero, sqrt_one, div_one, sqrt_le_left hT'.le, hn] at h
    have h1 : T*width d ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ (show 0 < T^2 by positivity)
      linarith
    have h2 := width_mul d
    push_cast at h2
    exact le_of_mul_le_mul_right (by linarith) (width_pos d)
  have hle : p ≤ d+J := by
    by_contra! h
    have h1 := width_anti h
    have h2 := width_mul p
    push_cast at h2
    have h3 : (n:ℝ)*width p < 2 := (mul_lt_mul_of_pos_left h1 hn0).trans_le hJ
    nlinarith [width_pos p]
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le' hle
  have h1 : (2:ℝ)^(d+J) ≤ n := by
    have h2 := (hj J le_rfl).2.1
    have h3 := width_mul (d+J)
    push_cast at h3
    calc (2:ℝ)^(d+J) = 2^(d+J)*1 := (mul_one _).symm
      _ ≤ 2^(d+J)*(n*width (d+J)) := by gcongr
      _ = n*(2^(d+J)*width (d+J)) := by ring
      _ = n := by rw [h3, mul_one]
  refine ⟨d, J, M, ⟨hn, hd, fun j h => (hj j h).1, fun j h => (hj j h).2.1⟩, hTd, hM.symm, ?_, ?_,
    ?_⟩
  · rw [← hM]; exact hJ
  · rw [← hM]; exact h1
  · have h2 := log_le_log (by positivity) h1
    rw [log_pow] at h2
    have h3 : (M:ℝ) ≤ (d+J:ℕ) := by exact_mod_cast (by omega : M ≤ d+J)
    have h4 : (0:ℝ) ≤ (d+J:ℕ) := Nat.cast_nonneg _
    nlinarith [log_two_gt_d9]

/-- All bounds for visited cells on one event of probability one. -/
theorem calm_bounds (hf : PosDens f g lam) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ (A C : ℝ) (p : ℕ), 0 ≤ A ∧
    1 ≤ C ∧ (1/2:ℝ)^p ≤ lam ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 → 2*(2:ℝ)^p ≤ n →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∃ (M : ℕ) (V : ℕ → (Fin n → ℝ) → ℝ) (Z : (Fin n → ℝ) → ℝ),
      (2:ℝ)^M ≤ n ∧ ((M:ℝ)+1) ≤ 3*(1+log n) ∧
      (∀ N ≤ M, Integrable (V N) (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V N X) ∧
        ∫ X, V N X ∂iidLaw (densLaw f) n ≤
          A*(√T*(√((2:ℝ)^N)*(min 1 (C/h^3/8^N))^(17/100:ℝ)) + (1+log n))) ∧
      Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ A*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → (n:ℝ)*lossOf f X B ≤ D X →
        ∃ Q, FreePartition Q ∧ lossOf f X Q ≤ lossOf f X B + h^3*Q.card ∧
          (Q.card:ℝ) ≤ 3 + 8*∑ N ∈ Finset.range M, V N X + 8*Z X +
            (16*((skip ((min 1 (C/h^3/8^M))^2):ℝ)+1)+2)*V M X := by
  have hlam := hf.pos
  obtain ⟨hi, sp⟩ := hf.spot
  have hhi := sp.hi_pos
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hlam (show (1/2:ℝ) < 1 by norm_num)
  obtain ⟨A₁, hA₁, hsmall⟩ := wide_visit (A₀ := A₀/lam) (by positivity)
  obtain ⟨D₁, hD₁, htally⟩ := tree_tally
  have hΓ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨C, hC⟩ : ∃ C, C = (hi+2)*((∫ x in (0:ℝ)..1, g x ^ 2)+1) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]; exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hp2 : 1 ≤ √((2:ℝ)^p) := one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
  refine ⟨A₁*√((2:ℝ)^p) + D₁, C, p, by positivity, hC1, hp.le, ?_⟩
  intro n T hT hn hnp D hD hD0 hDi hDm h hh hh1
  have := hf.prob
  have hT' : 0 < T := by linarith
  have hn0' : (0:ℝ) < n := by rw [hn]; positivity
  have hn0 : 0 < n := by exact_mod_cast hn0'
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  obtain ⟨d, J, M, hs, hTd, hM, hw, h2M, hMlog⟩ := depths hT hn hnp
  have hV (N : ℕ) (hN : N ≤ M) := hsmall n T d J (by linarith) hTd hs hf (fun X => D X/lam)
    (hD.div_const _) (fun X => div_nonneg (hD0 X) hlam.le) (hDi.div_const _)
    (by rw [integral_div, div_mul_eq_mul_div]; gcongr) (N+p) (by omega)
    (timeCells f N p (roughCells g h N)) (min 1 (C/h^3/8^N)) (by positivity) (min_le_left _ _)
    (hC ▸ rough_time hf sp hh N p)
  choose! V hVi hV0 hVm hVa using hV
  obtain ⟨Z, hZ, hZ0, hZm, hZa⟩ := htally n (M+p) hn0 hw hf.toDens
  refine ⟨M, V, Z, (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right M p)).trans h2M, hMlog,
    fun N hN => ⟨hVi N hN, hV0 N hN, (hVm N hN).trans ?_⟩, hZ, hZ0, hZm.trans ?_, ?_⟩
  · have hr := sqrt_nonneg T
    have h1 : 0 ≤ √T*(√((2:ℝ)^N)*(min 1 (C/h^3/8^N))^(17/100:ℝ)) := by positivity
    have h2 : A₁*(1+log n) ≤ A₁*√((2:ℝ)^p)*(1+log n) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA₁ hp2) (by positivity)
    have h3 : 0 ≤ D₁*(√T*(√((2:ℝ)^N)*(min 1 (C/h^3/8^N))^(17/100:ℝ)) + (1+log n)) := by
      positivity
    rw [pow_add, sqrt_mul (by positivity)]
    linarith
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have hVall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ N, N ≤ M → ∀ v : ℝ → ℝ,
        HasEnergyOn v 0 1 (2*(D X/lam)) → ∀ P : Finset ℝ, Knots f X v P →
        ((P.image (cellOf (N+p)) ∩ timeCells f N p (roughCells g h N)).card:ℝ) ≤ V N X ∧
        (d ≤ N+p → (nodes (N+p) (P.image (cellOf (N+p)) ∩ timeCells f N p (roughCells g h N)):ℝ) ≤
          (skip ((min 1 (C/h^3/8^N))^2)+1)*V N X) := by
      refine ae_all_iff.mpr fun N => ?_
      by_cases hN : N ≤ M
      · filter_upwards [hVa N hN] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hN h).elim
    filter_upwards [hVall, hZa, hf.reg n] with X hX hXZ hR B hB hL
    obtain ⟨B', hB', hL', hgap⟩ := drop_empties hf.cont X hB
    obtain ⟨Q, hQ, hK, hQL, hQC⟩ := calm_thin (C := InCalm g h) (η := h^3) hf.cont X hB'
      (by positivity) (fun l r l' r' h h1 h2 => h.mono h1 h2)
      (fun l r hlr hc => hc.bias_le hf.toDens hlr)
    obtain ⟨v, hv, hk⟩ := pos_knots hf hR.mem hT' hn hB' (hD0 X) (hL'.symm ▸ hL)
    refine ⟨Q, hQ, by rw [← hL']; exact hQL, ?_⟩
    exact thin_count (X := X) hf hn0 hB' hgap hQ hK hQC hp.le (V := fun N => V N X) (Z := Z X)
      (fun N hN => (hX N hN v hv _ hk).1) ((hX M le_rfl v hv _ hk).2 (by omega))
      (hXZ _ fun l hl => Finset.mem_range.mp
        (Finset.mem_inter.mp (Finset.mem_inter.mp hl).2).2)

/-- **Few bins with almost the same loss**, for all partitions with a loss of the usual order. -/
theorem few_mean (hf : PosDens f g lam) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∃ A n₀ : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 → n₀ ≤ n →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(√T*min (1/√h) (√n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → (n:ℝ)*lossOf f X B ≤ D X →
        ∃ Q, FreePartition Q ∧ lossOf f X Q ≤ lossOf f X B + h^3*Q.card ∧ (Q.card:ℝ) ≤ V X := by
  obtain ⟨A, C, p, hA, hC, -, hall⟩ := calm_bounds hf hA₀
  have hC0 : 0 < C := by linarith
  have ht := tailSum_nonneg
  let c := C^(1/6:ℝ)
  have hc : 0 < c := by positivity
  refine ⟨3 + 8*A*((6+tailSum)*c) + 11000*A*c + 60000*A, 2*2^p, by positivity, ?_⟩
  intro n T hT hn hnp D hD hD0 hDi hDm h hh hh1
  have := hf.prob
  have hT' : 0 < T := by linarith
  have hn1 : (1:ℝ) ≤ n := by rw [hn]; exact one_le_pow₀ (by linarith)
  obtain ⟨M, V, Z, h2M, hMlog, hV, hZ, hZ0, hZm, hae⟩ :=
    hall n T hT hn hnp D hD hD0 hDi hDm h hh hh1
  set r : ℝ := (skip ((min 1 (C/h^3/8^M))^2):ℝ)+1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [Nat.cast_nonneg (α := ℝ) (skip ((min 1 (C/h^3/8^M))^2))]
  have hsum : Integrable (fun X => ∑ N ∈ Finset.range M, V N X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun N hN => (hV N (Finset.mem_range.mp hN).le).1
  have hi1 : Integrable (fun X => 3 + 8*∑ N ∈ Finset.range M, V N X) (iidLaw (densLaw f) n) :=
    (integrable_const _).add (hsum.const_mul 8)
  have hi2 := hi1.add (hZ.const_mul 8)
  have hi3 := (hV M le_rfl).1.const_mul (16*r+2)
  refine ⟨fun X => 3 + 8*∑ N ∈ Finset.range M, V N X + 8*Z X + (16*r+2)*V M X, hi2.add hi3,
    fun X => ?_, ?_, hae⟩
  · have h1 := Finset.sum_nonneg fun N hN => (hV N (Finset.mem_range.mp hN).le).2.1 X
    have h2 := (hV M le_rfl).2.1 X
    have h3 := hZ0 X
    positivity
  have e1 := integral_add hi2 hi3
  have e2 := integral_add hi1 (hZ.const_mul 8)
  have e3 := integral_add (integrable_const (3:ℝ) (μ := iidLaw (densLaw f) n)) (hsum.const_mul 8)
  rw [integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun N hN => (hV N (Finset.mem_range.mp hN).le).1] at e3
  rw [integral_const_mul] at e1 e2
  refine (e1.trans (congrArg (· + _) (e2.trans (congrArg (· + _) e3)))).le.trans ?_
  set L := 1+log n with hL
  set b := min (1/√h) (√(n:ℝ)) with hb
  have hL1 : 1 ≤ L := by linarith [log_natCast_nonneg n]
  have hb1 : 1 ≤ b := le_min (by
    rw [le_div_iff₀ (by positivity), one_mul]; exact sqrt_le_one.mpr hh1) (one_le_sqrt.mpr hn1)
  have hR1 : 1 ≤ √T := one_le_sqrt.mpr (by linarith)
  have hLT : L^2 ≤ 169*√T := log_sq_small (by linarith) hn
  have hS : √T*1 ≤ √T*b := by gcongr
  have k1 := depth_sum (Q := M) hC hh h2M
  have k2 := depth_last (N := M) hC hh h2M
  have k3 : r ≤ 5*((M:ℝ)+1) := skip_depth hC hh hh1
  rw [← hr] at k2
  set F := √((2:ℝ)^M)*(min 1 (C/h^3/8^M))^(17/100:ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  have m1 : ∑ N ∈ Finset.range M, ∫ X, V N X ∂iidLaw (densLaw f) n ≤
      A*(√T*((6+tailSum)*c*b)) + 3*L*(A*L) := by
    refine (Finset.sum_le_sum fun N hN => (hV N (Finset.mem_range.mp hN).le).2.2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_add]
    refine add_le_add (by gcongr) ?_
    have : (M:ℝ) ≤ 3*L := by linarith
    calc A*(M*L) ≤ A*(3*L*L) := by gcongr
      _ = _ := by ring
  have m2 : (16*r+2)*∫ X, V M X ∂iidLaw (densLaw f) n ≤
      18*(A*(√T*(602*c*b))) + 18*(15*L*(A*L)) := by
    have h1 := (hV M le_rfl).2.2
    calc _ ≤ 18*r*(A*(√T*F + L)) :=
          mul_le_mul (by linarith) h1 (integral_nonneg (hV M le_rfl).2.1) (by positivity)
      _ = 18*(A*(√T*(r*F))) + 18*(r*(A*L)) := by ring
      _ ≤ _ := by
        have : r ≤ 15*L := by linarith
        gcongr
  have m3 : A*L^2 ≤ 169*A*(√T*b) := by
    calc A*L^2 ≤ A*(169*√T) := by gcongr
      _ ≤ A*(169*(√T*b)) := by gcongr; linarith
      _ = _ := by ring
  have m4 : A*L ≤ A*L^2 := by gcongr; nlinarith
  have m5 : 0 ≤ A*c*(√T*b) := by positivity
  have m6 : 0 ≤ A*(√T*b) := by positivity
  linarith

end OracleCount.Tolerance

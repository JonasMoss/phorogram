module

public import GridH1.VisitBound
public import PilotFine.Blocks
public import PilotFine.Curve
public import PilotFine.Step

/-! # Visited stopped cells, for all pilots at once

`stopped_mean` and `visitBound` of `GridH1` for best fits to targets with slope bound φ + a, where φ
is fixed and a is a step function on blocks of length about n^(-1/3) that may depend on the sample.
The stopped cells are those of φ + a in place of |f'|. The case a = 0 is that of a fixed bound. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open SharpRisk GridH1
variable {f g φ : ℝ → ℝ} {lam T : ℝ} {n : ℕ}

/-- The sum over the depths of the bounds for visited cells of share min(1, C/(w⁵ 32^N)). -/
theorem depth_sum {C w A₁ : ℝ} {p Q : ℕ} (hC : 0 < C) (hw : 0 < w) (hw1 : w ≤ 1) (hA₁ : 0 ≤ A₁)
    (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hQn : (Q:ℝ)+1 ≤ 3*(1+log n)) {e : ℕ → ℝ}
    (he : ∀ N ≤ Q, e N ≤ A₁*(√T*√((2:ℝ)^(N+p))*(min 1 (C/w^5/32^N))^(1/8:ℝ) + (1+log n))) :
    ∑ N ∈ Finset.range (Q+1), e N ≤ A₁*(√((2:ℝ)^p)*(19*C^(1/10:ℝ))+507)*√(T/w) := by
  have hT' : 0 < T := by linarith
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  let M := C/w^5
  have hM : 0 < M := by positivity
  have hTw : √T ≤ √(T/w) := sqrt_le_sqrt (le_div_self hT'.le hw hw1)
  have e1 : √T*M^(1/10:ℝ) = C^(1/10:ℝ)*√(T/w) := by
    have : (w^5)^(1/10:ℝ) = √w := by
      rw [← rpow_natCast, ← rpow_mul hw.le, sqrt_eq_rpow]; norm_num
    simp only [M]
    rw [div_rpow hC.le (by positivity), this, sqrt_div hT'.le]; ring
  calc _ ≤ ∑ N ∈ Finset.range (Q+1),
        (A₁*√T*√((2:ℝ)^p)*(√((2:ℝ)^N)*(min 1 (M/32^N))^(1/8:ℝ)) + A₁*(1+log n)) := by
        refine Finset.sum_le_sum fun N hN => (he N (Finset.mem_range_succ_iff.mp hN)).trans_eq ?_
        rw [pow_add, sqrt_mul (by positivity)]; ring
    _ = A₁*√T*√((2:ℝ)^p)*(∑ N ∈ Finset.range (Q+1), √((2:ℝ)^N)*(min 1 (M/32^N))^(1/8:ℝ)) +
        ((Q:ℝ)+1)*(A₁*(1+log n)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_add_one]
    _ ≤ A₁*√T*√((2:ℝ)^p)*(19*M^(1/10:ℝ)) + 3*(1+log n)*(A₁*(1+log n)) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_shares hM _) (by positivity))
        (mul_le_mul_of_nonneg_right hQn (by positivity))
    _ = A₁*√((2:ℝ)^p)*19*(√T*M^(1/10:ℝ)) + 3*A₁*(1+log n)^2 := by ring
    _ ≤ A₁*√((2:ℝ)^p)*19*(C^(1/10:ℝ)*√(T/w)) + 3*A₁*(169*√(T/w)) := by
      rw [e1]
      have h2 := (log_sq_small hT hn).trans (mul_le_mul_of_nonneg_left hTw (by norm_num))
      gcongr
    _ = _ := by ring

/-- **Visited cells of variable size.** One variable V for all partitions on the grid whose
curve satisfies `Few` with a variable D of mean at most A₀ n^(1/3), and for all step functions a of
mean square at most R. -/
theorem few_stopped (hf : PosDens f g lam) {A₀ R : ℝ} (hA₀ : 0 ≤ A₀) (hR : 0 ≤ R) :
    ∃ A n₀ : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 2 ≤ T → T ≤ 2^d → Scales n T d J →
    (n:ℝ)*width (d+J) ≤ 2 → ∀ G : ℕ, 0 < G →
    n₀*(G:ℝ) ≤ n → ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw (densLaw f) n) → ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∀ φ, SqInt φ → ∫ x in (0:ℝ)..1, φ x ^ 2 ≤ R → ∀ w : ℝ, 0 < w → w ≤ 1 →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*√(T/w) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v, Few v d J (D X) → ∀ B,
        PartitionOn (OnGrid G) B → Knots f X v ((posKnots B).image (prim f)) →
        ∀ a : ℕ → ℝ, ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d →
        (((posKnots B).image (stopCell (fun x => φ x + blockFun d a x) w)).card:ℝ) ≤ V X := by
  have hlam := hf.pos
  obtain ⟨hi, sp⟩ := hf.spot
  have hhi := sp.hi_pos
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hlam (show (1/2:ℝ) < 1 by norm_num)
  obtain ⟨A₁, hA₁, hsmall⟩ := visited_in hA₀
  obtain ⟨A₂, hA₂, hblock⟩ := visited_blocks hA₀
  let C : ℝ := (hi+2)*(1+R)
  have hC : 0 < C := by positivity
  let C₁ : ℝ := √((2:ℝ)^p)*(19*C^(1/10:ℝ))+507
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨1+8*(A₁+(A₂+2))*C₁, 4*2^p, by positivity, ?_⟩
  intro n T d J hT hTd hs hJ G hG hGn D hD0 hDi hDm φ hφ hφR w hw hw1
  have := hf.prob
  have hn := hs.cube
  have hT' : 0 < T := by linarith
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  -- the depth Q at which the cells separate the grid points
  obtain ⟨Q, hQ, hQ2⟩ := separating_depth hG
  have hQJ : Q+p ≤ d+J := by
    by_contra! h
    have h1 := width_anti h
    have h2 : width (Q+p)*2^p = width Q := by
      unfold width; rw [pow_add, mul_assoc, ← mul_pow]; norm_num
    have h3 : (n:ℝ)*width (Q+p) < 2 := (mul_lt_mul_of_pos_left h1 hn0).trans_le hJ
    have h4 : (n:ℝ)*width Q < 2*2^p := by
      rw [← h2, ← mul_assoc]; gcongr
    have h5 : 2*2^p ≤ (n:ℝ)*(1/(2*G)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_left hQ2 hn0.le]
  have hQn : ((Q:ℝ)+1) ≤ 3*(1+log n) := by
    have h1 : (2:ℝ)^(d+J) ≤ n := by
      have h2 := hs.count J le_rfl
      have h3 := width_mul (d+J)
      push_cast at h3
      calc (2:ℝ)^(d+J) = 2^(d+J)*1 := (mul_one _).symm
        _ ≤ 2^(d+J)*(n*width (d+J)) := by gcongr
        _ = n*(2^(d+J)*width (d+J)) := by ring
        _ = n := by rw [h3, mul_one]
    have h2 := log_le_log (by positivity) h1
    rw [log_pow] at h2
    have h3 : (Q:ℝ) ≤ (d+J:ℕ) := by exact_mod_cast (by omega : Q ≤ d+J)
    have h4 : (0:ℝ) ≤ (d+J:ℕ) := Nat.cast_nonneg _
    nlinarith [log_two_gt_d9]
  let w₁ := w/2
  have hw₁ : 0 < w₁ := half_pos hw
  let μ (N : ℕ) : ℝ := min 1 (C/w₁^5/32^N)
  have hμ (N : ℕ) : 0 < μ N := lt_min one_pos (by positivity)
  have hμ1 (N : ℕ) : μ N ≤ 1 := min_le_left _ _
  -- the fixed part of the slope
  let S (N : ℕ) := timeCells f N p (coarseCells φ w₁ N)
  have hS (N : ℕ) : ((S N).card:ℝ) ≤ μ N*2^(N+p) := by
    have h1 := timeCells_card (f := f) hf sp N p (A := coarseCells φ w₁ N)
      fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    obtain ⟨h2, h3⟩ := le_min_iff.mp h1
    rw [min_mul_of_nonneg _ _ (by positivity), one_mul]
    refine le_min h2 (h3.trans ?_)
    have h4 := (coarse_card hφ.sq hw₁ N).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    calc _ ≤ ((∫ x in (0:ℝ)..1, φ x ^ 2)+1)/w₁^5/32^N*2^N*((hi+2)*2^p) := by gcongr
      _ ≤ (R+1)/w₁^5/32^N*2^N*((hi+2)*2^p) := by gcongr
      _ = _ := by simp only [C]; rw [pow_add]; ring
  have hV (N : ℕ) (hN : N ≤ Q) := hsmall n T d J (by linarith) hTd hs hf.toDens D hD0 hDi hDm
    (N+p) (by omega) (S N) (μ N) (hμ N) (hμ1 N) (hS N)
  choose! V hVi hV0 hVm hVa using hV
  -- the step functions
  have hU (N : ℕ) (hN : N ≤ Q) : ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧
      (∀ X, 0 ≤ U X) ∧ ∫ X, U X ∂iidLaw (densLaw f) n ≤
        (A₂+2)*(√T*√((2:ℝ)^(N+p))*(μ N)^(1/8:ℝ) + (1+log n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v, Few v d J (D X) → ∀ P : Finset ℝ,
        (∀ x ∈ P, 0 < x ∧ x ≤ 1) → Knots f X v (P.image (prim f)) →
        ∀ a : ℕ → ℝ, ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d →
        ((P.image (cellOf N) ∩ coarseCells (blockFun d a) w₁ N).card:ℝ) ≤ 2*U X := by
    have hq : 0 ≤ √T*√((2:ℝ)^(N+p))*(μ N)^(1/8:ℝ) := by have := hμ N; positivity
    rcases lt_or_ge N d with hNd | hNd
    · refine ⟨fun _ => μ N*2^N, integrable_const _, fun _ => by have := hμ N; positivity, ?_, ?_⟩
      · rw [integral_const, probReal_univ, one_smul]
        have h2 : √((2:ℝ)^N) ≤ 2*√T := by
          rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hT'.le]
          have : (2:ℝ)^N ≤ 2^d := pow_le_pow_right₀ (by norm_num) hNd.le
          linarith [hs.root]
        have h3 : μ N ≤ (μ N)^(1/8:ℝ) := by
          have := rpow_le_rpow_of_exponent_ge (hμ N) (hμ1 N) (show (1/8:ℝ) ≤ 1 by norm_num)
          rwa [rpow_one] at this
        have h4 : √((2:ℝ)^N) ≤ √((2:ℝ)^(N+p)) :=
          sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (by omega))
        have h5 := (hμ N).le
        have h6 : μ N*2^N ≤ 2*(√T*√((2:ℝ)^(N+p))*(μ N)^(1/8:ℝ)) := by
          calc μ N*2^N = μ N*(√((2:ℝ)^N)*√((2:ℝ)^N)) := by rw [mul_self_sqrt (by positivity)]
            _ ≤ (μ N)^(1/8:ℝ)*(2*√T*√((2:ℝ)^(N+p))) := by gcongr
            _ = _ := by ring
        nlinarith [mul_nonneg hA₂ hq, mul_nonneg hA₂ hlog]
      · refine ae_of_all _ fun X v _ P _ _ a ha => ?_
        have h1 := coarse_card (blockFun_sqInt d a).sq hw₁ N
        have h2 : ∫ x in (0:ℝ)..1, blockFun d a x ^ 2 ≤ R := by
          have h3 := width_mul d
          push_cast at h3
          rw [blockFun_sq]
          calc _ ≤ width d*(R*2^d) := mul_le_mul_of_nonneg_left ha (width_pos d).le
            _ = R*(2^d*width d) := by ring
            _ = R := by rw [h3, mul_one]
        have h3 : min 1 (((∫ x in (0:ℝ)..1, blockFun d a x ^ 2)+1)/w₁^5/32^N) ≤ μ N := by
          refine min_le_min_left _ ?_
          gcongr
          simp only [C]
          nlinarith
        have h4 : ((P.image (cellOf N) ∩ coarseCells (blockFun d a) w₁ N).card:ℝ) ≤
            (coarseCells (blockFun d a) w₁ N).card :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
        have h5 : 0 ≤ μ N*2^N := by have := hμ N; positivity
        have h6 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ 2^N by positivity)
        linarith
    · have eN : d+(N+p-d) = N+p := by omega
      obtain ⟨U, h1, h2, h3, h4⟩ := hblock n T d J (by linarith) hTd hs hf.toDens D hD0 hDi hDm
        (N+p-d) (by omega) (μ N) (hμ N) (hμ1 N)
      rw [eN] at h3
      refine ⟨U, h1, h2, h3.trans ?_, ?_⟩
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · filter_upwards [h4] with X hX v hv P hP hk a ha
        have h5 := visited_time (N := N) (p := p) hf hP hp.le (coarseCells (blockFun d a) w₁ N)
        have h6 := timeCells_card (f := f) hf sp d 0 (A := highBlocks d a w₁ N)
          fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have h7 : ((timeCells f d 0 (highBlocks d a w₁ N)).card:ℝ) ≤ μ N*2^d := by
          obtain ⟨h8, h9⟩ := le_min_iff.mp h6
          rw [min_mul_of_nonneg _ _ (by positivity), one_mul]
          refine le_min h8 (h9.trans ?_)
          calc _ ≤ (1+R)/w₁^5/32^N*2^d*((hi+2)*2^0) := by
                have := highBlocks_card hw₁ ha N
                gcongr
            _ = _ := by simp only [C]; ring
        have h8 := hX v hv _ hk _ h7
        rw [eN] at h8
        have h9 : (P.image (prim f)).image (cellOf (N+p)) ∩
            timeCells f N p (coarseCells (blockFun d a) w₁ N) ⊆
            ((P.image (prim f)).image (cellOf (N+p))).filter fun k =>
              k/2^(N+p-d) ∈ timeCells f d 0 (highBlocks d a w₁ N) := fun k hk => by
          obtain ⟨a1, a2⟩ := Finset.mem_inter.mp hk
          exact Finset.mem_filter.mpr ⟨a1, timeCells_block hf hNd
            (fun j hj => coarse_block hw₁ hNd hj) a2⟩
        have h10 := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card h9)).trans h8
        have h11 := Nat.cast_le (α := ℝ).mpr h5
        push_cast at h11
        linarith
  choose! U hUi hU0 hUm hUa using hU
  have hr (N : ℕ) (hN : N ∈ Finset.range (Q+1)) : N ≤ Q := Finset.mem_range_succ_iff.mp hN
  have hVs : Integrable (fun X => ∑ N ∈ Finset.range (Q+1), V N X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun N hN => hVi N (hr N hN)
  have hUs : Integrable (fun X => ∑ N ∈ Finset.range (Q+1), U N X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun N hN => hUi N (hr N hN)
  have hVU : Integrable (fun X => 4*(∑ N ∈ Finset.range (Q+1), V N X) +
      4*∑ N ∈ Finset.range (Q+1), U N X) (iidLaw (densLaw f) n) :=
    (hVs.const_mul 4).add (hUs.const_mul 4)
  refine ⟨fun X => 1 + (4*(∑ N ∈ Finset.range (Q+1), V N X) + 4*∑ N ∈ Finset.range (Q+1), U N X),
    (integrable_const _).add hVU, fun X => ?_, ?_, ?_⟩
  · have h1 := Finset.sum_nonneg fun N hN => hV0 N (hr N hN) X
    have h2 := Finset.sum_nonneg fun N hN => hU0 N (hr N hN) X
    linarith
  · rw [integral_add (integrable_const _) hVU, integral_const, probReal_univ,
      one_smul, integral_add (hVs.const_mul 4) (hUs.const_mul 4), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun N hN => hVi N (hr N hN),
      integral_finsetSum _ fun N hN => hUi N (hr N hN)]
    have hw₁1 : w₁ ≤ 1 := by simp only [w₁]; linarith
    have h1 := depth_sum (e := fun N => ∫ X, V N X ∂iidLaw (densLaw f) n) hC hw₁ hw₁1 hA₁
      (by linarith : 1 ≤ T) hn hQn hVm
    have h2 := depth_sum (e := fun N => ∫ X, U N X ∂iidLaw (densLaw f) n) hC hw₁ hw₁1
      (by positivity : 0 ≤ A₂+2) (by linarith : 1 ≤ T) hn hQn hUm
    have h3 : √(T/w₁) ≤ 2*√(T/w) := by
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
      simp only [w₁]
      have : 0 < T/w := by positivity
      rw [div_div_eq_mul_div, mul_div_right_comm]
      linarith
    have h4 : 1 ≤ √(T/w) := one_le_sqrt.mpr ((one_le_div hw).mpr (by linarith))
    have h5 : A₁*C₁*√(T/w₁) ≤ A₁*C₁*(2*√(T/w)) := by gcongr
    have h6 : (A₂+2)*C₁*√(T/w₁) ≤ (A₂+2)*C₁*(2*√(T/w)) := by gcongr
    linarith
  · have hVall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ N, N ≤ Q → ∀ v : ℝ → ℝ,
        Few v d J (D X) → ∀ P : Finset ℝ, Knots f X v P →
        ((P.image (cellOf (N+p)) ∩ S N).card:ℝ) ≤ V N X := by
      refine ae_all_iff.mpr fun N => ?_
      by_cases hN : N ≤ Q
      · filter_upwards [hVa N hN] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hN h).elim
    have hUall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ N, N ≤ Q → ∀ v, Few v d J (D X) →
        ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x ∧ x ≤ 1) → Knots f X v (P.image (prim f)) →
        ∀ a : ℕ → ℝ, ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d →
        ((P.image (cellOf N) ∩ coarseCells (blockFun d a) w₁ N).card:ℝ) ≤ 2*U N X := by
      refine ae_all_iff.mpr fun N => ?_
      by_cases hN : N ≤ Q
      · filter_upwards [hUa N hN] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hN h).elim
    filter_upwards [hVall, hUall] with X hX hX' v hv B hB hk a ha
    have hP (x) (hx : x ∈ posKnots B) := posKnots_mem hB hx
    have hsep := grid_separated (P := posKnots B) hG (fun x hx => ⟨(hP x hx).1, by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, -, hi⟩ := (hB.knots e (Finset.mem_filter.mp he).1).1
      exact ⟨i, hi⟩⟩) hQ
    have h1 := GridH1.stop_count (g := fun x => φ x + blockFun d a x) (w := w) hP hsep
    have h2 : ∑ N ∈ Finset.range (Q+1), (((posKnots B).image (cellOf N) ∩
        coarseCells (fun x => φ x + blockFun d a x) w N).card:ℝ) ≤
        ∑ N ∈ Finset.range (Q+1), (2*V N X + 2*U N X) := by
      refine Finset.sum_le_sum fun N hN => ?_
      have h3 := visited_time (N := N) (p := p) hf hP hp.le (coarseCells φ w₁ N)
      have h4 := hX N (hr N hN) v hv _ hk
      have h5 := hX' N (hr N hN) v hv _ hP hk a ha
      have h6 : (posKnots B).image (cellOf N) ∩
          coarseCells (fun x => φ x + blockFun d a x) w N ⊆
          ((posKnots B).image (cellOf N) ∩ coarseCells φ w₁ N) ∪
          ((posKnots B).image (cellOf N) ∩ coarseCells (blockFun d a) w₁ N) := by
        rw [← Finset.inter_union_distrib_left]
        exact Finset.inter_subset_inter_left (coarse_add hφ (blockFun_sqInt d a) hw N)
      have h7 := (Finset.card_le_card h6).trans (Finset.card_union_le _ _)
      have h8 := h7.trans (Nat.add_le_add_right h3 _)
      refine (Nat.cast_le.mpr h8).trans ?_
      push_cast
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    refine (Nat.cast_le.mpr h1).trans ?_
    push_cast
    linarith

/-- The depths that go with blocks of a given length between 1/(2T) and 1/T. -/
theorem scales_of {d : ℕ} (hT : 2 ≤ T) (hn : (n:ℝ) = T^3) (hd : T ≤ 2^d) (hd' : (2:ℝ)^d ≤ 2*T) :
    ∃ J, Scales n T d J ∧ (n:ℝ)*width (d+J) ≤ 2 := by
  have hT' : 0 < T := by linarith
  have hn' : 4*T ≤ (n:ℝ) := by
    rw [hn]
    nlinarith [mul_nonneg (show 0 ≤ T^2 - 4 by nlinarith) hT'.le]
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hw := width_mul d
  push_cast at hw
  have hW := width_pos d
  have h1 : 1/(2*T) ≤ width d := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : width d ≤ 1/T := by
    rw [le_div_iff₀ hT']; nlinarith
  obtain ⟨k, hk, hk'⟩ := covering_radius (by positivity : 0 < 1/(n:ℝ))
    ((div_le_one hn₀).mpr (by linarith))
  have hdk : d ≤ k := by
    by_contra! h
    apply (width_anti h).not_ge
    refine hk'.trans (le_trans ?_ h1)
    rw [← mul_div_assoc, div_le_div_iff₀ hn₀ (by positivity)]
    linarith
  refine ⟨k-d, ⟨hn, hd', fun j _ => ?_, fun j hj => ?_⟩, ?_⟩
  · exact (width_anti.antitone (Nat.le_add_right d j)).trans
      (h2.trans (one_div_le_one_div_of_le (by norm_num) hT))
  · rw [mul_comm]
    exact (div_le_iff₀ hn₀).mp (hk.trans (width_anti.antitone (by omega)))
  · rw [Nat.add_sub_of_le hdk, mul_comm]
    exact (le_div_iff₀ hn₀).mp (by simpa only [← mul_div_assoc, mul_one] using hk')

theorem blockFun_mean {d : ℕ} {a : ℕ → ℝ} {R : ℝ}
    (ha : ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d) :
    ∫ x in (0:ℝ)..1, blockFun d a x ^ 2 ≤ R := by
  have h3 := width_mul d
  push_cast at h3
  rw [blockFun_sq]
  calc _ ≤ width d*(R*2^d) := mul_le_mul_of_nonneg_left ha (width_pos d).le
    _ = R*(2^d*width d) := by ring
    _ = R := by rw [h3, mul_one]

/-- The bound for visited cells that the level sum needs, for all pilots at once. -/
theorem pilot_visit (hf : PosDens f g lam) (E : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n:ℝ)^(1/3:ℝ) ≤ 2^d →
    (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) → ∀ G : ℕ, 0 < G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
    ∀ φ, SqInt φ → ∫ x in (0:ℝ)..1, φ x ^ 2 ≤ R → ∀ w : ℝ, 0 < w → w ≤ 1 →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*√((n:ℝ)^(1/3:ℝ)/w) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a : ℕ → ℝ, ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d →
        ∀ p, Continuous p → SlopeBound (fun x => φ x + blockFun d a x) p →
        ∀ B, GridFit p X G B →
        (((posKnots B).image (stopCell (fun x => φ x + blockFun d a x) w)).card:ℝ) ≤ V X := by
  obtain ⟨A₀, hA₀, hcurve⟩ := pilot_curve hf (show 0 ≤ 4*R by positivity)
  obtain ⟨A, n₀, hA, h⟩ := few_stopped hf hA₀ hR
  refine ⟨A, hA, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, max n₀ 0*E ≤ (n:ℝ)^(1/4:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlarge, eventually_ge_atTop 8] with n hn4 hn8 d hd hd' G hG0 hGn φ hφ hφR w hw hw1
  obtain ⟨hT0, hn, _⟩ := cube_scale n
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn8
  have hT2 : 2 ≤ (n:ℝ)^(1/3:ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hT0 ?_
    rw [← hn]; linarith
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  obtain ⟨J, hs, hJ⟩ := scales_of hT2 hn hd hd'
  have hnG : n₀*(G:ℝ) ≤ n := by
    calc n₀*(G:ℝ) ≤ max n₀ 0*(E*(n:ℝ)^(3/4:ℝ)) := by
          have := le_max_left n₀ 0
          gcongr
      _ = max n₀ 0*E*(n:ℝ)^(3/4:ℝ) := by ring
      _ ≤ (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) := by gcongr
      _ = n := by rw [← rpow_add (by linarith)]; norm_num
  obtain ⟨D, hD0, hDi, hDm, hDa⟩ := hcurve n T d J hT' hd hs
  obtain ⟨V, h1, h2, h3, h4⟩ := h n T d J hT2 hd hs hJ G hG0 hnG D hD0 hDi hDm φ hφ hφR w hw hw1
  refine ⟨V, h1, h2, h3, ?_⟩
  filter_upwards [h4, hDa] with X hX hXD a ha p hp hs B hB
  have h5 := sq_add_le hφ (blockFun_sqInt d a) (zero_le_one (α := ℝ))
  have h6 := blockFun_mean ha
  obtain ⟨v, hv, hk⟩ := hXD _ (hφ.add (blockFun_sqInt d a)) (by linarith) p hp hs G B hB
  exact hX v hv B hB.1 hk a ha

end OracleCount.PilotFine

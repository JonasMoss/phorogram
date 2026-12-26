module

public import GridH1.VisitCoarse
public import GridH1.VisitSmall

/-! # Visited stopped cells

The number of stopped cells of length about w with a knot has mean at most A √(n^(1/3)/w), for all
partitions on the grid with bounded loss at once. For minimizers this is `VisitBound`, the
assumption of the upper bound. Only f ≥ lam > 0 and f' in L² are used. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam T : ℝ} {n : ℕ}

/-- The square of the logarithm is at most a constant times √T. -/
theorem log_sq_small (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) : (1+log n)^2 ≤ 169*√T := by
  have hT0 : 0 < T := by linarith
  have h0 : 0 ≤ log T := log_nonneg hT
  have h1 : log n = 3*log T := by rw [hn, log_pow]; norm_num
  have h2 := log_le_rpow_div hT0.le (show (0:ℝ) < 1/4 by norm_num)
  have h3 : 1 ≤ T^(1/4:ℝ) := one_le_rpow hT (by norm_num)
  have h4 : 1+log n ≤ 13*T^(1/4:ℝ) := by rw [h1]; linarith
  have h5 : 0 ≤ 1+log n := by rw [h1]; positivity
  calc (1+log n)^2 ≤ (13*T^(1/4:ℝ))^2 := by gcongr
    _ = 169*√T := by
      rw [mul_pow, ← rpow_natCast (T^(1/4:ℝ)), ← rpow_mul hT0.le, sqrt_eq_rpow]; norm_num

/-- The curve of a partition with bounded loss, at its positive knots. -/
theorem pos_knots (hf : PosDens f g lam) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) {allowed : ℝ → Prop} {B : Bins} (hB : PartitionOn allowed B)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : (n:ℝ)*lossOf f X B ≤ D) :
    ∃ v, HasEnergyOn v 0 1 (2*(D/lam)) ∧ Knots f X v ((posKnots B).image (prim f)) := by
  have hlam := hf.pos
  obtain ⟨v, hv, hk⟩ := fit_curve hf hX hT hn hB
  refine ⟨v, hv.mono le_rfl le_rfl ?_, fun y hy => ?_⟩
  · have h1 := div_le_div_of_nonneg_right hD hlam.le
    have h2 := div_nonneg hD0 hlam.le
    linarith
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h0, h1⟩ := posKnots_mem hB hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have h3 := hf.strict h0
    have h4 := hf.strict.monotone h1
    rw [prim_zero] at h3
    rw [hf.prim_one] at h4
    exact ⟨⟨h3, h4⟩, hk e (Finset.mem_filter.mp he).1⟩

/-- The same random variable controls every subset of knots separated
by a fixed multiple of 1/n, independently of the grid resolution. -/
theorem separated_mean (hf : PosDens f g lam) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∃ A n₀ : ℝ, 0 ≤ A ∧ 1 ≤ n₀ ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 → n₀ ≤ n → ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw (densLaw f) n) → ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∀ w : ℝ, 0 < w → w ≤ 1 →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*√(T/w) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ allowed B, PartitionOn allowed B → (n:ℝ)*lossOf f X B ≤ D X →
        ∀ P ⊆ posKnots B, (∀ x ∈ P, ∀ y ∈ P, x < y → n₀ ≤ n*(y-x)) →
        ((P.image (stopCell g w)).card:ℝ) ≤ V X := by
  have hlam := hf.pos
  obtain ⟨hi, sp⟩ := hf.spot
  have hhi := sp.hi_pos
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hlam (show (1/2:ℝ) < 1 by norm_num)
  obtain ⟨A₁, hA₁, hsmall⟩ := visited_in (A₀ := A₀/lam) (by positivity)
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let C : ℝ := (hi+2)*(Γ+1)
  have hC : 0 < C := by positivity
  let C₁ : ℝ := √((2:ℝ)^p)*(19*C^(1/10:ℝ))
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨1+4*A₁*C₁+2028*A₁, 4*2^p, by positivity, by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p)], ?_⟩
  intro n T hT hn hGn D hD hD0 hDi hDm w hw hw1
  have := hf.prob
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  obtain ⟨d, J, hd, hJ, hj⟩ := upper_scales hT hn
  have hs : Scales n T d J := ⟨hn, hd, fun j h => (hj j h).1, fun j h => (hj j h).2.1⟩
  have hTd : T ≤ 2^d := by
    have h := (hj 0 (Nat.zero_le _)).2.2
    rw [Nat.add_zero, pow_zero, sqrt_one, div_one, sqrt_le_left hT'.le, hn] at h
    have h1 : T*width d ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ (show 0 < T^2 by positivity)
      linarith
    have h2 := width_mul d
    push_cast at h2
    exact le_of_mul_le_mul_right (by linarith) (width_pos d)
  have hpJ : p ≤ d+J := by
    by_contra! h
    have h1 := width_anti h
    have h2 : width p * 2^p = 1 := by unfold width; rw [← mul_pow]; norm_num
    have h3 : (n:ℝ)*width p ≤ 2 := (mul_le_mul_of_nonneg_left h1.le hn0.le).trans hJ
    nlinarith [mul_le_mul_of_nonneg_right hGn (width_pos p).le]
  let Q := d+J-p
  have hQJ : Q+p = d+J := Nat.sub_add_cancel hpJ
  have hQ : (n:ℝ)*width Q < 4*2^p := by
    have h2 : width (Q+p)*2^p = width Q := by
      unfold width; rw [pow_add, mul_assoc, ← mul_pow]; norm_num
    rw [← h2,hQJ,← mul_assoc]
    gcongr
    linarith
  have hQn : ((Q:ℝ)+1) ≤ 3*(1+log n) := by
    have h1 : (2:ℝ)^(d+J) ≤ n := by
      have h2 := (hj J le_rfl).2.1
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
  let M := C/w^5
  have hM : 0 < M := by positivity
  let S (N : ℕ) := timeCells f N p (coarseCells g w N)
  have hS (N : ℕ) : ((S N).card:ℝ) ≤ min 1 (M/32^N)*2^(N+p) := by
    have h1 := timeCells_card (f := f) hf sp N p (A := coarseCells g w N)
      fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    obtain ⟨h2, h3⟩ := le_min_iff.mp h1
    rw [min_mul_of_nonneg _ _ (by positivity), one_mul]
    refine le_min h2 (h3.trans ?_)
    have h4 := (coarse_card hf.sq hw N).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    calc _ ≤ (Γ+1)/w^5/32^N*2^N*((hi+2)*2^p) := by gcongr
      _ = _ := by simp only [M, C]; rw [pow_add]; ring
  have hV (N : ℕ) (hN : N ≤ Q) := hsmall n T d J (by linarith) hTd hs hf (fun X => D X/lam)
    (hD.div_const _) (fun X => div_nonneg (hD0 X) hlam.le) (hDi.div_const _)
    (by rw [integral_div, div_mul_eq_mul_div]; gcongr) (N+p) (by omega) (S N)
    (min 1 (M/32^N)) (by positivity) (min_le_left _ _) (hS N)
  choose! V hVi hV0 hVm hVa using hV
  have hr (N : ℕ) (hN : N ∈ Finset.range (Q+1)) : N ≤ Q := Finset.mem_range_succ_iff.mp hN
  have hVs : Integrable (fun X => ∑ N ∈ Finset.range (Q+1), V N X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun N hN => hVi N (hr N hN)
  refine ⟨fun X => 1 + 4*∑ N ∈ Finset.range (Q+1), V N X,
    (integrable_const _).add (hVs.const_mul 4), fun X => ?_, ?_, ?_⟩
  · have := Finset.sum_nonneg fun N hN => hV0 N (hr N hN) X
    linarith
  · rw [integral_add (integrable_const _) (hVs.const_mul 4), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_finsetSum _ fun N hN => hVi N (hr N hN)]
    have hTw : √T ≤ √(T/w) := sqrt_le_sqrt (le_div_self hT'.le hw hw1)
    have h1T : 1 ≤ √(T/w) := (one_le_sqrt.mpr (by linarith)).trans hTw
    have e1 : √T*M^(1/10:ℝ) = C^(1/10:ℝ)*√(T/w) := by
      have : (w^5)^(1/10:ℝ) = √w := by
        rw [← rpow_natCast, ← rpow_mul hw.le, sqrt_eq_rpow]; norm_num
      simp only [M]
      rw [div_rpow hC.le (by positivity), this, sqrt_div hT'.le]; ring
    have h1 : ∑ N ∈ Finset.range (Q+1), ∫ X, V N X ∂iidLaw (densLaw f) n ≤
        A₁*C₁*√(T/w) + 507*A₁*√(T/w) := by
      calc _ ≤ ∑ N ∈ Finset.range (Q+1),
            (A₁*√T*√((2:ℝ)^p)*(√((2:ℝ)^N)*(min 1 (M/32^N))^(1/8:ℝ)) + A₁*(1+log n)) := by
            refine Finset.sum_le_sum fun N hN => (hVm N (hr N hN)).trans_eq ?_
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
          have h2 := (log_sq_small (by linarith) hn).trans
            (mul_le_mul_of_nonneg_left hTw (by norm_num))
          gcongr
        _ = _ := by simp only [C₁]; ring
    linarith
  · have hVall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ N, N ≤ Q → ∀ v : ℝ → ℝ,
        HasEnergyOn v 0 1 (2*(D X/lam)) → ∀ P : Finset ℝ, Knots f X v P →
        ((P.image (cellOf (N+p)) ∩ S N).card:ℝ) ≤ V N X := by
      refine ae_all_iff.mpr fun N => ?_
      by_cases hN : N ≤ Q
      · filter_upwards [hVa N hN] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hN h).elim
    filter_upwards [hVall, hf.reg n] with X hX hR allowed B hB hL P hsub hgap
    obtain ⟨v, hv, hk⟩ := pos_knots hf hR.mem hT' hn hB (hD0 X) hL
    have hP (x) (hx : x ∈ P) := posKnots_mem hB (hsub hx)
    have key (x) (hx : x ∈ P) (y) (hy : y ∈ P) (he : cellOf Q x = cellOf Q y) (hlt : x < y) :
        False := by
      have h1 := cellOf_mem (N := Q) (hP x hx).1
      have h2 := cellOf_mem (N := Q) (hP y hy).1
      rw [he] at h1
      have h3 : y-x ≤ width Q := by linarith [h1.1,h2.2,right_sub_left Q (cellOf Q y)]
      exact hQ.not_ge ((hgap x hx y hy hlt).trans (mul_le_mul_of_nonneg_left h3 hn0.le))
    have hsep := fun x hx y hy he => le_antisymm (le_of_not_gt (key y hy x hx (Eq.symm he)))
      (le_of_not_gt (key x hx y hy he))
    have h1 := stop_count (g := g) (w := w) hP hsep
    have h2 : ∑ N ∈ Finset.range (Q+1),
        ((P.image (cellOf N) ∩ coarseCells g w N).card:ℝ) ≤
        ∑ N ∈ Finset.range (Q+1), 2*V N X := by
      refine Finset.sum_le_sum fun N hN => ?_
      have h3 := visited_time (N := N) (p := p) hf hP hp.le (coarseCells g w N)
      have h4 := hX N (hr N hN) v hv (P.image (prim f)) (fun y hy => hk y (Finset.image_mono _ hsub hy))
      refine (Nat.cast_le.mpr h3).trans ?_
      push_cast
      linarith
    rw [← Finset.mul_sum] at h2
    refine (Nat.cast_le.mpr h1).trans ?_
    push_cast
    linarith

/-- **Visited cells of variable size.** One variable V for all partitions on the grid whose scaled
loss is at most D, where D has mean at most A₀ n^(1/3). -/
theorem stopped_mean (hf : PosDens f g lam) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∃ A n₀ : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 → ∀ G : ℕ, 0 < G →
    n₀*(G:ℝ) ≤ n → ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw (densLaw f) n) → ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∀ w : ℝ, 1/G ≤ w → w ≤ 1 →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*√(T/w) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, PartitionOn (OnGrid G) B → (n:ℝ)*lossOf f X B ≤ D X →
        (((posKnots B).image (stopCell g w)).card:ℝ) ≤ V X := by
  obtain ⟨A,N,hA,hN,h⟩ := separated_mean hf hA₀
  refine ⟨A,N,hA,fun n T hT hn G hg hnG D hm h0 hi he w hw hw1 => ?_⟩
  have hg' : (1:ℝ) ≤ G := by exact_mod_cast hg
  have hn' := (le_mul_of_one_le_right (by linarith : 0 ≤ N) hg').trans hnG
  obtain ⟨V,hv,hv0,hve,hx⟩ := h n T hT hn hn' D hm h0 hi he w
    (lt_of_lt_of_le (by positivity) hw) hw1
  refine ⟨V,hv,hv0,hve,?_⟩
  filter_upwards [hx] with X hX B hB hl
  refine hX _ B hB hl _ (Finset.Subset.refl _) ?_
  intro x hx y hy hxy
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i,_,hi⟩ := (hB.knots e (Finset.mem_filter.mp he).1).1
  obtain ⟨j,_,hj⟩ := (hB.knots u (Finset.mem_filter.mp hu).1).1
  have hg0 : (0:ℝ) < G := by linarith
  rw [hi,hj,div_lt_div_iff_of_pos_right hg0] at hxy
  have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast (Nat.cast_lt.mp hxy : i < j)
  rw [hi,hj,← sub_div,← mul_div_assoc,le_div_iff₀ hg0]
  exact hnG.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))

/-- **`VisitBound` for every density with f ≥ lam > 0 and f' in L².** -/
theorem visitBound (hf : PosDens f g lam) : VisitBound f g := by
  have := hf.prob
  have hlam := hf.pos
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨A, n₀, hA, h⟩ := stopped_mean hf (show 0 ≤ 4*Γ+4 by positivity)
  refine ⟨A + (1+76*(Γ+1)^(1/10:ℝ)), by positivity, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, n₀ ≤ (n:ℝ)^(1/4:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlarge, eventually_ge_atTop 8] with n hn4 hn8 G hG hGn w hwG hw1
  obtain ⟨hT0, hn, _⟩ := cube_scale n
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn8
  have hT2 : 2 ≤ (n:ℝ)^(1/3:ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hT0 ?_
    rw [← hn]; linarith
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hw : 0 < w := lt_of_lt_of_le (by positivity) hwG
  have hR := sqrt_nonneg (T/w)
  have hΓ1 : 0 ≤ (Γ+1)^(1/10:ℝ) := by positivity
  rcases le_or_gt (2*T) G with hTG | hTG
  · obtain ⟨D, hD, hD0, hDi, hDm, hDa⟩ := grid_cheap hf.toDens (by linarith) hn hTG
    have hnG : n₀*(G:ℝ) ≤ n := by
      calc n₀*(G:ℝ) ≤ (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) := by gcongr
        _ = n := by rw [← rpow_add (by linarith)]; norm_num
    obtain ⟨V, h1, h2, h3, h4⟩ := h n T hT2 hn G hG0 hnG D hD hD0 hDi hDm w hwG hw1
    refine ⟨V, h1, h2, h3.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) hR
    · filter_upwards [h4] with X hX B hB
      obtain ⟨E, hE, hEL⟩ := hDa X
      exact hX B hB.1 ((mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hB hE)
        (Nat.cast_nonneg n)).trans hEL)
  · refine ⟨fun _ => (1+76*(Γ+1)^(1/10:ℝ))*√(T/w), integrable_const _,
      fun _ => by positivity, ?_, ae_of_all _ fun X B hB => ?_⟩
    · rw [integral_const, probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_right (by linarith) hR
    · refine (stopped_all hf.sq hw hG0 fun x hx => ⟨posKnots_mem hB.1 hx, ?_⟩).trans ?_
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i, -, hi⟩ := (hB.1.knots e (Finset.mem_filter.mp he).1).1
        exact ⟨i, hi⟩
      · have h1 : √(2*G/w) ≤ 2*√(T/w) := by
          rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity), mul_div_assoc',
            div_le_div_iff_of_pos_right hw]
          linarith
        have h2 : 1 ≤ √(T/w) := one_le_sqrt.mpr (by rw [le_div_iff₀ hw]; linarith)
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 38*(Γ+1)^(1/10:ℝ) by positivity)
        change 1 + 38*(Γ+1)^(1/10:ℝ)*√(2*G/w) ≤ _
        linarith

end OracleCount.GridH1

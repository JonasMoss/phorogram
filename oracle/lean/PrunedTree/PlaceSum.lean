import PrunedTree.PlaceTree

/-! # The cost of the tree of a tame density

The bounds of `PrunedTree.PlaceTree` are integrated. -/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace OracleCount.PrunedTree.Good
open TameRisk (L2Dens)
open TameRate (Scaled Places)
open SquareRisk.Lower (SDens)

variable {f : ℝ → ℝ} {E : Finset ℝ} {n m j k : ℕ} {r K t x p Y : ℝ}

theorem bump_cont (hY : 0 < Y) : Continuous (bump t Y p) := by
  unfold bump
  exact continuous_const.div (((continuous_id.sub continuous_const).abs.max continuous_const).pow 2) fun x =>
    (pow_pos (lt_max_of_lt_right hY) 2).ne'

theorem bump_int (hY : 0 < Y) : ∫ x in (0:ℝ)..1, bump t Y p x ≤ 8*(t^2/Y) := by
  have h1 (x : ℝ) : bump t Y p x ≤ 2*(t^2/Y^2)*(1+((x-p)/Y)^2)⁻¹ := by
    have e : 2*(t^2/Y^2)*(1+((x-p)/Y)^2)⁻¹ = t^2*(2/(Y^2+|x-p|^2)) := by rw [sq_abs]; field_simp
    have h2 : 0 < max |x-p| Y := lt_max_of_lt_right hY
    rw [e, bump, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : |x-p|^2 ≤ (max |x-p| Y)^2 := by gcongr; exact le_max_left _ _
    have a2 : Y^2 ≤ (max |x-p| Y)^2 := by gcongr; exact le_max_right _ _
    linarith
  have hc0 : Continuous fun x : ℝ => 1+((x-p)/Y)^2 := by fun_prop
  have hc : Continuous fun x : ℝ => 2*(t^2/Y^2)*(1+((x-p)/Y)^2)⁻¹ :=
    continuous_const.mul (hc0.inv₀ fun x => by positivity)
  calc _ ≤ ∫ x in (0:ℝ)..1, 2*(t^2/Y^2)*(1+((x-p)/Y)^2)⁻¹ :=
        intervalIntegral.integral_mono_on zero_le_one ((bump_cont hY).intervalIntegrable _ _)
          (hc.intervalIntegrable _ _) fun x _ => h1 x
    _ = 2*(t^2/Y)*(Real.arctan ((1-p)/Y) - Real.arctan ((0-p)/Y)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x => (1+(x/Y)^2)⁻¹) p,
          intervalIntegral.integral_comp_div (fun x => (1+x^2)⁻¹) hY.ne', integral_inv_one_add_sq, smul_eq_mul]
        field_simp
    _ ≤ 2*(t^2/Y)*4 := by
        gcongr
        linarith [Real.arctan_lt_pi_div_two ((1-p)/Y), Real.neg_pi_div_two_lt_arctan ((0-p)/Y), Real.pi_lt_four]
    _ = _ := by ring

theorem thin_cont (p a b : ℝ) : IntervalIntegrable (thin t p) volume a b :=
  (abs_shift (by norm_num) p a b).const_mul _

theorem thin_int (ht : 0 ≤ t) (hp : p ∈ Set.Icc (0:ℝ) 1) : ∫ x in (0:ℝ)..1, thin t p x ≤ 30*t^(2/3:ℝ) := by
  have h1 : ∫ x in (0:ℝ)..1, |x-p|^(-(14/15):ℝ) ≤ 30 := by
    calc _ ≤ ∫ x in (p-1)..(p+1), |x-p|^(-(14/15):ℝ) :=
          intervalIntegral.integral_mono_interval (by linarith [hp.2]) zero_le_one (by linarith [hp.1])
            (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) (abs_shift (by norm_num) p _ _)
      _ = ∫ x in -1..(1:ℝ), |x|^(-(14/15):ℝ) := by
          rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => |x|^(-(14/15):ℝ)) p]; simp
      _ = 30 := by rw [abs_integral (by norm_num) zero_le_one]; norm_num
  have h2 : ∫ x in (0:ℝ)..1, thin t p x = t^(2/3:ℝ)*∫ x in (0:ℝ)..1, |x-p|^(-(14/15):ℝ) :=
    intervalIntegral.integral_const_mul _ _
  rw [h2, mul_comm]; gcongr

set_option maxHeartbeats 1000000 in
/-- **The tree of a density with special places.** -/
theorem place_tree (h : L2Dens f) (hS : SDens f) (hP : Places f E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ n m : ℕ, 3 ≤ n → 0 < m → Real.log n / n ≤ t → t ≤ 1/(m:ℝ) →
      ∃ T, IsTree n T ∧ cost f n T ≤ C*(t^(2/3:ℝ) + TameRate.M f m) := by
  obtain ⟨r, K, hE⟩ := hP.scale
  have hr := hE.pos
  have hr1 := hE.le_one
  have hK := hE.one_le
  set F2 := ∫ x in (0:ℝ)..1, f x ^ 2 with hF2
  have hF0 : 0 ≤ F2 := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set H := 2*K*F2 + 1/r with hH
  have hH0 : 0 ≤ H := by positivity
  set G := H^2 + K^2 with hG
  have hG0 : 0 ≤ G := by positivity
  set A := 1000*K^2/r^2 with hA
  have hKr : 1 ≤ K^2/r^2 := by rw [one_le_div (by positivity)]; nlinarith
  have hA' : A = 1000*(K^2/r^2) := by rw [hA, mul_div_assoc]
  have hA1 : 1 ≤ A := by linarith
  set c : ℝ := (#E : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(16+20*G)*(1 + A*(2 + c*(8/r+16*K+30)+1) + K), by positivity, ?_⟩
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ E, _ := (Finset.eventually_all E).mpr fun p hp => hE.near hS hp
  filter_upwards [near, hE.zone_close, Ioo_mem_nhdsGT zero_lt_one] with t near close ht01 n m hn hm hst htm
  have ht := ht01.1
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0:ℝ) < n := by positivity
  choose! Y hY Y1 Y2 Y3 using near
  have tp : 0 < t^(2/3:ℝ) := by positivity
  have t1 : t ≤ t^(2/3:ℝ) := by
    calc t = t^(1:ℝ) := (Real.rpow_one t).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht01.2.le (by norm_num)
  have t2 : t^2 ≤ t^(2/3:ℝ) := by nlinarith [ht01.2]
  have nt : 1/t ≤ n := by
    have h1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le hn0]
      have : (3:ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    rw [div_le_iff₀ ht]
    rw [div_le_iff₀ hn0] at hst; linarith
  have lowi := TameRate.low_int hS m
  have hl (x) : 0 ≤ TameRate.low f m x := TameRate.low_nonneg h.nonneg m x
  set M := TameRate.M f m with hM
  have hM0 : 0 ≤ M := TameRate.low_int_nonneg hS m zero_le_one
  have hMF : M ≤ F2 := intervalIntegral.integral_mono_on zero_le_one (lowi _ _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h.int_two) fun x _ => min_le_left _ _
  have YM (p) (hp : p ∈ E) : t^2/Y p ≤ 2*K*M + t^2/r := Y1 p hp m hm htm
  have hpart : Part f (kept f E r K t) := kept_part h
  -- the bound at each point
  set S : ℝ → ℝ := fun x => ∑ p ∈ E, (bump t (Y p) p x + thin t p x) with hSd
  have hS1 (x) {p} (hp : p ∈ E) : bump t (Y p) p x + thin t p x ≤ S x :=
    single_le_sum (f := fun p => bump t (Y p) p x + thin t p x)
      (fun p _ => add_nonneg bump_nonneg (thin_nonneg ht.le)) hp
  have hS0 (x) : 0 ≤ S x := sum_nonneg fun p _ => add_nonneg bump_nonneg (thin_nonneg ht.le)
  set u : ℝ → ℝ := fun x => A*(t^(2/3:ℝ) + t*f x + TameRate.low f m x + S x) with hu
  have hu0 (x) : 0 ≤ u x := by
    have := mul_nonneg ht.le (h.nonneg x); have := hl x; have := hS0 x; positivity
  have fi : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h.int_one
  have bi (p) (hp : p ∈ E) : IntervalIntegrable (bump t (Y p) p) volume 0 1 :=
    (bump_cont (hY p hp)).intervalIntegrable _ _
  have Si : IntervalIntegrable S volume 0 1 := by
    have : S = ∑ p ∈ E, fun x => bump t (Y p) p x + thin t p x := by ext x; simp [hSd]
    rw [this]
    exact IntervalIntegrable.sum _ fun p hp => (bi p hp).add (thin_cont p 0 1)
  have i12 : IntervalIntegrable (fun x => t^(2/3:ℝ) + t*f x) volume 0 1 := intervalIntegrable_const.add (fi.const_mul t)
  have i123 := i12.add (lowi 0 1)
  have ui : IntervalIntegrable u volume 0 1 := (i123.add Si).const_mul A
  have uint : ∫ x in (0:ℝ)..1, u x ≤ A*(2 + c*(8/r+16*K+30)+1)*(t^(2/3:ℝ) + M) := by
    have e1 : ∫ x in (0:ℝ)..1, u x = A*(t^(2/3:ℝ) + t + M + ∑ p ∈ E, ((∫ x in (0:ℝ)..1, bump t (Y p) p x) +
        ∫ x in (0:ℝ)..1, thin t p x)) := by
      have a1 : ∫ x in (0:ℝ)..1, S x = ∑ p ∈ E, ((∫ x in (0:ℝ)..1, bump t (Y p) p x) + ∫ x in (0:ℝ)..1, thin t p x) := by
        rw [hSd, intervalIntegral.integral_finsetSum fun p hp => (bi p hp).add (thin_cont p 0 1)]
        exact sum_congr rfl fun p hp => intervalIntegral.integral_add (bi p hp) (thin_cont p 0 1)
      calc _ = A*∫ x in (0:ℝ)..1, (t^(2/3:ℝ) + t*f x + TameRate.low f m x + S x) :=
            intervalIntegral.integral_const_mul _ _
        _ = A*((∫ x in (0:ℝ)..1, (t^(2/3:ℝ) + t*f x + TameRate.low f m x)) + ∫ x in (0:ℝ)..1, S x) := by
            rw [intervalIntegral.integral_add i123 Si]
        _ = A*((∫ x in (0:ℝ)..1, (t^(2/3:ℝ) + t*f x)) + M + ∫ x in (0:ℝ)..1, S x) := by
            rw [intervalIntegral.integral_add i12 (lowi 0 1)]; rfl
        _ = _ := by
            rw [intervalIntegral.integral_add intervalIntegrable_const (fi.const_mul t),
              intervalIntegral.integral_const_mul, h.mass, a1]; simp
    have e2 : ∑ p ∈ E, ((∫ x in (0:ℝ)..1, bump t (Y p) p x) + ∫ x in (0:ℝ)..1, thin t p x) ≤
        c*((8/r+16*K+30)*(t^(2/3:ℝ) + M)) := by
      rw [hc, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      have b1 := bump_int (t := t) (p := p) (hY p hp)
      have b2 := thin_int ht.le (hE.unit p hp)
      have b3 := YM p hp
      have b4 : t^2/r ≤ 1/r*t^(2/3:ℝ) := by rw [div_eq_inv_mul, one_div]; gcongr
      have b5 : 0 ≤ 1/r*M := by positivity
      have b6 : 0 ≤ K*t^(2/3:ℝ) := by positivity
      have e : 8/r = 8*(1/r) := by ring
      rw [e]; nlinarith
    rw [e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith
  -- a cut
  have hcut : ∀ j k, k < 2^j → price (kept f E r K t) n (j,k) < rest (kept f E r K t) (j,k) →
      ∀ x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), x ∉ E →
        Real.log n / n * kept f E r K t x * 2^j + (Real.log n / n * 2^j)^2 ≤ u x := by
    intro j k hk hc x hx hxE
    have f0 := mul_nonneg ht.le (h.nonneg x)
    have l0 := hl x
    have s0 := hS0 x
    have hs : 0 ≤ Real.log n / n := div_nonneg (Real.log_natCast_nonneg n) hn0.le
    rcases le_or_gt (8/r) (2^j) with hq | hq
    · by_cases hx2 : ∃ p ∈ E, |x-p| < r/2
      · obtain ⟨p, hp, hxr⟩ := hx2
        refine (place_cut h hE hp hn2 hst hm htm (hY p hp) (Y2 p hp) (Y3 p hp) hk hq hc hx hxE hxr).trans ?_
        have a1 : 512*K^2 ≤ A := by
          rw [hA, le_div_iff₀ (by positivity)]
          have : r^2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg K]
        have b1 : 0 ≤ bump t (Y p) p x := bump_nonneg
        have b2 : 0 ≤ thin t p x := thin_nonneg ht.le
        have := hS1 x hp
        exact mul_le_mul a1 (by linarith) (by positivity) (by linarith)
      · push Not at hx2
        refine (mid_cut h hE hn2 hst close hk hq hc hx hx2).trans ?_
        have a1 : 32*K^2/r ≤ A := by
          rw [hA, div_le_div_iff₀ hr (by positivity)]
          have : 0 ≤ K^2*r := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hr1 this]
        exact mul_le_mul a1 (by linarith) tp.le (by linarith)
    · have g1 := hpart.le x (in_unit hk hx)
      have g2 := hpart.nonneg x (in_unit hk hx)
      have a1 : Real.log n / n * kept f E r K t x * 2^j ≤ t*f x*(8/r) := by gcongr
      have a2 : (Real.log n / n * 2^j)^2 ≤ (t*(8/r))^2 := by gcongr
      have a3 : 8/r ≤ A := by
        rw [hA, div_le_div_iff₀ hr (by positivity)]
        have b1 : 1*r ≤ K^2*r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
        nlinarith [mul_le_mul_of_nonneg_left hr1 hr.le]
      have a4 : (8/r)^2 ≤ A := by
        rw [hA, div_pow]; gcongr; nlinarith
      have a5 : (t*(8/r))^2 ≤ A*t^(2/3:ℝ) := by
        rw [mul_pow, mul_comm]; exact mul_le_mul a4 t2 (sq_nonneg t) (by linarith)
      have a6 : t*f x*(8/r) ≤ A*(t*f x) := by rw [mul_comm]; gcongr
      have a7 : 0 ≤ A*(TameRate.low f m x + S x) := by positivity
      calc _ ≤ A*(t*f x) + A*t^(2/3:ℝ) := by linarith
        _ ≤ u x := by rw [hu]; simp only; linarith
  -- the size of g
  have hsize : ∀ x ∈ Set.Ioo (0:ℝ) 1, x ∉ E → kept f E r K t x ^ 2 ≤ G*(n^2 + u x) := by
    intro x hx hxE
    have hnu : 0 ≤ (n:ℝ)^2 + u x := add_nonneg (sq_nonneg _) (hu0 x)
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    by_cases hxz : x ∈ TameRate.zone f E r K t
    · rw [kept_zero (Or.inl hxz), zero_pow two_ne_zero]; positivity
    · rw [kept_eq hxz hxE]
      by_cases hx2 : ∃ p ∈ E, |x-p| < r
      · obtain ⟨p, hp, hxr⟩ := hx2
        have hy : 0 < |x-p| := abs_pos.mpr (sub_ne_zero.mpr fun e => hxE (e ▸ hp))
        have b1 := Y2 p hp x hx hy hxr hxz
        have n2 : 1/t^2 ≤ (n:ℝ)^2 := by
          have : (1/t)^2 ≤ (n:ℝ)^2 := by gcongr
          rwa [div_pow, one_pow] at this
        have b2 : t^2/(Y p)^2 ≤ H^2*n^2 := by
          have c1 : t^2/Y p ≤ H := by
            have : t^2/r ≤ 1/r := by gcongr; nlinarith [ht01.2]
            have : 2*K*M ≤ 2*K*F2 := by gcongr
            linarith [YM p hp]
          have c2 : 0 ≤ t^2/Y p := div_nonneg (sq_nonneg t) (hY p hp).le
          have hYp := hY p hp
          calc t^2/(Y p)^2 = (t^2/Y p)^2*(1/t^2) := by field_simp
            _ ≤ H^2*n^2 := by gcongr
        have b3 : |x-p|^(-(2/5):ℝ) ≤ n^2 + u x := by
          rcases le_total (t^(5/4:ℝ)) |x-p| with h1 | h1
          · have : |x-p|^(-(2/5):ℝ) ≤ n^2 := by
              calc _ ≤ (t^(5/4:ℝ))^(-(2/5):ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
                _ = t^(-(1/2):ℝ) := by rw [← Real.rpow_mul ht.le]; norm_num
                _ ≤ t^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_ge ht ht01.2.le (by norm_num)
                _ = 1/t^2 := by rw [Real.rpow_neg ht.le, one_div]; norm_num
                _ ≤ _ := n2
            linarith [hu0 x]
          · have c1 : |x-p|^(-(2/5):ℝ) ≤ thin t p x := by
              have e : |x-p|^(-(2/5):ℝ) = |x-p|^(8/15:ℝ)*|x-p|^(-(14/15):ℝ) := by rw [← Real.rpow_add hy]; norm_num
              rw [e, thin]
              gcongr
              calc _ ≤ (t^(5/4:ℝ))^(8/15:ℝ) := Real.rpow_le_rpow hy.le h1 (by norm_num)
                _ = _ := by rw [← Real.rpow_mul ht.le]; norm_num
            have c2 := hS1 x hp
            have c3 : 0 ≤ bump t (Y p) p x := bump_nonneg
            have c4 : S x ≤ u x := by
              have := mul_nonneg ht.le (h.nonneg x); have := hl x; have s0 := hS0 x
              calc S x ≤ A*S x := le_mul_of_one_le_left s0 hA1
                _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            linarith [sq_nonneg (n:ℝ)]
        have b4 := mul_le_mul_of_nonneg_left b3 (sq_nonneg K)
        have b5 : 0 ≤ H^2*u x := mul_nonneg (sq_nonneg _) (hu0 x)
        rw [hG]; linarith
      · push Not at hx2
        have b1 := (hE.mid x hx fun p hp => by linarith [hx2 p hp]).2.2
        have b2 : f x ^ 2 ≤ K^2 := by have := h.nonneg x; gcongr
        have b3 : K^2*1 ≤ K^2*(n^2+u x) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
          nlinarith [hu0 x]
        have b5 : 0 ≤ H^2*(n^2+u x) := by positivity
        rw [hG]; linarith
  obtain ⟨T, hT, hcost⟩ := point_tree h hpart hn2 E hG0 hsize
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ui) hcut
  refine ⟨T, hT, hcost.trans ?_⟩
  have hmax : ∫ x in (0:ℝ)..1, max 0 (u x) = ∫ x in (0:ℝ)..1, u x := by
    congr 1; ext x; exact max_eq_right (hu0 x)
  have hrest : ∫ x in (0:ℝ)..1, (f x - kept f E r K t x)^2 ≤ K*M := by
    rw [hM, TameRate.M, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae zero_le_one
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hpart.int_diff h)) ((lowi _ _).const_mul K) ?_
    have h1 : ∀ᵐ x : ℝ, x ∉ E := measure_eq_zero_iff_ae_notMem.mp (E.finite_toSet.measure_zero _)
    filter_upwards [h1] with x hx
    by_cases hxz : x ∈ TameRate.zone f E r K t
    · simp only [kept_zero (Or.inl hxz), sub_zero]; exact hE.zone_low ht.le hm htm hxz
    · simp only [kept_eq hxz hx, sub_self, zero_pow two_ne_zero]; exact mul_nonneg (by linarith) (hl x)
  rw [hmax, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ K*t^(2/3:ℝ) := by positivity
  linarith

end OracleCount.PrunedTree.Good

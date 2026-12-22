module

public import LineUpper.Interval
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Order n^{2/3} from above on the whole line, under a moment condition and a bound for f'/f in
the tails. Let |f'(x)| ≤ L |x|^{a-1} f(x) for large |x| and let E|X|^δ be finite with a < 2δ. The
shell |x| ∈ [y,2y) is cut into about y^a intervals of equal length. On each of them f varies by a
bounded factor. No monotonicity is assumed. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ} {n : ℕ}

theorem CountBound.cells (hf : SquareDensity f) (u w : ℝ) (hw : 0 ≤ w) (M : ℕ) {b : ℕ → ℝ}
    (h : ∀ i < M, CountBound f n (Ico (u+i*w) (u+(i+1:ℕ)*w)) (b i)) :
    CountBound f n (Ico u (u+M*w)) (∑ i ∈ Finset.range M, b i) := by
  induction M with
  | zero =>
    simpa using CountBound.tally hf n MeasurableSet.empty
  | succ M ih =>
    rw [Finset.sum_range_succ]
    refine ((ih fun i hi => h i (by omega)).union (h M (by omega))).mono ?_ le_rfl
    rw [Ico_union_Ico_eq_Ico]
    · exact le_add_of_nonneg_right (by positivity)
    · push_cast; nlinarith

/-- An interval of length W cut into M equal parts, each of them short enough for the bound on f'. -/
theorem split_upper {L : ℝ} (hL : 0 ≤ L) : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (u W : ℝ) (M : ℕ),
    SquareDensity f → 0 < W → 0 < M → (∀ x ∈ Icc u (u+W), 0 < f x) →
    (∀ x ∈ Icc u (u+W), DifferentiableAt ℝ f x) →
    (∀ x ∈ Icc u (u+W), |deriv f x| ≤ L*(M/W)*f x) → ∀ n : ℕ,
    CountBound f n (Ico u (u+W))
      (C*(M + (M:ℝ)^(1/3:ℝ)*(n*∫ x in u..u+W, f x)^(2/3:ℝ))) := by
  obtain ⟨C, hC, hint⟩ := interval_upper
  refine ⟨C*(1+L^2*Real.exp L^2), by positivity, fun f u W M hf hW hM hpos hd hb n => ?_⟩
  set K := C*(1+L^2*Real.exp L^2)
  have hK : 0 < K := by positivity
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  let w := W/M
  have hw : 0 < w := by positivity
  have hMw : M*w = W := by unfold w; field_simp
  let q (i : ℕ) := ∫ x in u+i*w..u+(i+1:ℕ)*w, f x
  have hq (i) : 0 ≤ q i := intervalIntegral.integral_nonneg_of_forall (by push_cast; nlinarith) hf.nonneg
  have h1 : ∀ i < M, CountBound f n (Ico (u+i*w) (u+(i+1:ℕ)*w)) (K*(1+(n*q i)^(2/3:ℝ))) := by
    intro i hi
    have hi' : ((i+1:ℕ):ℝ) ≤ M := by exact_mod_cast hi
    have e1 : u+(i+1:ℕ)*w = u+i*w+w := by push_cast; ring
    have hsub : ∀ x ∈ Icc (u+i*w) (u+i*w+w), x ∈ Icc u (u+W) := by
      intro x hx
      have h2 : 0 ≤ i*w := by positivity
      have h3 := mul_le_mul_of_nonneg_right hi' hw.le
      rw [hMw] at h3; push_cast at h3
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have := hint f (u+i*w) w L hf hw hL (fun x hx => hpos x (hsub x hx)) (fun x hx => hd x (hsub x hx))
      (fun x hx => (hb x (hsub x hx)).trans_eq (by unfold w; field_simp)) n
    simp only [q]; rw [e1]; exact this
  have h2 := CountBound.cells hf u w hw.le M h1
  rw [hMw] at h2
  refine h2.mono subset_rfl ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  refine add_le_add le_rfl ?_
  have hs : ∑ i ∈ Finset.range M, n*q i = n*∫ x in u..u+W, f x := by
    rw [← Finset.mul_sum]
    have := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
      (a := fun i : ℕ => u+i*w) (n := M) fun i _ => hf.integrable.intervalIntegrable
    simp only [Nat.cast_zero, zero_mul, add_zero, hMw] at this
    rw [← this]
  have h3 := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range M)
    (f := fun _ => (1:ℝ)) (g := fun i => (n*q i)^(2/3:ℝ)) (p := 3) (q := 3/2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) (fun _ _ => zero_le_one)
    (fun i _ => Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg n) (hq i)) _)
  have h4 (i : ℕ) : ((n*q i)^(2/3:ℝ))^(3/2:ℝ) = n*q i := by
    rw [← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg n) (hq i))]; norm_num
  simp only [one_mul, Real.one_rpow, h4, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at h3
  refine h3.trans_eq ?_
  norm_num

theorem geom_sum_le' {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, r^j ≤ 1/(1-r) := by
  rw [one_div, ← tsum_geometric_of_lt_one hr hr1]
  exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum _ fun _ _ => by positivity

theorem geom_sum_lt {r : ℝ} (hr : 1 < r) (J : ℕ) :
    ∑ j ∈ Finset.range J, r^j ≤ r^J/(r-1) := by
  rw [geom_sum_eq hr.ne', ]
  have : 0 < r-1 := by linarith
  gcongr
  linarith

/-- Tails for the upper bound: E|X|^δ is finite, and beyond R the density is positive and
differentiable with |f'(x)| ≤ L |x|^{a-1} f(x), where 0 ≤ a < 2δ. -/
structure MomentTail (f : ℝ → ℝ) (a δ L R : ℝ) : Prop where
  ha : 0 ≤ a
  hδ : a < 2*δ
  hL : 0 ≤ L
  moment : Integrable fun x => |x|^δ*f x
  pos : ∀ x, R ≤ |x| → 0 < f x
  diff : ∀ x, R ≤ |x| → DifferentiableAt ℝ f x
  slope : ∀ x, R ≤ |x| → |deriv f x| ≤ L*|x|^(a-1)*f x

variable {a δ L R : ℝ}

/-- **Upper bound of order n^{2/3} on the line** for unrestricted partitions. In the center only
absolute continuity and a square integrable derivative are needed. -/
theorem MomentTail.upper (h : MomentTail f a δ L R) (hf : SquareDensity f)
    (hac : ∀ u v, AbsolutelyContinuousOnInterval f u v)
    (hsq : ∀ u v, IntervalIntegrable (fun x => deriv f x ^ 2) volume u v) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, CountBound f n univ (C*(n:ℝ)^(2/3:ℝ)) := by
  have hδ0 : 0 < δ := by linarith [h.ha, h.hδ]
  let A := max R 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hAR : R ≤ A := le_max_left _ _
  have hA : 0 < A := by linarith
  obtain ⟨C₁, hC₁, hloc⟩ := local_upper hf (show -A < A by linarith) (hac _ _) (hsq _ _)
  have hLa : 0 ≤ L*2^a := mul_nonneg h.hL (by positivity)
  obtain ⟨C₂, hC₂, hsplit⟩ := split_upper hLa
  let μ := ∫ x, |x|^δ*f x
  have hμ : 0 ≤ μ := integral_nonneg fun x => mul_nonneg (by positivity) (hf.nonneg x)
  -- mass where |x| ≥ y
  have mass {S : Set ℝ} (hS : MeasurableSet S) {y : ℝ} (hy : 0 < y) (h1 : ∀ x ∈ S, y ≤ |x|) :
      (∫ x in S, f x) ≤ μ*y^(-δ) := by
    have h2 : y^δ*(∫ x in S, f x) ≤ μ := by
      rw [← integral_const_mul]
      refine (setIntegral_mono_on (hf.integrable.integrableOn.const_mul _) h.moment.integrableOn hS
        fun x hx => ?_).trans (setIntegral_le_integral h.moment (ae_of_all _ fun x =>
          mul_nonneg (by positivity) (hf.nonneg x)))
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy.le (h1 x hx) hδ0.le) (hf.nonneg x)
    rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  let K := C₂*(2+2*μ^(2/3:ℝ))
  have hK : 0 < K := by positivity
  -- one side of a shell
  have shell (n : ℕ) {u y : ℝ} (hy : A ≤ y) (hu : ∀ x ∈ Icc u (u+y), y ≤ |x|)
      (hu2 : ∀ x ∈ Icc u (u+y), |x| ≤ 2*y) : CountBound f n (Ico u (u+y))
        (K*(y^(2*δ) + (n:ℝ)^(2/3:ℝ)*y^((a-2*δ)/3))) := by
    have hy1 : 1 ≤ y := hA1.trans hy
    have hy0 : 0 < y := by linarith
    have hya : 1 ≤ y^a := Real.one_le_rpow hy1 h.ha
    let M := ⌈y^a⌉₊
    have hM1 : y^a ≤ M := Nat.le_ceil _
    have hM2 : (M:ℝ) ≤ 2*y^a := by linarith [Nat.ceil_lt_add_one (show 0 ≤ y^a by positivity)]
    have hM : 0 < M := Nat.ceil_pos.mpr (by positivity)
    refine (hsplit f u y M hf hy0 hM (fun x hx => h.pos x (hAR.trans (hy.trans (hu x hx))))
      (fun x hx => h.diff x (hAR.trans (hy.trans (hu x hx)))) (fun x hx => ?_) n).mono subset_rfl ?_
    · refine (h.slope x (hAR.trans (hy.trans (hu x hx)))).trans
        (mul_le_mul_of_nonneg_right ?_ (hf.nonneg x))
      have h1 := hu x hx
      have hx0 : 0 < |x| := hy0.trans_le h1
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h.hL
      rw [Real.rpow_sub_one hx0.ne', ← mul_div_assoc]
      have h2 : |x|^a ≤ 2^a*M := by
        calc |x|^a ≤ (2*y)^a := Real.rpow_le_rpow hx0.le (hu2 x hx) h.ha
          _ = 2^a*y^a := Real.mul_rpow (by norm_num) hy0.le
          _ ≤ _ := by gcongr
      gcongr
    · unfold K
      rw [mul_assoc C₂]
      refine mul_le_mul_of_nonneg_left ?_ hC₂.le
      have hq : (∫ x in u..u+y, f x) ≤ μ*y^(-δ) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact mass measurableSet_Ioc hy0 fun x hx => hu x ⟨hx.1.le, hx.2⟩
      have hq0 : 0 ≤ ∫ x in u..u+y, f x :=
        intervalIntegral.integral_nonneg_of_forall (by linarith) hf.nonneg
      have h1 : (M:ℝ) ≤ 2*y^(2*δ) := by
        have := Real.rpow_le_rpow_of_exponent_le hy1 h.hδ.le
        linarith
      have h2 : (M:ℝ)^(1/3:ℝ) ≤ 2*y^(a/3) := by
        calc _ ≤ (2*y^a)^(1/3:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg M) hM2 (by norm_num)
          _ = 2^(1/3:ℝ)*y^(a/3) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hy0.le]
            congr 2; ring
          _ ≤ _ := by
            gcongr
            calc (2:ℝ)^(1/3:ℝ) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
      have h3 : (n*∫ x in u..u+y, f x)^(2/3:ℝ) ≤ (n:ℝ)^(2/3:ℝ)*(μ^(2/3:ℝ)*y^(-(2*δ/3))) := by
        rw [Real.mul_rpow (Nat.cast_nonneg n) hq0]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ (μ*y^(-δ))^(2/3:ℝ) := Real.rpow_le_rpow hq0 hq (by norm_num)
          _ = _ := by
            rw [Real.mul_rpow hμ (by positivity), ← Real.rpow_mul hy0.le]
            congr 2; ring
      have h4 : y^(a/3)*y^(-(2*δ/3)) = y^((a-2*δ)/3) := by
        rw [← Real.rpow_add hy0]; congr 1; ring
      have h5 : (M:ℝ)^(1/3:ℝ)*(n*∫ x in u..u+y, f x)^(2/3:ℝ) ≤
          2*μ^(2/3:ℝ)*((n:ℝ)^(2/3:ℝ)*y^((a-2*δ)/3)) := by
        rw [← h4]
        calc _ ≤ (2*y^(a/3))*((n:ℝ)^(2/3:ℝ)*(μ^(2/3:ℝ)*y^(-(2*δ/3)))) := by gcongr
          _ = _ := by ring
      have h6 : 0 ≤ μ^(2/3:ℝ) := by positivity
      have h7 : 0 ≤ y^(2*δ) := by positivity
      have h8 : 0 ≤ (n:ℝ)^(2/3:ℝ)*y^((a-2*δ)/3) := by positivity
      nlinarith [mul_nonneg h6 h7]
  -- the shells
  let W (j : ℕ) := A*2^j
  have hWs (j) : W (j+1) = W j+W j := by unfold W; ring
  have hWA (j) : A ≤ W j := le_mul_of_one_le_right hA.le (one_le_pow₀ (by norm_num))
  have hWp (b : ℝ) (j : ℕ) : (W j)^b = A^b*((2:ℝ)^b)^j := by
    unfold W
    rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (j:ℝ) b]
  have inner (n J : ℕ) : CountBound f n (Ico (-W J) (W J)) (C₁*(n:ℝ)^(2/3:ℝ) +
      2*K*∑ j ∈ Finset.range J, ((W j)^(2*δ) + (n:ℝ)^(2/3:ℝ)*(W j)^((a-2*δ)/3))) := by
    induction J with
    | zero => simpa [W] using hloc n
    | succ J ih =>
      have hw := hWA J
      have hw0 : 0 < W J := hA.trans_le hw
      have h1 := shell n (u := W J) hw (fun x hx => hx.1.trans (le_abs_self x))
        fun x hx => by rw [abs_of_nonneg (hw0.le.trans hx.1)]; linarith [hx.2]
      have h2 := shell n (u := -(2*W J)) hw (fun x hx => by
        rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
        fun x hx => by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1]
      refine ((ih.union h1).union h2).mono ?_ (le_of_eq ?_)
      · intro x hx
        rw [hWs] at hx
        rcases lt_or_ge x (-W J) with h4 | h4
        · exact .inr ⟨by linarith [hx.1], by linarith⟩
        rcases lt_or_ge x (W J) with h5 | h5
        · exact .inl (.inl ⟨h4, h5⟩)
        · exact .inl (.inr ⟨h5, by linarith [hx.2]⟩)
      · rw [Finset.sum_range_succ]; ring
  let ρ := (2:ℝ)^(2*δ)
  have hρ : 1 < ρ := Real.one_lt_rpow (by norm_num) (by linarith)
  let r := (2:ℝ)^((a-2*δ)/3)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [h.hδ])
  have hr0 : 0 < r := by positivity
  let Z := A^((a-2*δ)/3)
  have hZ : 0 < Z := by positivity
  have hρ1 : 0 < ρ-1 := by linarith
  have hr1 : 0 < 1-r := by linarith
  refine ⟨C₁+2*K*(ρ/(ρ-1)+Z/(1-r))+2*μ, by positivity, fun n => ?_⟩
  set N := (n:ℝ)^(2/3:ℝ)
  have hN : 0 ≤ N := by positivity
  -- the last shell
  have hex : ∃ J : ℕ, N ≤ (W J)^(2*δ) := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt N hρ
    refine ⟨J, hJ.le.trans ?_⟩
    rw [hWp]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hA1 (by linarith))
  let J := Nat.find hex
  have hJ : N ≤ (W J)^(2*δ) := Nat.find_spec hex
  have hw := hWA J
  have hw0 : 0 < W J := hA.trans_le hw
  have b1 : ∑ j ∈ Finset.range J, (W j)^(2*δ) ≤ ρ/(ρ-1)*N := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0]; simp; positivity
    · have h1 : (W (J-1))^(2*δ) < N := not_le.mp (Nat.find_min hex (by omega : J-1 < J))
      have h2 : A^(2*δ)*ρ^J = ρ*(W (J-1))^(2*δ) := by
        rw [hWp]; change _ = ρ*(_*ρ^(J-1))
        obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hi]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
      simp_rw [hWp]
      rw [← Finset.mul_sum]
      calc _ ≤ A^(2*δ)*(ρ^J/(ρ-1)) := by gcongr; exact geom_sum_lt hρ J
        _ = ρ/(ρ-1)*(W (J-1))^(2*δ) := by rw [← mul_div_assoc, h2]; ring
        _ ≤ _ := by gcongr
  have b2 : ∑ j ∈ Finset.range J, N*(W j)^((a-2*δ)/3) ≤ Z/(1-r)*N := by
    simp_rw [hWp]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc _ ≤ N*(Z*(1/(1-r))) := by gcongr; exact geom_sum_le' hr0.le hr J
      _ = _ := by ring
  have b3 : n*(μ*(W J)^(-δ)) ≤ μ*N := by
    rcases n.eq_zero_or_pos with h0 | h0
    · simp only [h0, Nat.cast_zero, zero_mul]; positivity
    have hn : (0:ℝ) < n := by exact_mod_cast h0
    have h1 : (n:ℝ)^(1/3:ℝ) ≤ (W J)^δ := by
      have h2 := Real.rpow_le_rpow hN hJ (show (0:ℝ) ≤ 1/2 by norm_num)
      rw [← Real.rpow_mul hn.le, ← Real.rpow_mul hw0.le] at h2
      convert h2 using 2 <;> ring
    have h3 : (n:ℝ) = (n:ℝ)^(1/3:ℝ)*N := by unfold N; rw [← Real.rpow_add hn]; norm_num
    rw [Real.rpow_neg hw0.le, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc n*μ = μ*N*(n:ℝ)^(1/3:ℝ) := by nth_rw 1 [h3]; ring
      _ ≤ _ := by gcongr
  have r1 := CountBound.tally hf n (measurableSet_Ici (a := W J))
  have r2 := CountBound.tally hf n (measurableSet_Iic (a := -W J))
  have t1 := mass (measurableSet_Ici (a := W J)) hw0 fun x hx => le_trans hx (le_abs_self x)
  have t2 := mass (measurableSet_Iic (a := -W J)) hw0 fun x hx => by
    have hx : x ≤ -W J := hx
    rw [abs_of_nonpos (by linarith)]; linarith
  have t1' := mul_le_mul_of_nonneg_left t1 (Nat.cast_nonneg n)
  have t2' := mul_le_mul_of_nonneg_left t2 (Nat.cast_nonneg n)
  refine (((inner n J).union r1).union r2).mono ?_ ?_
  · intro x _
    rcases le_or_gt x (-W J) with h4 | h4
    · exact .inr h4
    rcases lt_or_ge x (W J) with h5 | h5
    · exact .inl (.inl ⟨h4.le, h5⟩)
    · exact .inl (.inr h5)
  · rw [Finset.sum_add_distrib]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity : 0 ≤ 2*K)
    have h2 : (C₁+2*K*(ρ/(ρ-1)+Z/(1-r))+2*μ)*N =
      C₁*N + 2*K*(ρ/(ρ-1)*N + Z/(1-r)*N) + μ*N + μ*N := by ring
    rw [h2]
    linarith

end OracleCount

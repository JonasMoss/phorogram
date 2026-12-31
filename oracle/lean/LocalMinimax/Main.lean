import LocalMinimax.Near

/-! # A local minimax bound for all estimators

`local_minimax`: let f be a positive C¹ density on [0,1]. For every large n and every estimator there is a
density g in H¹[0,1] within C n^(-1/3) of f, monotone where f is, at which the mean integrated squared error
is at least 0.34 n^(-2/3) ∫ (f|f'|)^(2/3). -/

open Set MeasureTheory Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.LocalMinimax
open GeneralPilot NoUniform

variable {f : ℝ → ℝ}

theorem ext_deriv (hf : ContDiffOn ℝ 1 f (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (ext f) (derivWithin f (Icc 0 1) x) x := by
  have hx' := Ioo_subset_Icc_self hx
  have h1 := ((hf.differentiableOn one_ne_zero x hx').hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using ext_eq hy

theorem slope_integral (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) =
      ∫ x in (0:ℝ)..1, (f x * |derivWithin f (Icc 0 1) x|)^(2/3:ℝ) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx1 hx
  rw [uIoc_of_le zero_le_one] at hx
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (hx.2.lt_of_ne hx1))]

theorem loss_low {ε w ψ V l d c : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/100000) (hψ : 0 ≤ ψ) (hl : 0 ≤ l)
    (h2 : 3.446 * ψ ≤ d^2 * c^2) (h3 : (1-4*ε)*(d^2*(c*w)^2) ≤ V^2) :
    (w^2*0.3445*(1-10*ε)*ψ) * l ≤ V^2 * l * (1/2 - 4*ε)/5 := by
  have a1 : (1-4*ε)*(w^2*(3.446*ψ)) ≤ V^2 := by
    refine le_trans ?_ h3
    have : d^2*(c*w)^2 = w^2*(d^2*c^2) := by ring
    rw [this]
    have : 0 ≤ 1-4*ε := by linarith
    gcongr
  have a2 : 0 ≤ (1/2-4*ε)/5 := by linarith
  have a3 : 0 ≤ w^2*ψ := mul_nonneg (sq_nonneg _) hψ
  have a4 : 0.3445*(1-10*ε) ≤ (1-4*ε)*3.446*((1/2-4*ε)/5) := by nlinarith
  calc (w^2*0.3445*(1-10*ε)*ψ) * l = (w^2*ψ*(0.3445*(1-10*ε)))*l := by ring
    _ ≤ (w^2*ψ*((1-4*ε)*3.446*((1/2-4*ε)/5)))*l := by gcongr
    _ = ((1-4*ε)*(w^2*(3.446*ψ)))*((1/2-4*ε)/5)*l := by ring
    _ ≤ V^2*((1/2-4*ε)/5)*l := by gcongr
    _ = _ := by ring

theorem sum_low {ι : Type*} {G : Finset ι} {ψ : ι → ℝ} {ε w J M : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1/100000) (hJ : 0 ≤ J) (h : (1-ε)*J ≤ ∑ m ∈ G, ψ m/M) :
    w^2*(0.34*J) ≤ ∑ m ∈ G, w^2*0.3445*(1-10*ε)*ψ m/M := by
  have e : ∑ m ∈ G, w^2*0.3445*(1-10*ε)*ψ m/M = w^2*0.3445*(1-10*ε)*∑ m ∈ G, ψ m/M := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [e]
  have k1 : 0 ≤ w^2*0.3445*(1-10*ε) := mul_nonneg (by positivity) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h k1)
  have k2 : 0.34 ≤ 0.3445*(1-10*ε)*(1-ε) := by nlinarith
  have k3 : 0 ≤ w^2*J := by positivity
  nlinarith [mul_le_mul_of_nonneg_left k2 k3]

set_option maxHeartbeats 800000 in
-- one long bookkeeping proof
/-- The case of a density with positive ∫ (f|f'|)^(2/3). -/
theorem minimax_pos (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hmass : ∫ x in (0:ℝ)..1, f x = 1) (hJ : 0 < ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ est : (Fin n → ℝ) → ℝ → ℝ, Measurable (uncurry est) →
      ∃ g, Near f (C * (n:ℝ)^(-(1/3):ℝ)) g ∧
        ENNReal.ofReal ((n:ℝ)^(-(2/3):ℝ) * (0.34 * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ≤
          risk est g := by
  rw [slope_integral hf] at hJ ⊢
  set D := derivWithin f (Icc 0 1) with hDdef
  set J := ∫ x in (0:ℝ)..1, (f x * |D x|)^(2/3:ℝ) with hJdef
  have hD : ContinuousOn D (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨lo, hi, lam, H⟩ := ext_base hf hpos hmass
  obtain ⟨η, hη0, hη1, main⟩ := Base.many_blocks
  let ε := η/100
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1/100000 := by simp only [ε]; linarith
  obtain ⟨M, G, hM, hG, hsum⟩ := pieces hf.continuousOn hD hpos hJ hε0
  have hM0 : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hp (m : Fin M) : (m:ℝ)/M ∈ Icc ((m:ℝ)/M) (((m:ℝ)+1)/M) := ⟨le_rfl, by gcongr; linarith⟩
  have hφ (m : Fin M) : 0 < f (m/M) := hpos _ (piece_mem hM m (hp m))
  let c (m : Fin M) : ℝ := unitLen (f (m/M)) (D (m/M))
  have hc0 (m : Fin M) : 0 ≤ c m := by
    have := hφ m
    simp only [c, unitLen]; positivity
  let S := 1 + ∑ m, c m
  have hcS (m : Fin M) : c m ≤ S := by
    have := Finset.single_le_sum (f := c) (fun m _ => hc0 m) (Finset.mem_univ m)
    simp only [S]; linarith
  have hS1 : 1 ≤ S := by
    have := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => hc0 m
    simp only [S]; linarith
  have hhi : 0 < hi := H.pos.trans_le ((H.mem 0).1.trans (H.mem 0).2)
  refine ⟨2*lam*(1+hi)*S + 1, by have := H.lam0; positivity, ?_⟩
  -- the largest length tends to zero
  have hlim : Tendsto (fun n : ℕ => S * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul S
    simpa using this
  have small (a : ℝ) (b : ℝ) (hb : 0 < b) : ∀ᶠ n : ℕ in atTop, a * (S * (n:ℝ)^(-(1/3):ℝ)) ≤ b := by
    have := hlim.const_mul a
    rw [mul_zero] at this
    exact (this.eventually_lt_const hb).mono fun n h => h.le
  filter_upwards [small lam η hη0, small hi η hη0, small (2*M) ε hε0, small (lam^2*S^3) η hη0,
    eventually_ge_atTop (⌈1/η⌉₊ + 1)] with n s1 s2 s3 s4 hn est hest
  have hn1 : 1/η ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have hn2 : 1 ≤ η*n := by rwa [div_le_iff₀' hη0] at hn1
  have hn0 : (0:ℝ) < n := by exact_mod_cast (Nat.succ_pos _).trans_le hn
  set w := (n:ℝ)^(-(1/3):ℝ) with hw
  have hw0 : 0 < w := by positivity
  have hw3 : n*w^3 = 1 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hn0.ne']
  have hw2 : (n:ℝ)^(-(2/3):ℝ) = w^2 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  -- the blocks
  let N (m : Fin M) : ℕ := ⌈1/(M*(c m*w))⌉₊ + 1
  have hN (m : Fin M) : 0 < N m := Nat.succ_pos _
  let B := tiles hM hN G
  have len (m : Fin M) (hm : m ∈ G) : (1-ε)*(c m*w) ≤ tile M N m ∧ tile M N m ≤ c m*w := by
    have hcm : 0 < c m := unitLen_pos (hφ m) (hG m hm).1
    have hL : 0 < c m*w := by positivity
    have n1 : 1/(M*(c m*w)) ≤ N m := (Nat.le_ceil _).trans (by simp [N])
    have n2 : (N m:ℝ) ≤ 1/(M*(c m*w)) + 2 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 1/(M*(c m*w)) by positivity)).le
      simp only [N]; push_cast; linarith
    have hNm : (0:ℝ) < N m := Nat.cast_pos.mpr (hN m)
    have small' : 2*M*(c m*w) ≤ ε :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcS m) hw0.le) (by positivity)).trans s3
    unfold tile
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have h1 : M*(c m*w)*N m ≤ 1 + 2*M*(c m*w) := by
        have := mul_le_mul_of_nonneg_left n2 (show 0 ≤ M*(c m*w) by positivity)
        rw [mul_add, mul_one_div_cancel (by positivity)] at this
        linarith
      have h2 : (1-ε)*(M*(c m*w)*N m) ≤ (1-ε)*(1+ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at n1
      linarith
  have hl (z : Σ m : G, Fin (N m)) : B.l z ≤ S*w :=
    (len z.1.1 z.1.2).2.trans (mul_le_mul_of_nonneg_right (hcS _) hw0.le)
  have sub (z : Σ m : G, Fin (N m)) : Icc (B.a z) (B.a z + B.l z) ⊆
      Icc (((z.1.1:ℕ):ℝ)/M) ((((z.1.1:ℕ):ℝ)+1)/M) :=
    Icc_subset_Icc (tile_in hM hN z.1.1 z.2).1 (tile_in hM hN z.1.1 z.2).2
  have sub01 (z : Σ m : G, Fin (N m)) : Icc (B.a z) (B.a z + B.l z) ⊆ Icc 0 1 :=
    fun x hx => piece_mem hM z.1.1 (sub z hx)
  have inn (z : Σ m : G, Fin (N m)) {x : ℝ} (hx : x ∈ Ioo (B.a z) (B.a z + B.l z)) :
      HasDerivAt (ext f) (D x) x ∧ |D x - D ((z.1.1:ℕ)/M)| ≤ ε*|D ((z.1.1:ℕ)/M)| :=
    ⟨ext_deriv hf ⟨(B.lo z).trans_lt hx.1, hx.2.trans_le (B.hi z)⟩,
      ((hG _ z.1.2).2 x (sub z (Ioo_subset_Icc_self hx))).2⟩
  have hmono (z : Σ m : G, Fin (N m)) : StrictMonoOn (ext f) (Icc (B.a z) (B.a z + B.l z)) ∨
      StrictAntiOn (ext f) (Icc (B.a z) (B.a z + B.l z)) := by
    rcases (hG _ z.1.2).1.lt_or_gt with h | h
    · refine .inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) H.cont.continuousOn fun x hx => ?_)
      rw [interior_Icc] at hx
      obtain ⟨h1, h2⟩ := inn z hx
      rw [h1.deriv]
      rw [abs_of_neg h] at h2
      nlinarith [(abs_le.mp h2).2]
    · refine .inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) H.cont.continuousOn fun x hx => ?_)
      rw [interior_Icc] at hx
      obtain ⟨h1, h2⟩ := inn z hx
      rw [h1.deriv]
      rw [abs_of_pos h] at h2
      nlinarith [(abs_le.mp h2).1]
  -- the rise in a block
  have hrise (z : Σ m : G, Fin (N m)) : ∃ r, rise (ext f) B z = r * B.l z ∧
      |r - D ((z.1.1:ℕ)/M)| ≤ ε*|D ((z.1.1:ℕ)/M)| := by
    have hlz := B.pos z
    obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope (ext f) D (show B.a z < B.a z + B.l z by linarith)
      H.cont.continuousOn fun x hx => (inn z hx).1
    refine ⟨D x, ?_, (inn z hx).2⟩
    rw [add_sub_cancel_left, eq_div_iff hlz.ne'] at h
    exact h.symm
  have hcube (m : Fin M) : n*(c m*w)^3 = 32/5*f (m/M)/D (m/M)^2 := by
    rw [mul_pow, unitLen_cube (hφ m), mul_left_comm, hw3, mul_one]
  have hV (z : Σ m : G, Fin (N m)) : n*(rise (ext f) B z * B.l z)^2 ≤ η := by
    have hlz := B.pos z
    have b1 : |rise (ext f) B z| ≤ lam * B.l z := by
      have := H.lip (B.a z + B.l z) (B.a z)
      rwa [add_sub_cancel_left, abs_of_pos hlz] at this
    have b2 : (rise (ext f) B z * B.l z)^2 ≤ (lam*(S*w)*(S*w))^2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hlz]
      have := hl z
      have := H.lam0
      have : 0 ≤ S*w := by positivity
      gcongr
      exact b1.trans (by gcongr)
    refine (mul_le_mul_of_nonneg_left b2 hn0.le).trans (le_trans (le_of_eq ?_) s4)
    calc n*(lam*(S*w)*(S*w))^2 = lam^2*S^4*w*(n*w^3) := by ring
      _ = _ := by rw [hw3]; ring
  have hR (z : Σ m : G, Fin (N m)) : |n*(rootRise (ext f) B z^2 * B.l z) - 8/5| ≤ η := by
    obtain ⟨r, r1, r2⟩ := hrise z
    have hlz := B.pos z
    have p1 : B.a z ∈ Icc (B.a z) (B.a z + B.l z) := ⟨le_rfl, by linarith⟩
    have p2 : B.a z + B.l z ∈ Icc (B.a z) (B.a z + B.l z) := ⟨by linarith, le_rfl⟩
    have q (x : ℝ) (hx : x ∈ Icc (B.a z) (B.a z + B.l z)) :
        |ext f x - f ((z.1.1:ℕ)/M)| ≤ ε*f ((z.1.1:ℕ)/M) := by
      rw [ext_eq (sub01 z hx)]; exact ((hG _ z.1.2).2 x (sub z hx)).1
    have := signal_near (hφ z.1.1) (hG _ z.1.2).1 hε0.le (by linarith) hn0.le (hcube z.1.1)
      (mul_nonneg (hc0 _) hw0.le) (len z.1.1 z.1.2).1 (len z.1.1 z.1.2).2 (q _ p1) (q _ p2) r1 r2
    refine this.trans ?_
    simp only [ε]; linarith
  have hδ : (0:ℝ) < ε := hε0
  have hεη : ε ≤ η := by simp only [ε]; linarith
  have hSw : 0 ≤ S*w := by positivity
  obtain ⟨θ, hθ⟩ := main (δ := ε) (h := S*w) (B := B) H hε0 hεη hSw hl s1 s2 hn2 hmono hV hR est hest
  refine ⟨alt (ext f) B ε θ, ?_, le_trans (ENNReal.ofReal_le_ofReal ?_) hθ⟩
  · have := H.near (B := B) hε0 (by linarith) hSw hl (by linarith) hmono θ
    refine ⟨this.h1, this.pos, fun x hx => (this.close x hx).trans ?_, this.mono, this.anti⟩
    nlinarith
  -- the sum of the losses
  · let ψ (m : Fin M) : ℝ := (f (m/M) * |D (m/M)|)^(2/3:ℝ)
    have hψ (m : Fin M) : 0 ≤ ψ m := Real.rpow_nonneg (mul_nonneg (hφ m).le (abs_nonneg _)) _
    have one (z : Σ m : G, Fin (N m)) : (w^2*0.3445*(1-10*ε)*ψ z.1) * tile M N z.1 ≤
        rise (ext f) B z^2 * B.l z * (1/2 - 4*ε)/5 := by
      obtain ⟨r, r1, r2⟩ := hrise z
      have t1 := rise_low (L := c z.1*w) hε0.le (by linarith) (mul_nonneg (hc0 _) hw0.le)
        (len z.1.1 z.1.2).1 r2
      exact loss_low hε0.le hε1 (hψ _) (B.pos z).le (unitLen_sq (hφ z.1.1) (hG _ z.1.2).1) (by rw [r1]; exact t1)
    refine le_trans ?_ (Finset.sum_le_sum fun z _ => one z)
    rw [tiles_sum hM hN (fun m => w^2*0.3445*(1-10*ε)*ψ m), hw2]
    exact sum_low hε0.le hε1 hJ.le hsum

end OracleCount.LocalMinimax

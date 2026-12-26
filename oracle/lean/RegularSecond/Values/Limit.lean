module

public import RegularSecond.Values.Chain

/-! # The density: the limit of the stages -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

variable {h k u : ℝ → ℝ} {m n N : ℕ} {δ : ℝ}

/-- Robustness of the rough risk. -/
theorem rough_robust (hh : Adm h) (hk : Adm k) (hm : 0 < m) (n : ℕ) (hδ : δ ≤ 1)
    (hd : ‖hh.slope.toLp h - hk.slope.toLp k‖ ≤ δ) : |rough h n m - rough k n m| ≤ 6 * δ := by
  have := bias_robust hh.unitH1 hk.unitH1 hm hk.le ((norm_nonneg _).trans hd) hδ fun x hx => by
    rw [dens_of_mem hx, dens_of_mem hx, add_sub_add_left_eq_sub]
    exact (prim_diff_le hh.slope hk.slope hx).trans hd
  rwa [rough, rough, add_sub_add_left_eq_sub]

theorem Low.robust (hh : Adm h) (hk : Adm k) (hδ : 0 < δ) (h1 : δ ≤ 1 / 16) (hN : 2 ≤ N)
    (hs : δ * scale N ≤ 1 / 2) (hd : ‖hh.slope.toLp h - hk.slope.toLp k‖ ≤ 2 * (δ * scale N))
    (H : Low k δ N n) : Low h (13 * δ) N n := by
  intro m hw hne
  have hsc := scale_pos hN
  have a1 := (abs_le.mp (rough_robust hh hk hw.1 n (by linarith) hd)).1
  have a2 := (abs_le.mp (rough_robust hh hk (by omega : 0 < N) n (by linarith) hd)).2
  have a3 := H m hw hne
  have a4 : 24 * δ + 1 / (13 * δ) ≤ 1 / δ := by
    have e : 1 / (13 * δ) = 1 / 13 * (1 / δ) := by field_simp
    have : 16 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [e]; linarith
  have a5 : 24 * (δ * scale N) + scale N / (13 * δ) ≤ scale N / δ := by
    have := mul_le_mul_of_nonneg_right a4 hsc.le
    calc _ = (24 * δ + 1 / (13 * δ)) * scale N := by ring
      _ ≤ _ := this
      _ = _ := by ring
  linarith

theorem High.robust (hh : Adm h) (hk : Adm k) (hδ : 0 < δ) (hN : 2 ≤ N)
    (hs : δ * scale N ≤ 1 / 2) (hd : ‖hh.slope.toLp h - hk.slope.toLp k‖ ≤ 2 * (δ * scale N))
    (H : High k δ N n) : High h (13 * δ) N n := by
  obtain ⟨l, h1, S, h2, h3⟩ := H
  refine ⟨l, fun m hw => ?_, S, le_trans ?_ h2, fun m hm => ⟨(h3 m hm).1, ?_⟩⟩
  · have a1 := (abs_le.mp (rough_robust hh hk hw.1 n (by linarith) hd)).1
    have := h1 m hw
    linarith
  · exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
  · have a1 := (abs_le.mp (rough_robust hh hk (h3 m hm).1.1 n (by linarith) hd)).2
    have := (h3 m hm).2
    linarith

theorem scale_le_one (hN : 2 ≤ N) : scale N ≤ 1 := by
  have h1 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : log (N:ℝ) ≤ N := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [scale, div_le_one (by positivity)]
  calc _ ≤ √((N:ℝ) * N) := by gcongr
    _ = N := Real.sqrt_mul_self (by linarith)
    _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)

/-- What the density has to satisfy. -/
def Swings (h : ℝ → ℝ) (P : (ℝ → ℝ) → ℝ → ℕ → ℕ → Prop) : Prop := ∀ ε > (0:ℝ), ∃ N n : ℕ, 1 / ε ≤ N ∧
  0 < n ∧ |slopeEnergy h * n / (6 * N ^ 3) - 1| ≤ ε ∧ ∃ δ, 0 < δ ∧ δ ≤ ε ∧ P h δ N n

theorem exists_slope : ∃ h : ℝ → ℝ, Adm h ∧ Swings h Low ∧ Swings h High := by
  obtain ⟨s, N, n, H⟩ := exists_chain
  let U : ℕ → Lp ℝ 2 unitM := fun i => (s i).good.memLp.toLp (s i).h
  let d : ℕ → ℝ := fun i => (s i).tol
  have d0 (i) : 0 < d i := (s i).pos
  have dh (i j : ℕ) : d (i + j) ≤ d i * (1 / 2) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := (H (i + j)).half
      calc _ ≤ d (i + j) / 2 := this
        _ ≤ d i * (1 / 2) ^ j / 2 := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have gs : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j := summable_geometric_two
  have ds : Summable d := by
    refine Summable.of_nonneg_of_le (fun i => (d0 i).le) (fun j => ?_) (gs.mul_left (d 0))
    simpa using dh 0 j
  have hU (i) : dist (U i) (U (i + 1)) ≤ d i := by
    rw [dist_comm, dist_eq_norm]; exact (H i).dist
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hU ds)
  have hdist (i) : ‖U i - V‖ ≤ 2 * d i := by
    rw [← dist_eq_norm]
    refine (dist_le_tsum_of_dist_le_of_tendsto d hU ds hV i).trans ?_
    calc _ ≤ ∑' j : ℕ, d i * (1 / 2) ^ j :=
          Summable.tsum_le_tsum (dh i) (ds.comp_injective (add_right_injective i)) (gs.mul_left _)
      _ = _ := by rw [tsum_mul_left, tsum_geometric_two]; ring
  let h : ℝ → ℝ := fun x => V x
  have hm : MemLp h 2 unitM := Lp.memLp V
  have hVe : hm.toLp h = V := Lp.toLp_coeFn V hm
  have hd0 : Tendsto d atTop (𝓝 0) := ds.tendsto_atTop_zero
  have near : ‖V - base‖ ≤ 1 / 8 := by
    refine le_of_tendsto ((hV.sub_const base).norm) (.of_forall fun i => ?_)
    have := (s i).near
    have := d0 i
    change ‖(s i).good.memLp.toLp (s i).h - base‖ ≤ _
    linarith [(s i).pos]
  have mean : ∫ x in (0:ℝ)..1, prim h x = 1 / 8 := by
    have i {u} (hu : MemLp u 2 unitM) : IntervalIntegrable (prim u) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact continuousOn_prim hu)
    have b (j : ℕ) : |(∫ x in (0:ℝ)..1, prim h x) - 1 / 8| ≤ 2 * d j := by
      rw [← (s j).mean, ← intervalIntegral.integral_sub (i hm) (i (s j).good.memLp)]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
        (f := fun x => prim h x - prim (s j).h x) (C := 2 * d j) fun x hx => by
          rw [uIoc_of_le zero_le_one] at hx
          rw [Real.norm_eq_abs]
          refine (prim_diff_le hm (s j).good.memLp (Ioc_subset_Icc_self hx)).trans ?_
          rw [hVe, norm_sub_rev]; exact hdist j
      simpa using this
    have := ge_of_tendsto' (by simpa using hd0.const_mul 2) b
    linarith [abs_nonpos_iff.mp this]
  have A : Adm h := adm_of_near hm (by rw [hVe]; exact near) mean
  have two (i) : 2 ≤ N i := by
    have h1 := (H i).large
    have h2 : (16:ℝ) ≤ 1 / (s i).tol := by
      rw [le_div_iff₀ (s i).pos]; linarith [(s i).tol_le]
    exact_mod_cast (by linarith : (2:ℝ) ≤ N i)
  have close (i) : ‖A.slope.toLp h - (s (i + 1)).good.slope.toLp (s (i + 1)).h‖ ≤
      2 * (d i * scale (N i)) := by
    have := hdist (i + 1)
    rw [norm_sub_rev] at this
    have h2 := (H i).tiny
    change ‖hm.toLp h - U (i + 1)‖ ≤ _
    rw [hVe]
    change d (i + 1) ≤ _ at h2
    linarith
  have small (i) : d i * scale (N i) ≤ 1 / 2 := by
    have a1 := scale_le_one (two i)
    have a2 := (scale_pos (two i)).le
    have a3 : d i ≤ 1 / 16 := (s i).tol_le
    nlinarith [d0 i]
  -- the energies agree in the limit
  have en (i) : |slopeEnergy h * n i / (6 * N i ^ 3) - 1| ≤ 200 * d i := by
    have a0 := (H i).size
    have a1 := hdist i
    have a3 : d i ≤ 1 / 16 := (s i).tol_le
    have a4 := d0 i
    rw [slopeEnergy_eq hm, hVe]
    rw [slopeEnergy_eq (s i).good.memLp] at a0
    change |‖U i‖ ^ 2 * n i / (6 * N i ^ 3) - 1| ≤ d i at a0
    have a5 := abs_norm_sub_norm_le (U i) V
    have a6 : ‖U i - base‖ ≤ 1 / 8 := by
      have := (s i).near; have := (s i).pos
      change ‖(s i).good.memLp.toLp (s i).h - base‖ ≤ _
      linarith
    have a7 := norm_sub_norm_le base (U i)
    rw [norm_sub_rev, norm_base] at a7
    have a8 := norm_sub_norm_le (U i) base
    rw [norm_base] at a8
    have a9 := norm_sub_norm_le V base
    rw [norm_base] at a9
    set x := ‖U i‖
    set y := ‖V‖
    have x0 : 1 / 8 ≤ x := by linarith
    have y0 : 0 ≤ y := norm_nonneg _
    set q := (n i : ℝ) / (6 * N i ^ 3)
    have q0 : 0 ≤ q := by positivity
    have e1 : x ^ 2 * n i / (6 * N i ^ 3) = x ^ 2 * q := by rw [mul_div_assoc]
    have e2 : y ^ 2 * n i / (6 * N i ^ 3) = y ^ 2 * q := by rw [mul_div_assoc]
    rw [e1] at a0
    rw [e2]
    have b1 : q ≤ 68 := by
      have := (abs_le.mp a0).2
      have : (1 / 8) ^ 2 * q ≤ x ^ 2 * q := by gcongr
      linarith
    have b2 : |y ^ 2 - x ^ 2| ≤ 2 * d i := by
      have : y ^ 2 - x ^ 2 = (y - x) * (y + x) := by ring
      rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ y + x), abs_sub_comm]
      calc _ ≤ 2 * d i * 1 := by gcongr; exacts [a5.trans a1, by linarith]
        _ = _ := by ring
    have e3 : y ^ 2 * q - 1 = (y ^ 2 - x ^ 2) * q + (x ^ 2 * q - 1) := by ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg q0]
    have : |y ^ 2 - x ^ 2| * q ≤ 2 * d i * 68 := by gcongr
    linarith
  have main (e : ℕ → ℕ) (he : Tendsto e atTop atTop) (P : (ℝ → ℝ) → ℝ → ℕ → ℕ → Prop)
      (hP : ∀ i, P h (13 * d (e i)) (N (e i)) (n (e i))) : Swings h P := by
    intro ε hε
    obtain ⟨i, hi⟩ := ((hd0.comp he).eventually_le_const (show 0 < ε / 200 by positivity)).exists
    change d (e i) ≤ _ at hi
    refine ⟨N (e i), n (e i), ?_, (H _).pos, (en _).trans (by linarith), 13 * d (e i),
      by have := d0 (e i); positivity, by linarith [d0 (e i)], hP i⟩
    refine le_trans ?_ (H _).large
    exact one_div_le_one_div_of_le (d0 _) (by change d (e i) ≤ ε; linarith)
  refine ⟨h, A, main (fun i => 2 * i) (tendsto_id.const_mul_atTop' two_pos) _ fun i => ?_,
    main (fun i => 2 * i + 1) (tendsto_atTop_mono (fun i => (by omega : i ≤ 2 * i + 1)) tendsto_id)
      _ fun i => ?_⟩
  · have hp := (H (2 * i)).prop
    rw [Kind, ite_eq_left (even_two_mul i)] at hp
    exact hp.robust A (s _).good.toAdm (s _).pos (s _).tol_le (two _) (small _) (close _)
  · have hp := (H (2 * i + 1)).prop
    rw [Kind, ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i))] at hp
    exact hp.robust A (s _).good.toAdm (s _).pos (two _) (small _) (close _)

end OracleCount.RegularSecond.Values

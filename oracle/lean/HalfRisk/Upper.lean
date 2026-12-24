module

public import HalfRisk.Middle

/-! # The upper bound for all fine knot sets at once

The chain starts at the forced knot 0 with bins of length about 2w', where w ≤ w' ≤ 3w and
w = A n^{-1/3}, up to a point near a. It uses the mesh in [a,L] and bins of length about 2w' beyond.
The bins outside [a,L] cost little when a is small and L is large. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open GeneralPilot LineRisk SharpRisk
variable {f : ℝ → ℝ}

/-- The bins near 0 and in the tail cost little when a is small and L is large. -/
theorem exists_ends (h : HalfH1 f) (c c' : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ a L : ℝ, 0 < a ∧ 4*a ≤ L ∧
    c*(2*(∫ x in (0:ℝ)..2*a, slope f x ^ 2) + 2*outside (fun x => slope f x ^ 2) (L/2)) +
      c'*(2*(∫ x in (0:ℝ)..2*a, cut f x) + 2*outside (cut f) (L/2)) < δ := by
  have hz {u : ℝ → ℝ} (hu : Integrable u) :
      Tendsto (fun a : ℝ => ∫ x in (0:ℝ)..2*a, u x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun a : ℝ => ∫ x in (0:ℝ)..2*a, u x :=
      (intervalIntegral.continuous_primitive (fun a b => hu.intervalIntegrable (a := a) (b := b))
        0).comp (continuous_const.mul continuous_id)
    have h1 := hc.tendsto 0
    simp only [mul_zero, intervalIntegral.integral_same] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun L : ℝ => L/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hf := h.density.integrable
  have hs := slope_sq h
  have h3 := (((hz hs).const_mul 2).const_mul c).add (((hz hf).const_mul 2).const_mul c')
  have h4 := ((((outside_tendsto hs).comp h2).const_mul 2).const_mul c).add
    ((((outside_tendsto hf).comp h2).const_mul 2).const_mul c')
  simp only [mul_zero, add_zero] at h3 h4
  obtain ⟨a, ha1, ha⟩ := ((h3.eventually_lt_const (half_pos hδ)).and self_mem_nhdsWithin).exists
  obtain ⟨L, hL1, hL⟩ := ((h4.eventually_lt_const (half_pos hδ)).and
    (eventually_ge_atTop (4*a))).exists
  refine ⟨a, L, ha, hL, ?_⟩
  simp only [Function.comp_apply] at hL1
  linarith

/-- An odd number of steps from 0 to c, with a step between w and 3w. -/
theorem exists_step {c w : ℝ} (hw : 0 < w) (hc : 3*w ≤ c) :
    ∃ (M : ℕ) (v : ℝ), 0 < M ∧ (2*M+1)*v = c ∧ w ≤ v ∧ v ≤ 3*w := by
  have h0 : 1 ≤ (c/w-1)/2 := by
    rw [le_div_iff₀ two_pos, le_sub_iff_add_le, le_div_iff₀ hw]; linarith
  have hM : 0 < ⌊(c/w-1)/2⌋₊ := Nat.floor_pos.mpr h0
  have h1 := Nat.floor_le (zero_le_one.trans h0)
  have h2 := Nat.lt_floor_add_one ((c/w-1)/2)
  set M := ⌊(c/w-1)/2⌋₊
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0:ℝ) < 2*M+1 := by positivity
  have h3 : (2*M+1)*w ≤ c := by
    rw [← le_div_iff₀ hw]; linarith
  have h4 : c ≤ (2*M+3)*w := by
    rw [← div_le_iff₀ hw]; linarith
  refine ⟨M, c/(2*M+1), hM, by field_simp, ?_, ?_⟩
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; nlinarith

/-- **Upper bound for all fine sets.** For each δ there is an integrable variable with scaled mean
at most the limit plus δ that bounds the best loss for every fine set S. -/
theorem half_upper (h : HalfH1 f) {A : ℝ} (hA : 0 < A) {d K : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n)
    (hK : Tendsto K atTop atTop)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw n (tailLaw (cut f))) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw (cut f)) ≤ halfLimit f + δ ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw (cut f)), ∀ S : Set ℝ,
        HalfFine S (d n) (K n) (A * (n:ℝ)^(-(1/3):ℝ)) →
          lineKnotLoss (cut f) X (S ∩ Ici 0) ≤ U X := by
  obtain ⟨A', hA', htail⟩ := half_tail
  obtain ⟨w₀, hw₀, hsmall⟩ := half_mass_small h
  obtain ⟨a, L, ha, haL, hend⟩ := exists_ends h (81*A^2) (A'/A) (half_pos hδ)
  have hLa : a < L := by linarith
  have hf := h.density.integrable
  have hf0 := h.density.nonneg
  have hs2 := slope_sq h
  have hs0 : ∀ x, 0 ≤ slope f x ^ 2 := fun x => sq_nonneg _
  obtain ⟨q, hq, hmid⟩ := half_middle h ha hLa h0 hd (half_pos hδ)
  have hlim : sharpC * (∫ x in a..L, risk f x) ≤ halfLimit f := by
    rw [halfLimit_eq]
    exact mul_le_mul_of_nonneg_left (interval_le_integral (risk_int h) (risk_nn h) hLa.le)
      sharpC_nonneg
  have hcb : Tendsto (fun n : ℕ => A * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop).const_mul A
    rwa [mul_zero] at this
  have hWN : Tendsto (fun n : ℕ => 2*(L-a)/(blocks q n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (blocks_atTop hq))
  filter_upwards [hmid, hcb.eventually_lt_const (show 0 < min (a/6) (w₀/3) by positivity),
    hWN.eventually_lt_const ha, hd.eventually_lt_const hA, hK.eventually_ge_atTop L,
    eventually_ge_atTop 2, (blocks_atTop hq).eventually_ge_atTop 4]
    with n ⟨U, hUi, hUe, hU⟩ h3 hWN h4 h5 hn hN4
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set w := A * (n:ℝ)^(-(1/3):ℝ) with hwdef
  have hw : 0 < w := by positivity
  have hwa : 6*w < a := by linarith [h3.trans_le (min_le_left _ _)]
  have hww : 3*w < w₀ := by linarith [h3.trans_le (min_le_right _ _)]
  have hdw : d n ≤ w := by
    have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
    rw [hwdef, Real.rpow_neg hn'.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h4.le
  set N := blocks q n
  have hN0 : 0 < N := by omega
  set cL := a-(L-a)/2+2*(L-a)*((midL N:ℝ)/N) with hcLe
  set cR := a-(L-a)/2+2*(L-a)*((midR N:ℝ)/N) with hcRe
  have hW : 0 ≤ 2*(L-a) := by linarith
  have hW1 : 2*(L-a)*(1/(N:ℝ)) = 2*(L-a)/N := by ring
  have hcL : a ≤ cL ∧ cL ≤ 2*a := by
    have h6 := mul_le_mul_of_nonneg_left (midL_mem hN0).1 hW
    have h7 := mul_le_mul_of_nonneg_left (midL_mem hN0).2 hW
    constructor <;> linarith
  have hcR : L-a ≤ cR := by
    have h6 := mul_le_mul_of_nonneg_left (midR_mem hN0).1 hW
    linarith
  obtain ⟨M, w', hM, hMw, hw1, hw2⟩ := exists_step hw (show 3*w ≤ cL by linarith)
  have hw0 : 0 < w' := hw.trans_le hw1
  have hc0 : 0 ≤ cR - w' := by linarith
  have hb : L/2 ≤ cR - w' := by linarith
  set e := 2*(∫ x in (0:ℝ)..2*a, slope f x ^ 2) + 2*outside (fun x => slope f x ^ 2) (L/2)
  set p := 2*(∫ x in (0:ℝ)..2*a, cut f x) + 2*outside (cut f) (L/2)
  have he0 : 0 ≤ e := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume)
      (show (0:ℝ) ≤ 2*a by linarith) hs0
    have := outside_nonneg hs2 hs0 (show 0 ≤ L/2 by linarith)
    positivity
  have hp0 : 0 ≤ p := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume)
      (show (0:ℝ) ≤ 2*a by linarith) hf0
    have := outside_nonneg hf hf0 (show 0 ≤ L/2 by linarith)
    positivity
  obtain ⟨T, hTi, hTe, hT⟩ := htail h n hn (starts M (cR-w') w') w' e p hw0 he0 hp0
    (fun i => by unfold starts; split_ifs <;> positivity)
    (fun i => hsmall w' hw0 (hw2.trans hww.le) _)
    (windows_le hf hf0 (by linarith) hw0.le hb (hMw.trans_le hcL.2))
    (windows_le hs2 hs0 (by linarith) hw0.le hb (hMw.trans_le hcL.2))
  refine ⟨fun X => U X + T X, hUi.add hTi, ?_, ?_⟩
  · rw [integral_add hUi hTi, mul_add]
    have e1 : (n:ℝ)^(2/3:ℝ) * w^2 = A^2 := by
      rw [hwdef, mul_pow, ← Real.rpow_natCast ((n:ℝ)^(-(1/3):ℝ)), ← Real.rpow_mul hn'.le,
        mul_left_comm, ← Real.rpow_add hn']
      norm_num
    have e2 : (n:ℝ)^(2/3:ℝ) / (n*w) = 1/A := by
      have h6 : (n:ℝ) * (n:ℝ)^(-(1/3):ℝ) = (n:ℝ)^(2/3:ℝ) := by
        nth_rw 1 [← Real.rpow_one (n:ℝ)]
        rw [← Real.rpow_add hn']; norm_num
      rw [hwdef, mul_left_comm, h6]
      have : (n:ℝ)^(2/3:ℝ) ≠ 0 := by positivity
      field_simp
    have h6 : 9*w'^2*e + A'*p/(n*w') ≤ 81*w^2*e + A'*p/(n*w) := by
      have h7 : w'^2 ≤ (3*w)^2 := pow_le_pow_left₀ hw0.le hw2 2
      have h8 : A'*p/(n*w') ≤ A'*p/(n*w) := by gcongr
      nlinarith
    have h7 := mul_le_mul_of_nonneg_left (hTe.trans h6) (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)
    have h8 : (n:ℝ)^(2/3:ℝ) * (81*w^2*e + A'*p/(n*w)) = 81*A^2*e + A'/A*p := by
      calc _ = 81*((n:ℝ)^(2/3:ℝ) * w^2)*e + A'*p*((n:ℝ)^(2/3:ℝ) / (n*w)) := by ring
        _ = _ := by rw [e1, e2]; ring
    rw [h8] at h7
    linarith
  · filter_upwards [hU, hT, sample_pos h n] with X hX hX' hpos S hS
    obtain ⟨ρ, hρ⟩ := exists_floor hS hdw
    have hρ0 (z : ℝ) (hz : w ≤ z) : ρ z ∈ S ∩ Ici 0 := by
      obtain ⟨a1, -, a3, -⟩ := hρ z hz
      exact ⟨a1, by rw [mem_Ici]; linarith⟩
    have hdown : Down (S ∩ Ici 0) ρ (d n) (a-(L-a)/2) (2*(L-a)) := fun y hy => by
      have b1 := mul_le_mul_of_nonneg_left hy.1 hW
      have b2 := mul_le_mul_of_nonneg_left hy.2 hW
      have hz : w ≤ a-(L-a)/2+2*(L-a)*y := by linarith
      obtain ⟨-, a2, -, a4⟩ := hρ _ hz
      exact ⟨hρ0 _ hz, a2, a4 (by linarith)⟩
    obtain ⟨c1, c2⟩ := hX _ ρ hdown _ _ rfl rfl
    -- the knots near 0 and in the tail
    let v : ℕ → ℝ := fun i => if i = 0 then 0 else ρ ((2*i+1)*w')
    let s : ℕ → ℝ := fun j => ρ (cR+2*j*w')
    have hzv (i : ℕ) : w ≤ (2*i+1)*w' := by
      have : 0 ≤ (i:ℝ)*w' := by positivity
      linarith
    have hzs (j : ℕ) : w ≤ cR+2*j*w' := by
      have : 0 ≤ (j:ℝ)*w' := by positivity
      linarith
    have hvb (i : ℕ) : 2*i*w' ≤ v i ∧ v i ≤ (2*i+1)*w' := by
      by_cases hi : i = 0
      · simp only [v, hi, ite_true]; norm_num; exact hw0.le
      · simp only [v, hi, ite_false]
        obtain ⟨-, a2, a3, -⟩ := hρ _ (hzv i)
        constructor <;> linarith
    have hvl (i : ℕ) : v i + w' ≤ v (i+1) := by
      have a1 := (hvb (i+1)).1
      by_cases hi : i = 0
      · subst hi
        have : v 0 = 0 := by simp only [v, ite_true]
        rw [this]; push_cast at a1; linarith
      · have a2 := (hvb i).2
        push_cast at a1; linarith
    have hsb (j : ℕ) : cR-w'+2*j*w' ≤ s j ∧ s j ≤ cR+2*j*w' := by
      obtain ⟨-, a2, a3, -⟩ := hρ _ (hzs j)
      constructor
      · simp only [s]; linarith
      · exact a2
    have hsl (j : ℕ) : s j + w' ≤ s (j+1) := by
      have a1 := (hsb (j+1)).1
      have a2 := (hsb j).2
      push_cast at a1; linarith
    have hvM : v M = ρ cL := by
      simp only [v, hM.ne', ite_false, hMw]
    have hs00 : s 0 = ρ cR := by simp [s]
    have hTX (m : ℕ) : ∑ i ∈ Finset.range M, binLossOf (cut f) X (v i) (v (i+1)) +
        ∑ j ∈ Finset.range m, binLossOf (cut f) X (s j) (s (j+1)) ≤ T X := by
      have h6 := hX' (fun i => if i < M then v i else s (i-M))
        (fun i => if i < M then v (i+1) else s (i-M+1)) (fun i => by
          unfold starts
          by_cases hi : i < M
          · simp only [hi, ite_true]
            refine ⟨(hvb i).1, hvl i, (hvb (i+1)).2.trans_eq ?_⟩
            push_cast; ring
          · simp only [hi, ite_false]
            refine ⟨(hsb _).1, hsl _, (hsb _).2.trans_eq ?_⟩
            push_cast; ring) (M+m)
      rw [← sum_two M m (fun i => binLossOf (cut f) X (v i) (v (i+1)))
        (fun j => binLossOf (cut f) X (s j) (s (j+1)))]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h6
      split_ifs <;> rfl
    have hnat : Tendsto (fun j : ℕ => 2*(j:ℝ)*w') atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const hw0
    have h6 := c2 (lineKnotLoss (cut f) X (S ∩ Ici 0) - T X) fun C hC => by
      have h7 := half_loss_le h (fun i => (hpos i).le) (S := S ∩ Ici 0) (v := v) (s := s) (M := M)
        (C := C) (T := T X) (by simp only [v, ite_true]) (fun i => by linarith [hvl i])
        (fun i => by
          by_cases hi : i = 0
          · simp only [v, hi, ite_true]; exact ⟨hS.zero, mem_Ici.mpr le_rfl⟩
          · simp only [v, hi, ite_false]; exact hρ0 _ (hzv i))
        (fun j => by linarith [hsl j]) (fun j => hρ0 _ (hzs j))
        (tendsto_atTop_mono (fun j => (hsb j).1) (tendsto_atTop_add_const_left _ (cR-w') hnat))
        (by rw [hvM, hs00]; exact c1) (by rw [hvM, hs00]; exact hC) hTX
      linarith
    linarith

end OracleCount.HalfRisk

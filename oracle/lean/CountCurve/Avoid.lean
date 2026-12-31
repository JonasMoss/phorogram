import CountCurve.Leave
import CountCurve.LinDual

/-! # For n^(1/3) w up to 1/25 hindsight and the perfect correction leave bins unused -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

/-- The samples on which a fit with k w ≥ 1 - ρ comes within 1/(20 n w) of hindsight. -/
def topGood {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (d : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (ρ : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ k : Numbers w, 1-ρ ≤ k*w ∧ n*w*listLoss f d k X ≤ n*w*hindsight f d X + 1/20}

/-- The mean loss of hindsight is of order 1/(n w). -/
theorem hindsight_mean {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {w τ : ℕ → ℝ}
    {d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0)) (hd : ∀ n, Fits (w n) (τ n) (d n)) :
    ∀ᶠ n : ℕ in atTop, n*w n*∫ X, hindsight f (d n) X ∂sampleLaw f n ≤ packedLoss f c + 1 := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  obtain ⟨ρ, κ, hρ, hκ, T⟩ := top_mean h hne hc hw one_pos
  filter_upwards [T, width_window hc (show 0 < min (min ρ 1/2) w₀ by positivity) hw,
    hτ0.eventually (gt_mem_nhds hκ)] with n t1 hn t2
  obtain ⟨n2, hpos, hle, hone, -⟩ := hn
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  have w3 : w n ≤ ρ := by linarith [min_le_left ρ 1]
  have w4 : w n ≤ 1/2 := by linarith [min_le_right ρ 1]
  obtain ⟨R, Z, H'⟩ := hctl n n2 (w n) hpos w2 hone
  have g1 := Nat.floor_le (show 0 ≤ 1/w n by positivity)
  have g2 := Nat.lt_floor_add_one (1/w n)
  rw [le_div_iff₀ hpos] at g1
  rw [div_lt_iff₀ hpos] at g2
  have g3 : 0 < ⌊1/w n⌋₊ := Nat.floor_pos.2 (by rw [le_div_iff₀ hpos]; linarith)
  let k : Numbers (w n) := ⟨⌊1/w n⌋₊, g3, g1⟩
  obtain ⟨-, i2⟩ := H'.choice_int (K := fun _ => k) h.h1 hpos hC ha (hd n)
    (fun _ => MeasurableSet.const _) (hτ n)
  have t3 := (abs_le.mp (t1 _ _ (hd n) (hτ n) t2.le k (by
    change 1-ρ ≤ (⌊1/w n⌋₊:ℝ)*w n; linarith))).2
  have t4 := mul_le_mul_of_nonneg_left (integral_mono i2
    (H'.loss_int h.h1 hpos hC (hd n) k) fun X => hindsight_le X k) (show 0 ≤ n*w n by linarith)
  linarith

/-- **For n^(1/3) w up to 1/25 hindsight leaves bins unused.** Let f = 1/2 + x and n^(1/3) w → c
with 0 < c ≤ 1/25. Then for some ρ > 0, with probability tending to one, every fit with more than
(1-ρ)/w bins has loss larger than hindsight by at least 1/(20 n w). -/
theorem hindsight_leaves {c : ℝ} (hc : 0 < c) (hcc : c ≤ 1/25) {w τ : ℕ → ℝ}
    {d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0)) (hd : ∀ n, Fits (w n) (τ n) (d n)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (fun n => (sampleLaw lin n).real (topGood lin (d n) ρ)) atTop (𝓝 0) := by
  have h : FactorFour.Density lin := linear_density.1
  have hne : ∃ x ∈ Icc (0:ℝ) 1, lin x ≠ 1 := linear_density.2
  obtain ⟨ρ, hρ, -, T⟩ := top_loss h hne hc hw (show (0:ℝ) < 1/100 by norm_num)
  refine ⟨ρ, hρ, Metric.tendsto_atTop'.mpr fun η hη => ?_⟩
  let e := min (η/4) (1/100)
  have he : 0 < e := by positivity
  have he1 : e ≤ η/4 := min_le_left _ _
  have he2 : e ≤ 1/100 := min_le_right _ _
  obtain ⟨κ, hκ, T⟩ := T e he
  obtain ⟨D, S, κ', σ, hκ', hσ, hdual, hD⟩ := loss_dual h hne hc (ι := Unit) (fun _ => hw)
    (show (0:ℝ) < 1/360 by norm_num) he (L := 180) (by norm_num) (p₀ := 63) (by norm_num)
  have hx := lin_dual hc hcc he he2 hdual
  refine eventually_atTop.mp ?_ |>.imp fun N hN n hn => hN n hn.le
  filter_upwards [T, hD (), width_window hc (show 0 < min σ (1/360) by positivity) hw,
    hτ0.eventually (gt_mem_nhds hκ), hτ0.eventually (gt_mem_nhds hκ')] with n t1 t2 hn t3 t4
  obtain ⟨n2, hpos, hle, hone, -⟩ := hn
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  have := sampleLaw_prob h.h1 n
  have hs0 : 0 < n*w n := zero_lt_one.trans_le hone
  -- the number of bins of length about 180 w
  have g1 := Nat.floor_le (show 0 ≤ 1/180/w n by positivity)
  have g2 := Nat.lt_floor_add_one (1/180/w n)
  rw [le_div_iff₀ hpos] at g1
  rw [div_lt_iff₀ hpos] at g2
  have g3 : 0 < ⌊1/180/w n⌋₊ := Nat.floor_pos.2 (by rw [le_div_iff₀ hpos]; linarith)
  let k : Numbers (w n) := ⟨⌊1/180/w n⌋₊, g3, g1.trans (by norm_num)⟩
  have k1 : 1/360 ≤ k*w n := by change _ ≤ (⌊1/180/w n⌋₊:ℝ)*w n; linarith
  have k2 : |1/180 - k*w n| ≤ σ := by
    change |1/180 - (⌊1/180/w n⌋₊:ℝ)*w n| ≤ σ
    rw [abs_le]; constructor <;> linarith
  classical
  let g : Numbers (w n) → ℝ := fun j => if j = k then 1/180 else j*w n
  have b1 := t1 _ _ (hd n) (hτ n) t3.le
  have b2 := t2 _ _ (hd n) (hτ n) t4.le g fun j _ => by
    simp only [g]
    split_ifs with hj
    · rw [hj]; exact k2
    · rw [sub_self, abs_zero]; exact hσ.le
  have hsub : topGood lin (d n) ρ ⊆
      lossBad lin (d n) (fun _ => packedLoss lin c) (fun k => k*w n) (1-ρ) (1/100) ∪
      lossBad lin (d n) D g (1/360) e := by
    rintro X ⟨j, hj, hle⟩
    by_contra hno
    rw [mem_union, not_or] at hno
    have q1 : |n*w n*listLoss lin (d n) j X - packedLoss lin c| ≤ 1/100 := by
      by_contra hlt; exact hno.1 ⟨j, hj, not_le.mp hlt⟩
    have q2 : |n*w n*listLoss lin (d n) k X - D (g k)| ≤ e := by
      by_contra hlt; exact hno.2 ⟨k, k1, not_le.mp hlt⟩
    have eg : g k = 1/180 := by simp [g]
    rw [eg] at q2
    have q3 := mul_le_mul_of_nonneg_left (hindsight_le (f := lin) (c := d n) X k) hs0.le
    have q4 := packed_ge lin hc
    have q5 := (abs_le.mp q1).1
    have q6 := (abs_le.mp q2).2
    linarith
  have := (measureReal_mono (μ := sampleLaw lin n) hsub).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **A choice that matches hindsight leaves bins unused.** With f = 1/2 + x and n^(1/3) w → c,
0 < c ≤ 1/25, there is ρ > 0 such that the chosen number of bins is below (1-ρ)/w with probability
tending to one. -/
theorem match_leaves {c : ℝ} (hc : 0 < c) (hcc : c ≤ 1/25) {w τ : ℕ → ℝ}
    {d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0)) (hd : ∀ n, Fits (w n) (τ n) (d n)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ K : ∀ n, (Fin n → ℝ) → Numbers (w n),
      (∀ n k, MeasurableSet {X | K n X = k}) →
      Tendsto (fun n => (∫ X, listLoss lin (d n) (K n X) X ∂sampleLaw lin n) /
        ∫ X, hindsight lin (d n) X ∂sampleLaw lin n) atTop (𝓝 1) →
      Tendsto (fun n => (sampleLaw lin n).real {X | 1-ρ ≤ K n X*w n}) atTop (𝓝 0) := by
  have h : FactorFour.Density lin := linear_density.1
  have hne : ∃ x ∈ Icc (0:ℝ) 1, lin x ≠ 1 := linear_density.2
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  obtain ⟨ρ, hρ, hT⟩ := hindsight_leaves hc hcc hw hτ hτ0 hd
  let B := packedLoss lin c + 1
  have hB : 0 < B := by have := packed_ge lin hc; simp only [B]; linarith
  refine ⟨ρ, hρ, fun K hK hr => Metric.tendsto_atTop'.mpr fun η hη => ?_⟩
  refine eventually_atTop.mp ?_ |>.imp fun N hN n hn => hN n hn.le
  filter_upwards [hindsight_mean h hne hc hw hτ hτ0 hd, hT.eventually (gt_mem_nhds (half_pos hη)),
    hr.eventually (gt_mem_nhds (show 1 < 1+η/(50*B) by linarith [show 0 < η/(50*B) by positivity])),
    width_window hc hw₀ hw] with n h1 h2 h3 h4
  obtain ⟨n2, hpos, hle, hone, -⟩ := h4
  obtain ⟨R, Z, H'⟩ := hctl n n2 (w n) hpos hle hone
  have := sampleLaw_prob h.h1 n
  have hs0 : 0 < n*w n := zero_lt_one.trans_le hone
  obtain ⟨i1, i2⟩ := H'.choice_int h.h1 hpos hC ha (hd n) (hK n) (hτ n)
  have hH : 0 < ∫ X, hindsight lin (d n) X ∂sampleLaw lin n :=
    (mul_pos ha (pow_pos hpos 2)).trans_le
      (H'.hindsight_ge h.h1 hpos hC ha (hd n) (hK n) (hτ n)).1
  rw [div_lt_iff₀ hH] at h3
  let Y : (Fin n → ℝ) → ℝ := fun X =>
    n*w n*(listLoss lin (d n) (K n X) X - hindsight lin (d n) X)
  have hY : ∀ X, 0 ≤ Y X := fun X => mul_nonneg hs0.le (sub_nonneg.mpr (hindsight_le X _))
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all (sampleLaw lin n) hY)
    ((i1.sub i2).const_mul _) (1/20)
  have e : ∫ X, Y X ∂sampleLaw lin n = n*w n*(∫ X, listLoss lin (d n) (K n X) X ∂sampleLaw lin n)
      - n*w n*∫ X, hindsight lin (d n) X ∂sampleLaw lin n := by
    simp only [Y]
    rw [integral_const_mul, integral_sub i1 i2, mul_sub]
  have h5 := mul_le_mul_of_nonneg_left h3.le hs0.le
  have h6 : η/(50*B)*(n*w n*∫ X, hindsight lin (d n) X ∂sampleLaw lin n) ≤ η/50 := by
    refine (mul_le_mul_of_nonneg_left h1 (show 0 ≤ η/(50*B) by positivity)).trans (le_of_eq ?_)
    change η/(50*B)*B = _; field_simp
  have hsub : {X | 1-ρ ≤ K n X*w n} ⊆ topGood lin (d n) ρ ∪ {X | 1/20 ≤ Y X} := by
    intro X hX
    by_cases hq : 1/20 ≤ Y X
    · exact .inr hq
    · refine .inl ⟨K n X, hX, ?_⟩
      have := not_le.mp hq
      simp only [Y, mul_sub] at this
      linarith
  have h7 := (measureReal_mono (μ := sampleLaw lin n) hsub).trans (measureReal_union_le _ _)
  have h8 : 1/20*(sampleLaw lin n).real {X | 1/20 ≤ Y X} ≤ ∫ X, Y X ∂sampleLaw lin n := hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **The perfect correction does not take the largest number of bins**, for the widths
w = (n+1)^(-1/3)/25. All hypotheses hold together, for f = 1/2 + x. -/
theorem perfect_leaves : ∃ (ρ : ℝ) (d : ∀ n : ℕ, ∀ k : Numbers (1/25*cubeWidth n),
      (Fin n → ℝ) → Fin (k + 1) → ℝ) (K : ∀ n, (Fin n → ℝ) → Numbers (1/25*cubeWidth n)),
    0 < ρ ∧ (∀ n, Fits (1/25*cubeWidth n) (1/((n:ℝ)+1)) (d n)) ∧
    (∀ n, PerfectChoice (fun x => 1/2 + x) (d n) (K n)) ∧
    Tendsto (fun n => (sampleLaw (fun x => 1/2 + x) n).real {X | 1-ρ ≤ K n X*(1/25*cubeWidth n)})
      atTop (𝓝 0) := by
  let c : ℝ := 1/25
  have hc : 0 < c := by norm_num [c]
  have hc1 : c ≤ 1 := by norm_num [c]
  have hpos (n) : 0 < c*cubeWidth n := mul_pos hc (cubeWidth_pos n)
  have hle (n) : c*cubeWidth n ≤ 1 :=
    (mul_le_mul hc1 (cubeWidth_le n) (cubeWidth_pos n).le zero_le_one).trans_eq (one_mul 1)
  choose d K hd hK using fun n => exists_perfect (fun x => 1/2 + x) n (hpos n) (hle n)
    (τ := 1/((n:ℝ)+1)) (by positivity)
  have hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(c*cubeWidth n)) atTop (𝓝 c) := by
    have := cubeWidth_lim.const_mul c
    rw [mul_one] at this
    exact this.congr fun n => by ring
  have hτ0 : Tendsto (fun n : ℕ => n*(c*cubeWidth n)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    have := cubeWidth_tol.const_mul c
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hτ (n : ℕ) : 0 ≤ 1/((n:ℝ)+1) := by positivity
  obtain ⟨ρ, hρ, L⟩ := match_leaves hc le_rfl hw hτ hτ0 hd
  have hw0 : Tendsto (fun n => c*cubeWidth n) atTop (𝓝 0) := by
    have h1 : Tendsto cubeWidth atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h1.const_mul c
  exact ⟨ρ, d, K, hρ, hd, hK, L K (fun n => (hK n).meas) (perfect_matches linear_density.1
    linear_density.2 hpos hw0 (half_pos hc)
    ((hw.eventually (lt_mem_nhds (half_lt_self hc))).mono fun n hn => hn.le) hτ hτ0 hd hK)⟩

end OracleCount.CountCurve

import LossWeight.Upper

/-! # The lower bound for the mean of the priced weighted loss

The block comparison holds for every partition at the price t/w_J. Times w_J and summed, it bounds
the priced weighted loss from below, since v is nearly w_J on block J. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk SharpCount AlmostSure Budget

variable {v f g : ℝ → ℝ} {a b t : ℝ} {n N : ℕ}

theorem err_block (hv : Weight v a b) (hf : Continuous f) (X : Fin n → ℝ) {B : Bins}
    (hB : FreePartition B) {l r ε c : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (h : ∀ x ∈ Icc l r, c ≤ (1+ε) * v x) :
    c * ∫ x in l..r, (histogram X B x - f x)^2 ≤
      (1+ε) * ∫ x in l..r, v x * (histogram X B x - f x)^2 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hlr ((hist_err_int hf X hB hl hlr hr).const_mul c)
    ((errW_int hv hf X hB hl hlr hr).const_mul _) fun x hx => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)

/-- The comparison summed over all blocks, for every partition. -/
theorem compare_sumW (hv : Weight v a b) (ht : 0 ≤ t) (hD : Dens f g) {ς δ : ℝ}
    (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς)
    (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {T k : ℕ} (hN : 0 < N)
    (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (hk : 0 < k) {ω R : ℕ → ℝ} (hω : ∀ J < N, 0 ≤ ω J)
    (hR : ∀ J < N, 0 ≤ R J)
    (hb : ∀ J < N, BlockBounds f X N T k J (ω J) (R J)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x - y| ≤ 1/N → v x ≤ (1+ε) * v y)
    {B : Bins} (hB : FreePartition B) :
    blockSumW v f t X N (T*k) ≤ (1+5*ε) * (n * lossW v f X B) +
      b * (8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) + (∑ J ∈ Finset.range N, R J) +
        2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς)) +
      t*(B.card + 3*N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0:ℝ) < T := by linarith
  have hb0 := hv.b_pos
  have hw3 : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
    refine le_of_eq_of_le ?_ hTδ; field_simp
  have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hJ
  have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast hij
  have h1 := hδ N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by positivity, by
      have := hcell J hJ; rw [add_div] at this; linarith⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith
  have h2 := hδ N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                     rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
  simp only [sub_add_cancel] at h2
  have h3 : ∀ J ∈ Finset.range N, v ((J:ℝ)/N) * blockP (t / v ((J:ℝ)/N)) f X N (T*k) J ≤
      (1+5*ε) * (n * ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, v x * (histogram X B x - f x)^2) +
      b * (8*T/(ε*η^2)*ω J + R J +
        2*η*n/((N:ℝ)^2*T) * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) +
        9*n/((N:ℝ)*T)^2 * ((∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), g x ^ 2) +
          ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, g x ^ 2)) +
      t*((B.filter fun e => (J:ℝ)/N ≤ e.1 ∧ e.1 < ((J:ℝ)+1)/N).card + 3) := by
    intro J hJ
    have hJ' := Finset.mem_range.mp hJ
    set w := v ((J:ℝ)/N)
    have hp : 0 < w := hv.pos' _
    have k1 := mul_le_mul_of_nonneg_left (block_compareP (hv.div_nonneg ht ((J:ℝ)/N)) hD hn hX hB
      hT hk hJ' (hb J hJ') hε hε1 hη hkη) hp.le
    have s1 : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
    have k2 := err_block hv hD.cont X hB (c := w) (ε := ε) (by positivity : 0 ≤ (J:ℝ)/N) s1
      (hcell J hJ') fun x hx => by
        obtain ⟨m1, m2, m3⟩ := block_mem hN hJ' (x := x) (by push_cast; exact hx)
        exact hw _ m2 x m1 (by rwa [abs_sub_comm])
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ (1+3*ε)*n)
    set I := ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, v x * (histogram X B x - f x)^2
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall s1 fun x =>
      mul_nonneg (hv.pos' x).le (sq_nonneg _)
    have k4 : (1+3*ε)*(1+ε) ≤ 1+5*ε := by nlinarith
    have k5 := mul_le_mul_of_nonneg_right k4 (mul_nonneg n.cast_nonneg hI)
    have g0 {l r : ℝ} (h : l ≤ r) : 0 ≤ ∫ x in l..r, g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _
    have hu : 0 ≤ 3/((N:ℝ)*T) := by positivity
    have k6 : 0 ≤ 8*T/(ε*η^2)*ω J + R J +
        2*η*n/((N:ℝ)^2*T) * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) +
        9*n/((N:ℝ)*T)^2 * ((∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), g x ^ 2) +
          ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, g x ^ 2) := by
      have a1 := hω J hJ'
      have a2 := hR J hJ'
      have a3 := g0 s1
      have a4 := g0 (le_add_of_nonneg_right hu : (J:ℝ)/N ≤ _)
      have a5 := g0 (sub_le_self _ hu : ((J:ℝ)+1)/N - 3/((N:ℝ)*T) ≤ ((J:ℝ)+1)/N)
      positivity
    have k7 := mul_le_mul_of_nonneg_right (hv.le ((J:ℝ)/N)) k6
    have k8 (c : ℝ) : w * (t/w*c) = t*c := by field_simp
    rw [mul_add, k8] at k1
    linarith
  have h4 := sum_blocks hN (errW_int hv hD.cont X hB le_rfl zero_le_one le_rfl)
  have h5 := sum_blocks hN (hD.sq 0 1)
  have hstarts : (∑ J ∈ Finset.range N, ((B.filter fun e => (J:ℝ)/N ≤ e.1 ∧
      e.1 < ((J:ℝ)+1)/N).card : ℝ)) ≤ B.card := by
    have h := Threshold.sum_starts (z := fun J : ℕ => (J:ℝ)/N)
      (fun i j hij => by dsimp only; gcongr) N B
    push_cast at h
    exact_mod_cast h
  have hθs := mul_le_mul_of_nonneg_left hstarts ht
  have h3 := Finset.sum_le_sum h3
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h4, h5, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h3
  refine h3.trans ?_
  have h6 : 0 ≤ b * (9*(n:ℝ)/((N:ℝ)*T)^2) := by positivity
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h6
  change _ ≤ (1+5*ε) * (n * ∫ x in (0:ℝ)..1, v x * (histogram X B x - f x)^2) + _ + _
  linarith

/-- The lower bound with a factor close to one. -/
theorem pricedW_lower_factor (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) {ε ς : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, priceW v f t - (22*b+1)*ς ≤
      (1+5*ε) * ((∫ X, pricedW v f t X ∂sampleLaw f n) / (n:ℝ)^(1/3:ℝ)) := by
  have hD := h.dens
  set F := ext f
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  have hb0 := hv.b_pos
  obtain ⟨M, hM, he⟩ := block_errors
  obtain ⟨δ, hδ, hw⟩ := windows_small hD hς
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2) (M := M) hγ hε hς
      (lt_min hδ (show 0 < ς/(t+1) by positivity))
  have e4 : t*3/T ≤ ς := by
    have h1 : 3/(T:ℝ) ≤ ς/(t+1) := hTδ.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 ht
    have h3 : t*(ς/(t+1)) ≤ ς := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    rw [mul_div_assoc]; exact h2.trans h3
  replace hTδ := hTδ.trans (min_le_left _ _)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  obtain ⟨ρ, hρ, hnear⟩ := hv.near hε
  have := hD.prob
  have hlim := ((sumW_tendsto hv ht hD hT0 hk).sub ((blocks_ratio T).const_mul (t*3))).sub
    ((errors_tendsto hT0 (8*T/(ε*η^2)) (√(M*T*k))
    ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)).const_mul b)
  have hlt : priceW v f t - (22*b+1)*ς <
      (∫ x in (0:ℝ)..1, v x * priceRisk (t / v x) |g x| (F x) (1/k) (T*k)) / T - t*3*(1/T) -
        b * (8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) := by
    have h1 := mesh_geW hv hD ht hT0 hk
    rw [show (∫ x in (0:ℝ)..1, dW v F g t x) = priceW v f t from priceW_int v f t] at h1
    have h2 : 8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T =
        8/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, g x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3, mul_one_div]
    have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2)
      (add_le_add_left e3 (18*ς))) hb0.le
    have h5 : 0 < b*ς := by positivity
    linarith
  filter_upwards [hlim.eventually_const_lt hlt, he F g hD T k hT hk, blocks_tendsto hT0 hρ,
    eventually_gt_atTop 0] with n h1 h2 h3 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN := blocks_pos hT0 hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have hs : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  set N := blocks T n
  choose! ω R hω hR hωi hRi hb hωe hRe using h2
  rw [h.law_ext] at hωi hRi hb hωe hRe
  set P := iidLaw (densLaw f) n with hP
  have hprob : IsProbabilityMeasure (densLaw f) := h.prob
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hRi' : Integrable (fun X => ∑ J ∈ Finset.range N, R J X) P :=
    integrable_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)
  have hb' : ∀ᵐ X ∂P, ∀ J < N, BlockBounds F X N T k J (ω J X) (R J X) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  obtain ⟨i1, i2⟩ := integral_blockSumW (N := N) hv ht hD hn hm
  rw [h.law_ext] at i1 i2
  have hreg := hD.reg n
  rw [h.law_ext] at hreg
  let c := b*(2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς)) +
    t*(3*N)
  have hpt : ∀ᵐ X ∂P, blockSumW v F t X N (T*k) ≤
      (1+5*ε) * pricedW v f t X + b * (8*T/(ε*η^2)) * (∑ J ∈ Finset.range N, ω J X) +
        b * (∑ J ∈ Finset.range N, R J X) + c := by
    filter_upwards [hb', hreg] with X hX hr
    have hp : 0 < 1+5*ε := by positivity
    have h2 : (blockSumW v F t X N (T*k) - (b * (8*T/(ε*η^2)) * (∑ J ∈ Finset.range N, ω J X) +
        b * (∑ J ∈ Finset.range N, R J X) + c)) / (1+5*ε) ≤ pricedW v F t X := by
      refine le_ciInf fun B => ?_
      rw [div_le_iff₀ hp]
      have h4 := compare_sumW hv ht hD hw hn (fun i => (hr.mem i).1.le) hN hT hTδ hk
        (fun J hJ => hω J hJ X) (fun J hJ => hR J hJ X) hX hε hε1 hη hη1 hkη
        (fun x hx y hy hxy => hnear x hx y hy (hxy.trans h3)) B.property
      have h5 : 0 ≤ 5*ε*(t*B.1.card) := by positivity
      simp only [c]
      linarith
    rw [div_le_iff₀ hp, pricedW_ext] at h2
    linarith
  have hA := (integrable_pricedW hv h ht hn).const_mul (1+5*ε)
  have hB := hωi'.const_mul (b * (8*T/(ε*η^2)))
  have hC := hRi'.const_mul b
  have h6 := integral_mono_ae i1 (((hA.add hB).add hC).add (integrable_const c)) hpt
  rw [i2, integral_add' ((hA.add hB).add hC) (integrable_const c),
    integral_add' (hA.add hB) hC, integral_add' hA hB,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
    integral_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)] at h6
  have h7 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h8 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hRe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h7 h8
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ b * (8*(T:ℝ)/(ε*η^2)) by positivity)
  have h10 := mul_le_mul_of_nonneg_left h8 hb0.le
  refine h1.le.trans ?_
  rw [← mul_div_assoc (t*3), ← mul_div_assoc b, ← sub_div, ← sub_div, ← mul_div_assoc (1+5*ε)]
  refine div_le_div_of_nonneg_right ?_ hs.le
  have h11 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(N:ℝ)^2 =
      2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((N:ℝ)*T)^2 * (2*ς) := by field_simp; ring
  rw [h11]
  simp only [c] at h6
  linarith

/-- **The lower bound** for the mean. -/
theorem pricedW_lower (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, priceW v f t - ε ≤
      (∫ X, pricedW v f t X ∂sampleLaw f n) / (n:ℝ)^(1/3:ℝ) := by
  have hb0 := hv.b_pos
  set Λ := priceW v f t
  have hΛ : 0 ≤ Λ := priceW_nonneg hv h ht
  let e := min (1/3) (ε/(10*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 10*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(10*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [pricedW_lower_factor hv h ht he (min_le_left _ _)
    (show 0 < ε/(2*(22*b+1)) by positivity)] with n h1
  rw [show (22*b+1)*(ε/(2*(22*b+1))) = ε/2 by field_simp] at h1
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

/-- The limit of the means. -/
theorem pricedW_mean (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (∫ X, pricedW v f t X ∂sampleLaw f n) / (n:ℝ)^(1/3:ℝ)) atTop
      (𝓝 (priceW v f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [pricedW_upper hv h ht (half_pos hε), pricedW_lower hv h ht (half_pos hε)]
    with n h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OracleCount.LossWeight

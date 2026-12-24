module

public import LineThreshold.Ends
public import LineThreshold.Few
public import HalfRisk.Middle

/-! # More than any multiple of n^{1/3} bins is enough

The middle chain of `LineRisk` has its knots on a grid with a mesh that is a little smaller than
n^{-1/3}, so it has o(K_n) bins. Together with the fixed bins at the ends this gives a fit with at
most K_n bins and nearly the sharp risk. The least loss is close to the same number in probability,
so Markov's inequality gives the claim. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineThreshold
open LineRisk HalfRisk SharpRisk
variable {p f : ℝ → ℝ} {D : Set ℝ} {a b : ℝ}

/-! ### The middle -/

/-- Chains with knots on the grid of mesh d_n, from about a to about b, have nearly the sharp risk
if the mesh is o(n^{-1/3}). -/
def Mid (p : ℝ → ℝ) (a b : ℝ) : Prop := ∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) → (∀ᶠ n in atTop, 0 < d n) →
  Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
  ∀ᶠ n : ℕ in atTop, ∃ (U : (Fin n → ℝ) → ℝ) (l r : ℝ), Integrable U (sampleLaw n (tailLaw p)) ∧
    (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw p) ≤ sharpC * (∫ x in a..b, rate p x) + δ ∧
    |l-a| ≤ η ∧ |r-b| ≤ η ∧ ∀ᵐ X ∂sampleLaw n (tailLaw p), l ≤ r ∧
      ∃ C, Patch (fun x => ∃ k : ℤ, x = d n * k) l r C ∧ lossOf p X C ≤ U X

/-- A chain on a grid has few bins. -/
theorem grid_card {d l r : ℝ} (hd : 0 < d) (hlr : l ≤ r) {C : Bins}
    (hC : Patch (fun x => ∃ k : ℤ, x = d * k) l r C) : (C.card:ℝ) ≤ (r-l)/d + 1 := by
  have h1 : C.card ≤ (Finset.Icc ⌈l/d⌉ ⌊r/d⌋).card := by
    refine Finset.card_le_card_of_injOn (fun e => ⌊e.1/d⌋) (fun e he => ?_) fun e he g hg h => ?_
    · obtain ⟨h1, h2, h3⟩ := hC.proper e he
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
      · obtain ⟨k, hk⟩ := (hC.knots e he).1
        beta_reduce
        rw [hk, mul_div_cancel_left₀ _ hd.ne', Int.floor_intCast, Int.ceil_le, div_le_iff₀ hd]
        linarith
      · exact Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hd.le)
    · obtain ⟨k, hk⟩ := (hC.knots e he).1
      obtain ⟨m, hm⟩ := (hC.knots g hg).1
      simp only [hk, hm, mul_div_cancel_left₀ _ hd.ne', Int.floor_intCast] at h
      have h0 : e.1 = g.1 := by rw [hk, hm, h]
      have h1 := (hC.proper e he).2.1
      have h2 := (hC.proper g hg).2.1
      rcases hC.sep e he g hg with h3 | h3 | h3
      · exact h3
      · linarith
      · linarith
  rw [Int.card_Icc] at h1
  have h2 : l/d ≤ r/d := div_le_div_of_nonneg_right hlr hd.le
  have h3 : (C.card:ℝ) ≤ max ((⌊r/d⌋:ℝ) + 1 - ⌈l/d⌉) 0 := by
    have : ((C.card:ℤ):ℝ) ≤ ((max (⌊r/d⌋ + 1 - ⌈l/d⌉) 0 : ℤ):ℝ) := by
      exact_mod_cast (Nat.cast_le (α := ℤ).mpr h1).trans (Int.toNat_eq_max _).le
    push_cast at this
    exact this
  refine h3.trans (max_le ?_ (by rw [sub_div]; linarith))
  rw [sub_div]
  linarith [Int.floor_le (r/d), Int.le_ceil (l/d)]

/-- The middle chains of `LineRisk` and `HalfRisk` for the grid. -/
theorem mid_of (hp : SquareDensity p) (hab : a < b)
    (H : ∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) → Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) →
      ∀ δ : ℝ, 0 < δ → ∃ q : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ,
        Integrable U (sampleLaw n (tailLaw p)) ∧
        (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw p) ≤
          sharpC * (∫ x in a..b, rate p x) + δ ∧
        ∀ᵐ X ∂sampleLaw n (tailLaw p), ∀ (S : Set ℝ) (ρ : ℝ → ℝ),
          Down S ρ (d n) (a-(b-a)/2) (2*(b-a)) → ∀ l r,
          l = ρ (a-(b-a)/2+2*(b-a)*((midL (blocks q n):ℝ)/blocks q n)) →
          r = ρ (a-(b-a)/2+2*(b-a)*((midR (blocks q n):ℝ)/blocks q n)) →
          l ≤ r ∧ ∀ c, (∀ C, Patch (· ∈ S) l r C → c ≤ lossOf p X C) → c ≤ U X) : Mid p a b := by
  intro d h0 hdpos hd δ hδ η hη
  have := hp.prob
  obtain ⟨q, hq, h1⟩ := H d h0 hd (δ/2) (half_pos hδ)
  have hW : 0 < 2*(b-a) := by linarith
  have hN : Tendsto (fun n : ℕ => 2*(b-a)/(blocks q n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (blocks_atTop hq))
  filter_upwards [h1, hdpos, hd.eventually_le_const (half_pos hη), eventually_ge_atTop 1,
    hN.eventually_le_const (half_pos hη), (blocks_atTop hq).eventually_ge_atTop 1,
    (tail_const hδ).2]
    with n ⟨U, hUi, hUe, hU⟩ hd0 hdη hn hNη hN1 h66
  have : IsProbabilityMeasure (sampleLaw n (tailLaw p)) := by unfold sampleLaw; infer_instance
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hdη : d n ≤ η/2 :=
    (le_mul_of_one_le_right hd0.le (Real.one_le_rpow hn' (by norm_num))).trans hdη
  let ρ (x : ℝ) : ℝ := d n * ⌊x/d n⌋
  have hρ (x : ℝ) : ρ x ≤ x ∧ x - ρ x ≤ d n := by
    have h2 := Int.floor_le (x/d n)
    have h3 := Int.lt_floor_add_one (x/d n)
    rw [le_div_iff₀ hd0] at h2
    rw [div_lt_iff₀ hd0] at h3
    simp only [ρ]
    constructor <;> linarith
  set S : Set ℝ := {x | ∃ k : ℤ, x = d n * k}
  have hDown : Down S ρ (d n) (a-(b-a)/2) (2*(b-a)) := fun y _ => ⟨⟨_, rfl⟩, (hρ _).1, (hρ _).2⟩
  have hL := midL_mem (N := blocks q n) (by omega)
  have hR := midR_mem (N := blocks q n) (by omega)
  have hNe : 2*(b-a)*(1/(blocks q n:ℝ)) ≤ η/2 := by rw [mul_one_div]; exact hNη
  refine ⟨fun X => U X + 66/n, _, _, hUi.add (integrable_const _), ?_, ?_, ?_,
    hU.mono fun X hX => ⟨(hX S ρ hDown _ _ rfl rfl).1, ?_⟩⟩
  · rw [integral_add hUi (integrable_const _), integral_const, probReal_univ, one_smul, mul_add]
    linarith
  · set z := (midL (blocks q n):ℝ)/blocks q n
    have h2 := mul_le_mul_of_nonneg_left hL.1 hW.le
    have h3 := mul_le_mul_of_nonneg_left hL.2 hW.le
    obtain ⟨h4, h5⟩ := hρ (a-(b-a)/2+2*(b-a)*z)
    rw [abs_le]; constructor <;> linarith
  · set z := (midR (blocks q n):ℝ)/blocks q n
    have h2 := mul_le_mul_of_nonneg_left hR.1 hW.le
    have h3 := mul_le_mul_of_nonneg_left hR.2 hW.le
    obtain ⟨h4, h5⟩ := hρ (a-(b-a)/2+2*(b-a)*z)
    rw [abs_le]; constructor <;> linarith
  · by_contra! h2
    have h3 := (hX S ρ hDown _ _ rfl rfl).2 (U X + 66/n) fun C hC => (h2 C hC).le
    have : (0:ℝ) < 66/n := by positivity
    linarith

theorem line_mid (h : LineH1 f) (hab : a < b) : Mid f a b := by
  refine mid_of h.density hab fun d h0 hd δ hδ => ?_
  have hW : 0 < 2*(b-a) := by linarith
  obtain ⟨φ, γ, hD, hφ, hγ⟩ := exists_embed h (a-(b-a)/2) hW
  have hconst := mid_const h hW hφ hγ
  rw [show a-(b-a)/2+2*(b-a)*(1/4) = a by ring, show a-(b-a)/2+2*(b-a)*(3/4) = b by ring] at hconst
  obtain ⟨q, hq, h1⟩ := middle_limit h hD hW hφ h0 hd (show 0 < 2*(b-a)*δ by positivity)
  refine ⟨q, hq, h1.mono fun n ⟨U, h2, h3, h4⟩ => ⟨U, h2, ?_, ?_⟩⟩
  · rw [hconst] at h3
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) hW
    simp only [rate]; ring
  · filter_upwards [h4] with X hX S ρ hρ l r hl hr
    obtain ⟨h5, C, hC, h6⟩ := hX S ρ hρ
    rw [← hl, ← hr] at h5 hC
    exact ⟨h5, fun c hc => (hc C hC).trans h6⟩

theorem half_mid (h : HalfH1 f) (ha : 0 < a) (hab : a < b) : Mid (cut f) a b := by
  refine mid_of h.density hab fun d h0 hd δ hδ => ?_
  have h1 := half_middle h ha hab h0 hd hδ
  rwa [intervalIntegral.integral_congr_ae ((cut_rate f).mono fun x hx _ => hx)] at h1

/-! ### All parts together -/

/-- What the upper bound needs: a window with good chains, and few cheap bins at both ends. -/
def Splits (D : Set ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a b, a < b ∧ Mid p a b ∧ EndL D p δ a ∧ EndR D p δ b

/-- The mesh for K_n bins on an interval of length c. -/
def mesh (c : ℝ) (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  c / ((n:ℝ)^(1/3:ℝ) * √(max ((K n:ℝ)/(n:ℝ)^(1/3:ℝ)) 1))

/-- **A fit with at most K_n bins** and nearly the sharp risk. -/
theorem Setting.few_upper (h : Setting D p) (hs : Splits D p) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw n (tailLaw p)) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw p) ≤ sharpC * (∫ x, rate p x) + δ ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw p), ∃ B, LineFit X B ∧ KnotsIn D B ∧ B.card ≤ K n ∧
        lineLoss p X B ≤ U X := by
  obtain ⟨a, b, hab, hmid, ⟨ηL, hηL, AL, hL⟩, ⟨ηR, hηR, AR, hR⟩⟩ := hs (δ/3) (by positivity)
  have hc : 0 < b-a+2 := by linarith
  have ht0 (n : ℕ) : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have hd0 (n : ℕ) : 0 ≤ mesh (b-a+2) K n := div_nonneg hc.le (by positivity)
  have hdp : ∀ᶠ n : ℕ in atTop, 0 < mesh (b-a+2) K n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    exact div_pos hc (by positivity)
  have hdl : Tendsto (fun n : ℕ => mesh (b-a+2) K n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (b-a+2)/√(max ((K n:ℝ)/(n:ℝ)^(1/3:ℝ)) 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_mono (fun n => le_max_left _ _) hK))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have : (n:ℝ)^(1/3:ℝ) ≠ 0 := by positivity
    rw [mesh]; field_simp
  have hη : 0 < min 1 (min ηL ηR) := lt_min one_pos (lt_min hηL hηR)
  have hrate : ∫ x in a..b, rate p x ≤ ∫ x, rate p x :=
    interval_le_integral h.rate_int (rate_nonneg h) hab.le
  filter_upwards [hmid _ hd0 hdp hdl (δ/3) (by positivity) _ hη, hL, hR, hdp,
    eventually_ge_atTop 1, hK.eventually_ge_atTop ((|AL|+|AR|+2)^2)]
    with n ⟨U, l, r, hUi, hUe, hl, hr, hU⟩ hL hR hd hn hKn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl1 := hl.trans (min_le_left _ _)
  have hr1 := hr.trans (min_le_left _ _)
  obtain ⟨V, hVi, hVe, hV⟩ := hL l (hl.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨V', hVi', hVe', hV'⟩ := hR r (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hVU : Integrable (fun X => V X + U X) (sampleLaw n (tailLaw p)) := hVi.add hUi
  refine ⟨fun X => V X + U X + V' X, hVU.add hVi', ?_, ?_⟩
  · rw [integral_add hVU hVi', integral_add hVi hUi, mul_add, mul_add]
    have := mul_le_mul_of_nonneg_left hrate sharpC_pos.le
    linarith
  filter_upwards [hU, hV, hV'] with X ⟨hlr, C, hC, hCl⟩ ⟨T, C₁, hTD, hT, hC₁, hX₁, hc₁, hl₁⟩
    ⟨T', C₂, hT', hC₂, hX₂, hc₂, hl₂⟩
  have hCD : Patch (· ∈ D) l r C := ⟨hC.proper, fun e he => by
    obtain ⟨h1, h2, h3⟩ := hC.proper e he
    exact ⟨h.up T hTD _ (hT.trans h1), h.up T hTD _ (hT.trans (h1.trans h2.le))⟩, hC.sep, hC.covers⟩
  have h1 := hC₁.append hCD hT hlr
  have h2 := h1.append hC₂ (hT.trans hlr) hT'
  have hTT : T ≤ T' := (hT.trans hlr).trans hT'
  obtain ⟨g1, g2, g3⟩ := patch_fit h.density.integrable h.density.sq h2 hTT fun i => ⟨hX₁ i, hX₂ i⟩
  refine ⟨_, g1, g2, ?_, ?_⟩
  · have ht1 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hn' (by norm_num)
    have h3 := grid_card hd hlr hC
    set t := (n:ℝ)^(1/3:ℝ) with ht
    set κ := (K n:ℝ)/t with hκ
    have hK' : (K n:ℝ) = κ*t := by rw [hκ]; field_simp
    have hA : 0 ≤ |AL|+|AR| := by positivity
    have hκ1 : 1 ≤ κ := le_trans (by nlinarith) hKn
    have h4 : (r-l)/mesh (b-a+2) K n ≤ t*√κ := by
      rw [mesh, ← ht, ← hκ, max_eq_left hκ1, div_div_eq_mul_div, div_le_iff₀ hc, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [(abs_le.mp hl1).1, (abs_le.mp hr1).2]
    have h5 : ((C₁ ∪ C ∪ C₂).card:ℝ) ≤ C₁.card + C.card + C₂.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h6 : |AL|+|AR|+2 ≤ √κ := Real.le_sqrt_of_sq_le hKn
    have h7 : √κ*√κ = κ := Real.mul_self_sqrt (by linarith)
    have h8 : |AL|+|AR|+1+√κ ≤ κ := by nlinarith
    have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ t by linarith)
    have h10 := mul_le_mul_of_nonneg_right (le_abs_self AL) (show 0 ≤ t by linarith)
    have h11 := mul_le_mul_of_nonneg_right (le_abs_self AR) (show 0 ≤ t by linarith)
    have h12 : ((C₁ ∪ C ∪ C₂).card:ℝ) ≤ K n := by rw [hK']; linarith
    exact_mod_cast h12
  · rw [g3, h1.lossOf_append hC₂, hC₁.lossOf_append hCD]
    have hsq := h.density.sq
    have h3 : (∫ x in Iic T, p x ^ 2) + (∫ x in T..T', p x ^ 2) + ∫ x in Ioi T', p x ^ 2 =
        ∫ x, p x ^ 2 := by
      rw [intervalIntegral.integral_of_le hTT, ← setIntegral_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hsq.integrableOn hsq.integrableOn, Iic_union_Ioc_eq_Iic hTT]
      exact intervalIntegral.integral_Iic_add_Ioi hsq.integrableOn hsq.integrableOn
    linarith

/-- **More than any multiple of n^{1/3} bins is enough.** -/
theorem Setting.enough (h : Setting D p) (hs : Splits D p) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Likely (tailLaw p) fun n X => ∃ B, LineFit X B ∧ KnotsIn D B ∧ B.card ≤ K n ∧
      lineLoss p X B ≤ (1+δ) * lineKnotLoss p X D := by
  have := h.density.prob
  have hL := h.rate_pos
  set L := sharpC * ∫ x, rate p x with hLd
  have hz : 0 < δ*(L/2) := by positivity
  have h1 : Likely (tailLaw p) fun n X => ∃ B, LineFit X B ∧ KnotsIn D B ∧ B.card ≤ K n ∧
      (n:ℝ)^(2/3:ℝ) * lineLoss p X B ≤ (n:ℝ)^(2/3:ℝ) * lineKnotLoss p X D + δ*(L/2) := by
    refine likely_of_mean fun ε hε => ?_
    have hε' : 0 < ε*(δ*(L/2))/2 := by positivity
    filter_upwards [h.few_upper hs hK hε', h.best_int,
      h.best_lim.eventually_const_le (sub_lt_self _ hε')] with n ⟨U, hUi, hUe, hU⟩ hi h2
    refine ⟨fun X => ((n:ℝ)^(2/3:ℝ) * U X - (n:ℝ)^(2/3:ℝ) * lineKnotLoss p X D)/(δ*(L/2)),
      ((hUi.const_mul _).sub (hi.const_mul _)).div_const _, ?_, hU.mono fun X hX => ?_⟩
    · rw [integral_div, integral_sub (hUi.const_mul _) (hi.const_mul _), integral_const_mul,
        integral_const_mul, div_le_iff₀ hz]
      linarith
    · obtain ⟨B, hB, hBD, hBK, hBU⟩ := hX
      have h3 : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by positivity
      have h4 := mul_le_mul_of_nonneg_left (lineKnotLoss_le p hB hBD) h3
      have h5 := mul_le_mul_of_nonneg_left hBU h3
      refine ⟨div_nonneg (by linarith) hz.le, fun h6 => ⟨B, hB, hBD, hBK, ?_⟩⟩
      rw [div_lt_one hz] at h6
      linarith
  refine (h1.and (h.best_lower (half_pos hL))).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨⟨B, hB, hBD, hBK, h2⟩, h3⟩
  refine ⟨B, hB, hBD, hBK, ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [scale_mul hn] at h3
  have h4 := le_of_mul_le_mul_right h3 (show 0 < (n:ℝ)^(1/3:ℝ) by positivity)
  refine le_of_mul_le_mul_left ?_ (show 0 < (n:ℝ)^(2/3:ℝ) by positivity)
  nlinarith

/-- **The threshold**, for both cases. -/
theorem Setting.threshold (h : Setting D p) (hs : Splits D p) (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → Likely (tailLaw p) fun n X => ∃ B, LineFit X B ∧ KnotsIn D B ∧
      B.card ≤ K n ∧ lineLoss p X B ≤ (1+δ) * lineKnotLoss p X D) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
  refine ⟨fun H => tendsto_atTop.mpr fun l => ?_, fun hK δ hδ => h.enough hs hK hδ⟩
  have := h.density.prob
  have hL := h.rate_pos
  obtain ⟨η, hη, h1⟩ := h.not_enough l
  filter_upwards [((H (η/2) (half_pos hη)).and (h1.and (h.best_lower (half_pos hL)))).exists_mem,
    eventually_gt_atTop 0] with n ⟨X, ⟨B, hB, _, hBK, h2⟩, h3, h4⟩ hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [le_div_iff₀ ht]
  by_contra! hlt
  have h5 := h3 B hB ((Nat.cast_le.mpr hBK).trans hlt.le)
  have h6 : 0 < lineKnotLoss p X D :=
    pos_of_mul_pos_right ((mul_pos (by linarith) ht).trans_le h4) hn'.le
  nlinarith

end OracleCount.LineThreshold

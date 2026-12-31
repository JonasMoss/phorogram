import Greedy.NoiseEvents

/-!
# Most blocks of a sample are good

`nice_prob` puts together the coupling of the counts with Brownian motion and the bounds for one
block. Lengths are counted in steps of 1/n. With r = n^(1/6), a window has r steps, a cell r^4/M and a
block Λ r^4, so a block has length Λ n^(-1/3).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace GrownNoise
open OracleCount

/-- Steps in a cell. -/
def cellSteps (r M : ℝ) : ℕ := ⌈r^4/M⌉₊
/-- Steps in a block. -/
def blockSteps (r Λ : ℝ) : ℕ := ⌈Λ*r^4⌉₊

/-- The windows are full, and at most a share η of the blocks is bad. -/
def Nice (n : ℕ) (r M Λ : ℝ) (K : ℕ) (ε a₀ C η : ℝ) (τ : ℕ → ℝ) : Prop :=
  Full n ⌈r⌉₊ τ ∧ ∀ F ⊆ Finset.range (n / blockSteps r Λ + 1),
    (∀ j ∈ F, BadBlock n (cellSteps r M) (blockSteps r Λ) K ε a₀ C M τ j) →
      (F.card:ℝ) ≤ η * (n / blockSteps r Λ + 1 : ℕ)

theorem BadCell.mono {n s N j₀ J k : ℕ} {a a' b θ c : ℝ} {τ : ℕ → ℝ} (ha : a ≤ a')
    (h : BadCell n s N j₀ J a b θ c τ k) : BadCell n s N j₀ J a' b θ c τ k := by
  refine ⟨h.1, h.2.1, h.2.2.imp_right ?_⟩
  rintro ⟨σ, hσ, h1, h2, h3⟩
  exact ⟨σ, hσ, fun j j1 j2 => (h1 j j1 j2).trans (by linarith),
    fun j j1 j2 => (h2 j j1 j2).trans (by linarith), h3⟩

/-- One block of a Brownian path is rarely bad. -/
theorem block_prob {K : ℕ} (hK : 0 < K) {ε a₀ C p : ℝ} (hε : 0 < ε) (ha : 0 ≤ a₀) (hC : 0 ≤ C)
    (hp : 0 < p) : ∃ L Λ₀ : ℝ, 1 ≤ L ∧ 1 ≤ Λ₀ ∧ ∀ (n s g : ℕ) (M Λ r : ℝ), 0 < n → 1 ≤ r → r^6 = n →
      L ≤ Real.log M → 0 < M → Λ₀ ≤ Λ → Λ ≤ Real.log M → r^4/M ≤ s → 0 < s → Λ*r^4 ≤ g →
      (g:ℝ) ≤ 2*Λ*r^4 → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ},
      IsPreBrownianReal X P → ∀ j : ℕ, P.real {ω | (∃ i < n, Swing n g K ε (walk X ω) i j) ∨
        ∃ k : ℕ, |(k:ℝ)*s - j*g| ≤ K*g ∧ BadCell n s (steps M) (first M) (blocks M)
          (a₀*√(Real.log M)) (3*√(Real.log M)) (slope M) (calm C M) (walk X ω) k} ≤ p := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨L, hL⟩ := cell_prob ha hC (show 0 < p/(10*K) by positivity)
  set Q := max 1 (16/p)
  have hQ : 8 * Real.exp (-Q) ≤ p/2 := by
    have h1 := Real.add_one_le_exp Q
    have h2 : 16/p ≤ Q := le_max_right _ _
    rw [div_le_iff₀ hp] at h2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  refine ⟨max L 1, max 1 (4*K*Q/ε^2), le_max_right _ _, le_max_left _ _,
    fun n s g M Λ r hn hr hrn hM hM0 hΛ hΛM hs hs0 hg hg2 Ω _ P X h j => ?_⟩
  simp only [max_le_iff] at hM hΛ
  have hprob := h.isGaussianProcess.isProbabilityMeasure
  obtain ⟨m1, m2⟩ := hM
  obtain ⟨l1, l2⟩ := hΛ
  have hr0 : 0 < r := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hs' : (0:ℝ) < s := by exact_mod_cast hs0
  have hg' : (0:ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have hg0 : 0 < g := by exact_mod_cast hg'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set l := Real.log M
  have hl0 : 0 < l := by linarith
  have hM1 : 1 ≤ M := by
    rw [← Real.exp_log hM0]; exact Real.one_le_exp hl0.le
  have hq : Q ≤ ε^2*g^3/(4*K*n^2) := by
    rw [div_le_iff₀ (by positivity)] at l2
    rw [le_div_iff₀ (by positivity)]
    have e1 : (Λ*r^4)^3 ≤ (g:ℝ)^3 := by gcongr
    have e2 : (Λ*r^4)^3 = Λ^3 * n^2 := by rw [← hrn]; ring
    rw [e2] at e1
    have e3 : Λ ≤ Λ^3 := le_self_pow₀ l1 (by norm_num)
    calc Q*(4*K*n^2) = (4*K*Q)*n^2 := by ring
      _ ≤ (Λ*ε^2)*n^2 := by gcongr
      _ ≤ (Λ^3*ε^2)*n^2 := by gcongr
      _ = ε^2*(Λ^3*n^2) := by ring
      _ ≤ _ := by gcongr
  have s1 : P.real {ω | ∃ i < n, Swing n g K ε (walk X ω) i j} ≤ p/2 := by
    refine (swings_prob h hn hg0 hK hε ((le_max_left _ _).trans hq) j).trans (le_trans ?_ hQ)
    gcongr
  set lo := ⌈((j:ℝ)-K)*g/s⌉₊
  set hi := ⌊((j:ℝ)+K)*g/s⌋₊
  have s2 : P.real {ω | ∃ k : ℕ, |(k:ℝ)*s - j*g| ≤ K*g ∧ BadCell n s (steps M) (first M) (blocks M)
      (a₀*√l) (3*√l) (slope M) (calm C M) (walk X ω) k} ≤ p/2 := by
    have hsub : {ω | ∃ k : ℕ, |(k:ℝ)*s - j*g| ≤ K*g ∧ BadCell n s (steps M) (first M) (blocks M)
        (a₀*√l) (3*√l) (slope M) (calm C M) (walk X ω) k} ⊆ ⋃ k ∈ Finset.Icc lo hi,
        {ω | BadCell n s (steps M) (first M) (blocks M) (a₀*√l) (3*√l) (slope M) (calm C M)
          (walk X ω) k} := by
      rintro ω ⟨k, hk, hb⟩
      rw [abs_le] at hk
      simp only [mem_iUnion, Finset.mem_Icc]
      refine ⟨k, ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩, hb⟩
      · rw [div_le_iff₀ hs']; linarith [hk.1]
      · rw [le_div_iff₀ hs']; linarith [hk.2]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun k _ => hL M m1 hM0 h n s k hs0).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hcard : ((hi + 1 - lo : ℕ):ℝ) ≤ 5*K*(M*l) := by
      have hgs : (g:ℝ)/s ≤ 2*Λ*M := by
        rw [div_le_iff₀ hs']
        rw [div_le_iff₀ hM0] at hs
        calc (g:ℝ) ≤ 2*Λ*r^4 := hg2
          _ ≤ 2*Λ*(s*M) := by gcongr
          _ = _ := by ring
      have hMl : 1 ≤ M*l := one_le_mul_of_one_le_of_one_le hM1 m2
      have e4 : Λ*M ≤ M*l := by rw [mul_comm]; gcongr
      rcases le_total lo (hi+1) with h' | h'
      · rw [Nat.cast_sub h']
        have a1 : ((j:ℝ)-K)*g/s ≤ lo := Nat.le_ceil _
        have a2 : (hi:ℝ) ≤ ((j:ℝ)+K)*g/s := Nat.floor_le (by positivity)
        push_cast
        have a3 : ((j:ℝ)+K)*g/s - ((j:ℝ)-K)*g/s = 2*K*(g/s) := by ring
        have a4 : 2*K*((g:ℝ)/s) ≤ 2*K*(2*Λ*M) := by gcongr
        have a5 : 1 ≤ K*(M*l) := one_le_mul_of_one_le_of_one_le hK1 hMl
        have a6 : K*(Λ*M) ≤ K*(M*l) := by gcongr
        linarith
      · rw [Nat.sub_eq_zero_of_le h']; push_cast; positivity
    calc _ ≤ 5*K*(M*l) * (p/(10*K)/(M*l)) := by gcongr
      _ = _ := by field_simp; norm_num
  have s3 := (measureReal_union_le _ _).trans (add_le_add s1 s2)
  exact s3.trans (by linarith)

set_option maxHeartbeats 800000 in
/-- **Few blocks are bad.** For large n, uniformly in 1 ≪ M ≤ n^(1/3). -/
theorem nice_prob {K : ℕ} (hK : 0 < K) {ε a₀ C η : ℝ} (hε : 0 < ε) (ha : 0 ≤ a₀) (hC : 0 ≤ C)
    (hη : 0 < η) : ∃ L Λ₀ R : ℝ, 1 ≤ L ∧ 1 ≤ Λ₀ ∧ 1 ≤ R ∧ ∀ (n : ℕ) (r M Λ : ℝ), R ≤ r → r^6 = n →
      L ≤ Real.log M → 0 < M → M ≤ r^2 → Λ₀ ≤ Λ → Λ ≤ Real.log M →
      (iidLaw uniformTime n).real {u | ¬ Nice n r M Λ K ε a₀ C η (tal u)} ≤ η := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  obtain ⟨L₁, Λ₀, hL₁, hΛ₀, H⟩ := block_prob hK (show 0 < ε/2 by positivity)
    (show 0 ≤ a₀+1 by linarith) (show 0 ≤ C+1 by linarith) (show 0 < η^2/4 by positivity)
  obtain ⟨L₂, hL₂⟩ := scales
  obtain ⟨A, K', c, hA, hK'0, hc, HC⟩ := coupling
  obtain ⟨x₀, hx0, hx1⟩ : ∃ x : ℝ, 0 ≤ x ∧ K' * Real.exp (-c*x) ≤ η/4 := by
    refine ⟨4*K'/η/c, by positivity, ?_⟩
    have e : -c*(4*K'/η/c) = -(4*K'/η) := by field_simp
    have h1 := Real.add_one_le_exp (4*K'/η)
    rw [e, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc K' = η/4*(4*K'/η) := by field_simp
      _ ≤ _ := by gcongr; linarith
  obtain ⟨b₀, hb0, hb1⟩ : ∃ b : ℝ, 0 ≤ b ∧ 4 * Real.exp (-b^2/2) ≤ η/4 := by
    refine ⟨√(32/η), Real.sqrt_nonneg _, ?_⟩
    have h1 := Real.add_one_le_exp (16/η)
    rw [neg_div, Real.sq_sqrt (by positivity), show 32/η/2 = 16/η by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc 4 = η/4*(16/η) := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  set δ := min (1/16) (ε/16)
  have hδ : 0 < δ := by positivity
  have ev1 : ∀ᶠ r : ℝ in atTop, 6*A*Real.log r + x₀ ≤ δ*r := by
    have h1 := (Real.isLittleO_log_id_atTop.bound (show 0 < δ/(12*A) by positivity))
    filter_upwards [h1, eventually_ge_atTop (max 1 (2*x₀/δ))] with r h1 h2
    simp only [max_le_iff] at h2
    rw [Real.norm_of_nonneg (Real.log_nonneg h2.1), id, Real.norm_of_nonneg (by linarith)] at h1
    have h3 := h2.2
    rw [div_le_iff₀ hδ] at h3
    have h4 : 6*A*Real.log r ≤ 6*A*(δ/(12*A)*r) := by gcongr
    have h5 : 6*A*(δ/(12*A)*r) = δ*r/2 := by field_simp; ring
    linarith
  have ev2 : ∀ᶠ r : ℝ in atTop, (r^6+1) * (4*Real.exp (-(r/32))) ≤ η/4 := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
      (tendsto_id.atTop_div_const (show (0:ℝ) < 32 by norm_num))).const_mul (8*32^6)
    simp only [mul_zero] at h1
    filter_upwards [h1.eventually_le_const (show 0 < η/4 by positivity), eventually_ge_atTop 1]
      with r h2 h3
    refine le_trans ?_ h2
    have h4 : 1 ≤ r^6 := one_le_pow₀ h3
    simp only [Function.comp, id]
    calc (r^6+1) * (4*Real.exp (-(r/32))) ≤ (r^6+r^6) * (4*Real.exp (-(r/32))) := by gcongr
      _ = _ := by ring
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ev1.and ev2)
  refine ⟨max L₁ (max L₂ (4*b₀)), Λ₀, max (max 1 R) (max (8*b₀) (16*K*b₀/ε)),
    hL₁.trans (le_max_left _ _), hΛ₀, (le_max_left _ _).trans (le_max_left _ _),
    fun n r M Λ hr hrn hM hM0 hMr hΛ hΛM => ?_⟩
  simp only [max_le_iff] at hr hM
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hr
  obtain ⟨m1, m2, m3⟩ := hM
  obtain ⟨hD, hfull⟩ := hR r r2
  obtain ⟨j1, j2, -, -, j3, j4⟩ := hL₂ M m2 hM0
  have hr0 : 0 < r := by linarith
  have hn' : (0:ℝ) < n := by rw [← hrn]; positivity
  have hn : 0 < n := by exact_mod_cast hn'
  have hl1 : 1 ≤ Real.log M := hL₁.trans m1
  have hl0 : 0 < Real.log M := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hsn : √(n:ℝ) = r^3 := by
    rw [← hrn, show r^6 = (r^3)^2 by ring, Real.sqrt_sq (by positivity)]
  have hlogn : Real.log n = 6*Real.log r := by rw [← hrn, Real.log_pow]; norm_num
  have hrM : r^2 ≤ r^4/M := by
    rw [le_div_iff₀ hM0]
    calc r^2*M ≤ r^2*r^2 := by gcongr
      _ = _ := by ring
  have hr2 : 1 ≤ r^2 := one_le_pow₀ r1
  set s := cellSteps r M with hsdef
  set g := blockSteps r Λ with hgdef
  have s1 : r^4/M ≤ s := Nat.le_ceil _
  have s2 : (s:ℝ) ≤ 2*(r^4/M) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r^4/M by positivity)
    have e : (s:ℝ) = (⌈r^4/M⌉₊:ℝ) := rfl
    rw [e]; linarith
  have s0 : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have hrs : r ≤ √(s:ℝ) := Real.le_sqrt_of_sq_le (hrM.trans s1)
  have hr4 : 1 ≤ Λ*r^4 := one_le_mul_of_one_le_of_one_le (hΛ₀.trans hΛ) (one_le_pow₀ r1)
  have g1 : Λ*r^4 ≤ g := Nat.le_ceil _
  have g2 : (g:ℝ) ≤ 2*Λ*r^4 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Λ*r^4 by positivity)
    have e : (g:ℝ) = (⌈Λ*r^4⌉₊:ℝ) := rfl
    rw [e]; linarith
  have hgr : r^4 ≤ g := le_trans (le_mul_of_one_le_left (by positivity) (hΛ₀.trans hΛ)) g1
  have hg' : (0:ℝ) < g := lt_of_lt_of_le (by positivity) hgr
  set G := ⌈r⌉₊
  have G1 : r ≤ G := Nat.le_ceil _
  have G0 : 0 < G := Nat.ceil_pos.mpr hr0
  obtain ⟨Ω, mΩ, P, hP, V, X, d, hV, hd⟩ := HC n hn
  have hX := hV.brownian
  set m := n/g + 1
  set BX : ℕ → Set Ω := fun j => {ω | (∃ i < n, Swing n g K (ε/2) (walk X ω) i j) ∨
    ∃ k : ℕ, |(k:ℝ)*s - j*g| ≤ K*g ∧ BadCell n s (steps M) (first M) (blocks M)
      ((a₀+1)*√(Real.log M)) (3*√(Real.log M)) (slope M) (calm (C+1) M) (walk X ω) k}
  have hm : (0:ℝ) < (m:ℝ) := by simp only [m]; positivity
  have p1 := many_events (P := P) BX m (show 0 < η*m by positivity) fun j _ =>
    H n s g M Λ r hn r1 hrn m1 hM0 hΛ hΛM s1 s0 g1 g2 hX j
  have p2 := full_prob hX (n := n) G0
  have p3 := path_large hX hn hb0
  have p4 := hd x₀ hx0
  rw [← hV.sample.measureReal_preimage (tal_measurable hn
    fun τ => ¬ Nice n r M Λ K ε a₀ C η τ).nullMeasurableSet]
  have hsub : ∀ᵐ ω ∂P, ω ∈ V ⁻¹' {u | ¬ Nice n r M Λ K ε a₀ C η (tal u)} → ω ∈
      ({ω | A * Real.log n + x₀ < d ω} ∪ {ω | ∃ j ≤ n, b₀ * √n < |X j ω|}) ∪
      ({ω | ∃ i ≤ n, (G:ℝ)/4 < |walk X ω (i+G) - walk X ω i|} ∪
      {ω | ∃ F ⊆ Finset.range m, η*m < F.card ∧ ∀ j ∈ F, ω ∈ BX j}) := by
    filter_upwards [hV.near] with ω hω hbad
    by_contra hn
    simp only [mem_union, not_or, mem_ofPred_eq, not_lt, not_exists, not_and] at hn
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hn
    rw [hlogn] at n1
    have hdr : d ω ≤ δ*r := by linarith
    have hXn := n2 n le_rfl
    rw [hsn] at hXn
    set e : ℕ → ℝ := fun v => 2*(δ*r) + v*(b₀/r^3)
    have hnear : Near n e (tal (V ω)) (walk X ω) := by
      intro i v hiv
      have a1 := abs_le.mp ((hω (i+v) hiv).trans hdr)
      have a2 := abs_le.mp ((hω i (by omega)).trans hdr)
      have a3 : |(v:ℝ)/n * X n ω| ≤ v*(b₀/r^3) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (v:ℝ)/n*|X n ω| ≤ v/n*(b₀*r^3) := by gcongr
          _ = _ := by rw [← hrn]; field_simp
      have a4 := abs_le.mp a3
      simp only [tal, walk, min_eq_left hiv, min_eq_left (show i ≤ n by omega), e]
      have a5 : ((i+v:ℕ):ℝ)/n * X n ω = (i:ℝ)/n * X n ω + (v:ℝ)/n * X n ω := by push_cast; ring
      rw [a5] at a1
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]
    have hb3 : b₀/r^3 ≤ 1/8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : r ≤ r^3 := le_self_pow₀ r1 (by norm_num)
      linarith
    have hδ1 : δ ≤ 1/16 := min_le_left _ _
    have hδ2 : δ ≤ ε/16 := min_le_right _ _
    refine hbad ⟨fun i hi => ?_, fun F hF hall => ?_⟩
    · have a1 := (hnear i G hi)
      have a2 := n3 i (by omega)
      have a3 : e G ≤ G/4 := by
        have : δ*r ≤ 1/16*G := by gcongr
        have : (G:ℝ)*(b₀/r^3) ≤ G*(1/8) := by gcongr
        simp only [e]; linarith
      have a4 := abs_sub_abs_le_abs_sub (tal (V ω) (i+G) - tal (V ω) i)
        (walk X ω (i+G) - walk X ω i)
      linarith
    · by_contra hlt
      refine n4 F hF (not_le.mp hlt) fun j hj => ?_
      rcases hall j hj with ⟨i, hi, hsw⟩ | ⟨k, hk, hcell⟩
      · refine .inl ⟨i, hi, hsw.near hnear fun v hv => ?_⟩
        set z : ℝ := 2^i*g
        have hz : r^4 ≤ z := hgr.trans (le_mul_of_one_le_left hg'.le (one_le_pow₀ one_le_two))
        have hz0 : 0 < z := by positivity
        have hv' : (v:ℝ) ≤ 2*(K*z) := by
          have : (v:ℝ) ≤ ((2*(K*2^i*g) : ℕ):ℝ) := by exact_mod_cast hv
          refine this.trans (le_of_eq ?_); push_cast; ring
        rw [le_div_iff₀ hn', ← hrn]
        simp only [e]
        have a1 : 2*(δ*r)*r^6 ≤ ε/8*z^2 := by
          have e1 : (r^4)^2 ≤ z^2 := by gcongr
          have e2 : r^7 ≤ r^8 := pow_le_pow_right₀ r1 (by norm_num)
          calc 2*(δ*r)*r^6 = 2*δ*r^7 := by ring
            _ ≤ 2*(ε/16)*r^8 := by gcongr
            _ = ε/8*(r^4)^2 := by ring
            _ ≤ _ := by gcongr
        have a2 : v*(b₀/r^3)*r^6 ≤ ε/8*z^2 := by
          rw [div_le_iff₀ hε] at r4
          have e3 : 16*K*b₀*r^3 ≤ ε*z := by
            calc 16*K*b₀*r^3 ≤ (r*ε)*r^3 := by gcongr
              _ = ε*r^4 := by ring
              _ ≤ _ := by gcongr
          calc v*(b₀/r^3)*r^6 = v*(b₀*r^3) := by field_simp
            _ ≤ 2*(K*z)*(b₀*r^3) := by gcongr
            _ = z/8*(16*K*b₀*r^3) := by ring
            _ ≤ z/8*(ε*z) := by gcongr
            _ = _ := by ring
        have a3 := mul_pos hε (pow_pos hz0 2)
        rw [add_mul]
        have a4 : ε/2*z^2 = ε/8*z^2 + ε/8*z^2 + ε*z^2/4 := by ring
        rw [a4]
        linarith only [a1, a2, a3]
      · refine .inr ⟨k, hk, ?_⟩
        have h1 := hcell.near s0 j1 (Real.one_le_sqrt.mpr hl1) hnear (fun v hv => ?_) j4 j2
        · have e1 : calm (C+1) M = calm C M + 1 := by unfold calm; ring
          rw [e1]
          refine h1.mono ?_
          linarith [Real.one_le_sqrt.mpr hl1]
        · refine le_trans ?_ hrs
          have hv' : (v:ℝ) ≤ 2*r^4/Real.log M := by
            have : (v:ℝ) ≤ (steps M:ℝ)*s := by exact_mod_cast hv
            calc (v:ℝ) ≤ steps M*s := this
              _ ≤ (M/Real.log M)*(2*(r^4/M)) := by gcongr
              _ = _ := by field_simp
          have a1 : v*(b₀/r^3) ≤ r/2 := by
            calc v*(b₀/r^3) ≤ 2*r^4/Real.log M*(b₀/r^3) := by gcongr
              _ = (4*b₀/Real.log M)*(r/2) := by field_simp; ring
              _ ≤ 1*(r/2) := by gcongr; rw [div_le_one hl0]; exact m3
              _ = _ := one_mul _
          have a2 : δ*r ≤ 1/16*r := by gcongr
          simp only [e]; linarith
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans ?_))
  have p5 : (m:ℝ) * (η^2/4) / (η*m) = η/4 := by field_simp
  have p6 : ((n:ℝ)+1) * (4*Real.exp (-(G/32))) ≤ η/4 := by
    refine le_trans ?_ hfull
    rw [hrn]; gcongr
  rw [p5] at p1
  linarith

end GrownNoise

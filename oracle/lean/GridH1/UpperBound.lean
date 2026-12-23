module

public import GridH1.LevelBound
public import GridH1.StopCell
public import GridCounts.UpperBound

/-! # The upper bound for the number of bins

For every density with inf f > 0 and f' in L² that satisfies `VisitBound`, the largest number of
occupied bins of a minimizer on the grid has mean at most C n^{4/15} G^{1/5}. The proof sums the
levels: a pair of adjacent bins has level above k only if it does not fit at scale k, and such pairs
are counted by the visited stopped cells of length w_k = c q 2^k/G, where q = (G³/n)^{1/5} is the
critical bin size. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam : ℝ} {n G : ℕ}

/-- The length of the stopped cells at scale k. -/
def cellLen (c : ℝ) (n G k : ℕ) : ℝ := min 1 (c*criticalSize n G/G*2^k)

theorem cellLen_allowed {c c₀ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hcl : c ≤ c₀*lam) (hn : 0 < n)
    (hG : 0 < G) (hGn : (G:ℝ)^4 ≤ (n:ℝ)^3) (k : ℕ) : 0 < cellLen c n G k ∧
      cellLen c n G k^5 ≤ c₀*lam/(G^2*n)*32^k ∧ cellLen c n G k ≤ c₀*n*lam/G^2*2^k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq := criticalSize_pos hn hG
  have hq5 := criticalSize_pow (n := n) (G := G)
  have htie := critical_tie hn hG hGn
  have h0 : 0 < cellLen c n G k := lt_min one_pos (by positivity)
  have h1 : cellLen c n G k ≤ c*criticalSize n G/G*2^k := min_le_right _ _
  set q := criticalSize n G
  refine ⟨h0, ?_, ?_⟩
  · have h3 : c^5 ≤ c₀*lam := by
      calc c^5 = c^4*c := by ring
        _ ≤ 1*c := mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc1) hc.le
        _ ≤ _ := by linarith
    calc _ ≤ (c*q/G*2^k)^5 := pow_le_pow_left₀ h0.le h1 5
      _ = c^5*(q^5*32^k/G^5) := by
        rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul, mul_comm 5 k, pow_mul]; ring
      _ ≤ c₀*lam*(q^5*32^k/G^5) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by rw [hq5]; field_simp
  · calc _ ≤ c*q/G*2^k := h1
      _ ≤ c₀*lam*(n/G)/G*2^k := by
        have : 0 ≤ c₀*lam := hc.le.trans hcl
        gcongr
      _ = _ := by field_simp

/-- A power of two above G with a logarithmic exponent. -/
theorem log_power {x : ℝ} (hx : 1 ≤ x) : ∃ p : ℕ, x ≤ 2^p ∧ (p:ℝ) ≤ 2*log x + 1 := by
  have h0 := log_nonneg hx
  refine ⟨⌈2*log x⌉₊, ?_, (Nat.ceil_lt_add_one (by linarith)).le⟩
  have h1 := Nat.le_ceil (2*log x)
  have h2 := log_two_gt_d9
  rw [← log_le_log_iff (by linarith) (by positivity), log_pow]
  nlinarith

/-- The sum of the levels is bounded by the visited stopped cells of all scales. -/
theorem lev_sum {B : Bins} {m : ℕ} {t : ℕ → ℕ} (hf : PosDens f g lam) (s : GridSeq B G m t)
    {c c₀ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hcl : c ≤ c₀*lam) (hn : 0 < n) (hG : 0 < G)
    (hGn : (G:ℝ)^4 ≤ (n:ℝ)^3) (hcq : 1 ≤ c*criticalSize n G) {K : ℕ}
    (hK : (1 + ∫ x in (0:ℝ)..1, g x ^ 2)*G ≤ 2^K) :
    ∑ j ∈ Finset.range (m-1), lev g lam c₀ n G (t j) (t (j+2)) ≤
      ∑ k ∈ Finset.range K, (2*((posKnots B).image (stopCell g (cellLen c n G k))).card + 1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hΓ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hcl' : 0 < c₀*lam := by linarith
  have hbig : 1 + ∫ x in (0:ℝ)..1, g x ^ 2 ≤ c*criticalSize n G/G*2^K := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hG']
    refine hK.trans ?_
    nlinarith [show (0:ℝ) < 2^K by positivity]
  have hfit (a b : ℕ) (hab : a ≤ b) (hb : b ≤ G) :
      Fits g (c₀*lam/(G^2*n)) (c₀*n*lam/G^2) G K a b := by
    have hx : (0:ℝ) ≤ (a:ℝ)/G := by positivity
    have hy : (b:ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hb)
    obtain ⟨h1, h2⟩ := sq_mono hf.sq hx (grid_le G hab) hy
    have h3 := gridLen_nonneg (G := G) hab
    have h4 : gridLen G a b ≤ 1 := by rw [gridLen, sub_div]; linarith
    have hq := criticalSize_pos hn hG
    have hq5 := criticalSize_pow (n := n) (G := G)
    have htie := critical_tie hn hG hGn
    set q := criticalSize n G
    set Γ := ∫ x in (0:ℝ)..1, g x ^ 2
    have h5 : c^5 ≤ c₀*lam := by
      calc c^5 = c^4*c := by ring
        _ ≤ 1*c := mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc1) hc.le
        _ ≤ _ := by linarith
    constructor
    · calc _ ≤ 1*Γ := mul_le_mul (pow_le_one₀ h3 h4) h2 h1 zero_le_one
        _ ≤ 1+Γ := by linarith
        _ ≤ (1+Γ)^5 := le_self_pow₀ (by linarith) (by norm_num)
        _ ≤ (c*q/G*2^K)^5 := pow_le_pow_left₀ (by linarith) hbig 5
        _ = c^5*(q^5*32^K/G^5) := by
          rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul, mul_comm 5 K, pow_mul]; ring
        _ ≤ c₀*lam*(q^5*32^K/G^5) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = _ := by rw [hq5]; field_simp
    · calc _ ≤ 1+Γ := by linarith
        _ ≤ c*q/G*2^K := hbig
        _ ≤ c₀*lam*(n/G)/G*2^K := by gcongr
        _ = _ := by field_simp
  calc _ ≤ ∑ j ∈ Finset.range (m-1), ((Finset.range K).filter fun k =>
        ¬ Fits g (c₀*lam/(G^2*n)) (c₀*n*lam/G^2) G k (t j) (t (j+2))).card := by
        refine Finset.sum_le_sum fun j hj => level_card (hfit _ _ ?_ ?_)
        all_goals have hj' := Finset.mem_range.mp hj
        · exact s.le_of_le (by omega) (by omega)
        · have h4 := s.le_of_le (show j+2 ≤ m by omega) le_rfl
          rwa [s.last] at h4
    _ = ∑ k ∈ Finset.range K, ((Finset.range (m-1)).filter fun j =>
        ¬ Fits g (c₀*lam/(G^2*n)) (c₀*n*lam/G^2) G k (t j) (t (j+2))).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨h1, h2, h3⟩ := cellLen_allowed hc hc1 hcl hn hG hGn k
        exact unfit_le s hG hf.sq h1 h2 h3

/-- **Upper bound for all minimizers at once**, given the bound for visited cells. -/
theorem upper_majorant (hf : PosDens f g lam) (hV : VisitBound f g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M (iidLaw (densLaw f) n) ∧
      ∫ X, M X ∂iidLaw (densLaw f) n ≤ C*gridOrder n G ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, GridFit f X G B → ∀ m k, GridSeq B G m k →
        (m:ℝ) ≤ M X := by
  have := hf.prob
  have hlam := hf.pos
  obtain ⟨c₀, A₀, hc₀, hA₀, hlev⟩ := level_bound_dens
  obtain ⟨A, hA, hvis⟩ := hV
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1+Γ) (show (1:ℝ) < 2 by norm_num)
  let c : ℝ := min 1 (c₀*lam)
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcl : c ≤ c₀*lam := min_le_right _ _
  refine ⟨1/c^2+3*A₀+6*A*(4/c+(L+13))+3*(L+13), by positivity, ?_⟩
  filter_upwards [hvis, eventually_ge_atTop 1] with n hvis hn1 G hG hGn
  obtain ⟨hT0, hn, _⟩ := cube_scale n
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hT1 : 1 ≤ (n:ℝ)^(1/3:ℝ) := one_le_rpow hn1' (by norm_num)
  have hvis := hvis G hG hGn
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hn2 : 0 < n := hn1
  have hG' : (0:ℝ) < G := by linarith
  have hG1 : (1:ℝ) ≤ G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hG4 : (G:ℝ)^4 ≤ (n:ℝ)^3 := by
    calc _ ≤ ((n:ℝ)^(3/4:ℝ))^4 := by gcongr
      _ = _ := by rw [← rpow_mul_natCast (by positivity), ← rpow_natCast]; norm_num
  have hGle : (G:ℝ) ≤ n := hGn.trans (rpow_le_self_of_one_le hn1' (by norm_num))
  have hq := criticalSize_pos hn2 hG0
  have hq5 := criticalSize_pow (n := n) (G := G)
  have hJT := le_gridOrder hn2 hG0 hT' hn hG
  have hJsq := gridOrder_sq hn2 hG0 hT' hn
  have hG3 : (G:ℝ)^3 = criticalSize n G^5*n := by rw [hq5]; field_simp
  by_cases hcq : c*criticalSize n G < 1
  · set q := criticalSize n G
    set Jt := gridOrder n G
    have hJ0 : 0 < Jt := by linarith
    refine ⟨fun _ => G, integrable_const _, ?_, ae_of_all _ fun X B _ m k s =>
      Nat.cast_le.mpr s.le⟩
    rw [integral_const, probReal_univ, one_smul]
    have h1 : (G:ℝ) ≤ T/c^2 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      have h3 : c^6*q^5 ≤ 1 := by
        have h4 : (c*q)^5 ≤ 1 := pow_le_one₀ (by positivity) hcq.le
        calc c^6*q^5 = c*(c*q)^5 := by ring
          _ ≤ 1*1 := mul_le_mul (by linarith) h4 (by positivity) (by norm_num)
          _ = 1 := one_mul _
      rw [hG3, hn, div_pow, le_div_iff₀ (by positivity)]
      calc q^5*T^3*(c^2)^3 = (c^6*q^5)*T^3 := by ring
        _ ≤ 1*T^3 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = T^3 := one_mul _
    calc (G:ℝ) ≤ 1/c^2*T := by rw [one_div_mul_eq_div]; exact h1
      _ ≤ 1/c^2*Jt := mul_le_mul_of_nonneg_left hJT (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hJ0.le
        have : 0 ≤ 6*A*(4/c+(L+13)) := by positivity
        have : (0:ℝ) ≤ 3*(L+13) := by positivity
        linarith
  push Not at hcq
  obtain ⟨p, hp1, hp2⟩ := log_power hG1
  let K := L+p
  have hK : (1+Γ)*G ≤ 2^K := by
    unfold K; rw [pow_add]; gcongr
  have hw (k : ℕ) := cellLen_allowed hc hc1 hcl hn2 hG0 hG4 k
  have hwG (k : ℕ) : 1/(G:ℝ) ≤ cellLen c n G k := by
    refine le_min ((div_le_one hG').mpr hG1) ?_
    have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    calc 1/(G:ℝ) ≤ c*criticalSize n G/G := div_le_div_of_nonneg_right hcq hG'.le
      _ = c*criticalSize n G/G*1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  have hv (k : ℕ) := hvis (cellLen c n G k) (hwG k) (min_le_left _ _)
  choose V hV hV0 hVm hVa using hv
  have hterm (k : ℕ) : √(T/cellLen c n G k) ≤ gridOrder n G/c*(1/√((2:ℝ)^k)) + √T := by
    have hJ := gridOrder_nonneg (n := n) (G := G)
    unfold cellLen
    rcases min_choice 1 (c*criticalSize n G/G*2^k) with h | h
    · rw [h, div_one]
      have : 0 ≤ gridOrder n G/c*(1/√((2:ℝ)^k)) := by positivity
      linarith
    · rw [h]
      have e : T/(c*criticalSize n G/G*2^k) = gridOrder n G^2/c/2^k := by
        have : T*G = gridOrder n G^2*criticalSize n G := hJsq.symm
        field_simp
        linarith
      have h2 : √(gridOrder n G^2/c) ≤ gridOrder n G/c := by
        rw [sqrt_le_left (by positivity), div_pow]
        have : c^2 ≤ c := by nlinarith
        gcongr
      rw [e, sqrt_div (by positivity), mul_one_div]
      have := div_le_div_of_nonneg_right h2 (sqrt_nonneg ((2:ℝ)^k))
      have := sqrt_nonneg T
      linarith
  set Jt := gridOrder n G
  have hJ0 : 0 < Jt := by linarith
  obtain ⟨Z, hZ, _, hZm, hZa⟩ := hlev hf G n hG0 hn2 (by exact_mod_cast hGle)
  have hVs := (integrable_finsetSum (Finset.range K) fun k _ => hV k).const_mul 6
  have hKT : (K:ℝ) ≤ (L+13)*√T := by
    have h1 : log G ≤ log n := log_le_log hG' hGle
    have h2 : 1 ≤ √T := one_le_sqrt.mpr hT1
    have h3 : log n = 6*log √T := by
      rw [log_sqrt hT'.le, hn, log_pow]; push_cast; ring
    have h4 := log_le_sub_one_of_pos (show 0 < √T by linarith)
    have h5 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    unfold K; push_cast
    nlinarith
  have hsT := mul_self_sqrt hT'.le
  have hKT' : (K:ℝ)*√T ≤ (L+13)*T := by
    calc _ ≤ (L+13)*√T*√T := by gcongr
      _ = _ := by rw [mul_assoc, hsT]
  have hKT'' : (K:ℝ) ≤ (L+13)*T := by
    refine le_trans ?_ hKT'
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (one_le_sqrt.mpr hT1)
  refine ⟨fun X => Z X + 6*∑ k ∈ Finset.range K, V k X + 3*K,
    (hZ.add hVs).add (integrable_const _), ?_, ?_⟩
  · have e1 : ∫ X, (Z X + 6*∑ k ∈ Finset.range K, V k X + 3*K) ∂iidLaw (densLaw f) n =
        (∫ X, (Z X + 6*∑ k ∈ Finset.range K, V k X) ∂iidLaw (densLaw f) n) + 3*K := by
      refine (integral_add (hZ.add hVs) (integrable_const (3*(K:ℝ)))).trans ?_
      rw [integral_const, probReal_univ, one_smul]; rfl
    rw [e1, integral_add hZ hVs, integral_const_mul, integral_finsetSum _ fun k _ => hV k]
    have h1 : A₀*(1+log n) ≤ 3*A₀*T := by
      have : log n ≤ 3*(T-1) := by
        rw [hn, log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos hT']
      nlinarith
    have h3 : ∑ k ∈ Finset.range K, ∫ X, V k X ∂iidLaw (densLaw f) n ≤
        A*(Jt/c*4+(L+13)*T) := by
      calc _ ≤ ∑ k ∈ Finset.range K, A*(Jt/c*(1/√((2:ℝ)^k))+√T) :=
            Finset.sum_le_sum fun k _ => (hVm k).trans (mul_le_mul_of_nonneg_left (hterm k) hA)
        _ = A*(Jt/c*∑ k ∈ Finset.range K, 1/√((2:ℝ)^k)+K*√T) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        _ ≤ _ := by
          have := geometric_root K
          gcongr
    have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have h4 : A*(Jt/c*4+(L+13)*T) ≤ A*(4/c+(L+13))*Jt := by
      calc _ ≤ A*(Jt/c*4+(L+13)*Jt) := by gcongr
        _ = _ := by ring
    have h5 : 3*A₀*T ≤ 3*A₀*Jt := by gcongr
    have h6 : 0 ≤ 1/c^2*Jt := by positivity
    have h7 : (K:ℝ) ≤ (L+13)*Jt := hKT''.trans (by gcongr)
    linarith
  · filter_upwards [hZa, ae_all_iff.mpr hVa] with X hX hXV B hB m k s
    have h1 := hX B hB m k s
    have h2 : ((∑ j ∈ Finset.range (m-1), lev g lam c₀ n G (k j) (k (j+2)) : ℕ):ℝ) ≤
        2*∑ i ∈ Finset.range K, V i X + K := by
      refine le_trans (Nat.cast_le.mpr (lev_sum hf s hc hc1 hcl hn2 hG0 hG4 hcq hK)) ?_
      push_cast
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range K) => hXV i B hB
      linarith
    linarith

/-- **Upper bound for the mean of the largest count**, for all n, given `VisitBound`. -/
theorem max_upper (hf : PosDens f g lam) (hV : VisitBound f g) : ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  have := hf.prob
  obtain ⟨C, hC, h⟩ := upper_majorant hf hV
  obtain ⟨N, h⟩ := eventually_atTop.mp h
  refine ⟨C + N, by positivity, fun n G hG hGn => ?_⟩
  have hint := (counts_integrable hf.toDens n G).2
  have hle : ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ≤ n := by
    refine (integral_mono hint (integrable_const (n:ℝ)) fun X => (counts_range f G X).2.2).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine hle.trans ?_
    rw [Nat.cast_zero]
    positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hG1 : (1:ℝ) ≤ G := (one_le_rpow hn' (by norm_num)).trans hG
  have hG0 : 0 < G := by exact_mod_cast hG1
  change _ ≤ (C + N)*gridOrder n G
  have hJ1 : 1 ≤ gridOrder n G := one_le_mul_of_one_le_of_one_le
    (one_le_rpow hn' (by norm_num)) (one_le_rpow hG1 (by norm_num))
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rcases le_total N n with hN | hN
  · obtain ⟨M, hM, hMm, hMa⟩ := h n hN G hG hGn
    refine (integral_mono_ae hint hM ?_).trans (hMm.trans ?_)
    · filter_upwards [hMa] with X hX
      obtain ⟨_, B, _, hB, _, he⟩ := counts_attained f X hG0
      obtain ⟨m, k, s⟩ := hB.1.gridSeq hG0
      rw [he]
      refine le_trans ?_ (hX B hB m k s)
      exact_mod_cast s.occupied_le X
    · nlinarith
  · have h1 : (n:ℝ) ≤ N := by exact_mod_cast hN
    refine hle.trans (h1.trans ?_)
    nlinarith

end OracleCount.GridH1

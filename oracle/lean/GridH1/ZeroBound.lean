module

public import GridH1.ZeroPoint
public import GridH1.ZeroChain
public import GridH1.ZeroEmpty

/-! # The upper bound for the largest count, for densities with zeros

Every zero of f in [0,1] has an exponent below 2, see `PowerZero`. For grids from n^{1/3} to
C₀ n^{3/4} points the largest number of occupied bins of a minimizer has mean at most
C n^{4/15} G^{1/5}. This is the order for densities without zeros. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {c C₀ z : ℝ}

theorem cov_near (hf : Dens f g) {M : ℝ} (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) {n K G : ℕ}
    (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hlen : n*(y-x) ≤ 1) :
    Cov f g c n G K x y (26*(max 1 M)*(1+log n)*K) := by
  refine cov_few hf hn (le_max_left _ _) ?_
  have hlog := log_natCast_nonneg n
  have h1 : prim f y - prim f x ≤ max 1 M*(y-x) := by
    rw [prim_sub hf.cont]
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hf.cont.intervalIntegrable x y) (intervalIntegrable_const (c := max 1 M))
      fun t ht => (hM t ⟨hx.trans ht.1, ht.2.trans hy⟩).trans (le_max_right _ _)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (y-x)] at h2
  have hM0 : 0 < max 1 M := lt_max_of_lt_left one_pos
  calc _ ≤ n*(max 1 M*(y-x)) := by gcongr
    _ = max 1 M*(n*(y-x)) := by ring
    _ ≤ max 1 M*(1+log n) := by gcongr; linarith

/-- A number of halvings that brings the distance below 1/n. -/
theorem halvings {n : ℕ} (hn : 0 < n) : ∃ I : ℕ, (I:ℝ) ≤ 2*(1+log n) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    n*(δ*(1/2)^I) ≤ 1 := by
  obtain ⟨p, h1, h2⟩ := log_power (show (1:ℝ) ≤ n by exact_mod_cast hn)
  refine ⟨p, by linarith, fun δ hδ hδ1 => ?_⟩
  calc (n:ℝ)*(δ*(1/2)^p) ≤ 2^p*(1*(1/2)^p) := by gcongr
    _ = 1 := by rw [one_mul, one_div_pow]; field_simp

theorem good_right (hf : Dens f g) (hF : StrictMonoOn (prim f) (Icc 0 1)) (hc : 0 < c)
    (hC₀ : 0 < C₀) (hz : 0 ≤ z) (hz1 : z < 1) (h : PowerZero f g z) :
    ∃ δ, 0 < δ ∧ z+δ ≤ 1 ∧ Good f g c C₀ z (z+δ) := by
  obtain ⟨α, c', C, r₀, hα, hα2, hc', hr₀, h1, h2⟩ := h
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hf.cont.continuousOn
  obtain ⟨A, s, hA, hs, hcov⟩ := power_shell hc
    (lt_min one_pos (by positivity : 0 < c'/4)) (le_max_left 1 C) hC₀ hα hα2
  obtain ⟨D, hD, htot⟩ := zero_total hA hs (le_max_left 1 M)
  let δ := min (min r₀ 1) (1-z)
  have hδ : 0 < δ := lt_min (lt_min hr₀ one_pos) (by linarith)
  have hδr : δ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδz : z+δ ≤ 1 := by have := min_le_right (min r₀ 1) (1-z); linarith
  refine ⟨δ, hδ, hδz, D, hD, fun n G K hG hn hT hGC hK => ?_⟩
  obtain ⟨I, hI, hlen⟩ := halvings hn
  have hstep (i : ℕ) : Cov f g c n G K (z+δ*(1/2)^i) (z+δ)
      (26*1*(1+log n)*K + ∑ j ∈ Finset.range i,
        (A*(gridOrder n G*(δ*(1/2)^j)^s + (1+log n)^3*K) + 2*K)) := by
    induction i with
    | zero =>
      rw [pow_zero, mul_one, Finset.sum_range_zero, add_zero]
      refine cov_few hf hn le_rfl ?_
      rw [sub_self, mul_zero]; have := log_natCast_nonneg n; positivity
    | succ i ih =>
      have hr : 0 < δ*(1/2)^i := by positivity
      have hrδ : δ*(1/2)^i ≤ δ :=
        mul_le_of_le_one_right hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hhalf : δ*(1/2)^(i+1) = δ*(1/2)^i/2 := by rw [pow_succ]; ring
      rw [hhalf]
      set r := δ*(1/2)^i
      have hsh := ring_shell (u := z+r/2) (v := z+r) hf hα hα2 hc' h1 h2 hr (hrδ.trans hδr)
        (hrδ.trans hδ1) (by linarith) (by linarith) (by linarith) (by linarith)
        fun x hx => by
          rw [abs_of_nonneg (by linarith [hx.1])]
          constructor <;> linarith [hx.1, hx.2]
      refine ((hcov n G K hG hn hGC hf hF hr (hrδ.trans hδ1) hsh).join hf ih).mono ?_
      rw [Finset.sum_range_succ]
      linarith
  have hr0 : 0 ≤ δ*(1/2)^I := by positivity
  have hrδ : δ*(1/2)^I ≤ δ :=
    mul_le_of_le_one_right hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hcore := cov_near (c := c) (K := K) (G := G) hf (fun x hx => hM (mem_image_of_mem f hx)) hn
    hz (show z ≤ z+δ*(1/2)^I by linarith) (by linarith) (by
      rw [add_sub_cancel_left]; exact hlen δ hδ hδ1)
  refine (hcore.join hf (hstep I)).mono (le_trans (le_of_eq ?_)
    (htot n G K I hG hn hT hK hI δ hδ hδ1))
  ring

theorem good_left (hf : Dens f g) (hF : StrictMonoOn (prim f) (Icc 0 1)) (hc : 0 < c)
    (hC₀ : 0 < C₀) (hz : 0 < z) (hz1 : z ≤ 1) (h : PowerZero f g z) :
    ∃ δ, 0 < δ ∧ 0 ≤ z-δ ∧ Good f g c C₀ (z-δ) z := by
  obtain ⟨α, c', C, r₀, hα, hα2, hc', hr₀, h1, h2⟩ := h
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hf.cont.continuousOn
  obtain ⟨A, s, hA, hs, hcov⟩ := power_shell hc
    (lt_min one_pos (by positivity : 0 < c'/4)) (le_max_left 1 C) hC₀ hα hα2
  obtain ⟨D, hD, htot⟩ := zero_total hA hs (le_max_left 1 M)
  let δ := min (min r₀ 1) z
  have hδ : 0 < δ := lt_min (lt_min hr₀ one_pos) hz
  have hδr : δ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδz : 0 ≤ z-δ := by have := min_le_right (min r₀ 1) z; linarith
  refine ⟨δ, hδ, hδz, D, hD, fun n G K hG hn hT hGC hK => ?_⟩
  obtain ⟨I, hI, hlen⟩ := halvings hn
  have hstep (i : ℕ) : Cov f g c n G K (z-δ) (z-δ*(1/2)^i)
      (26*1*(1+log n)*K + ∑ j ∈ Finset.range i,
        (A*(gridOrder n G*(δ*(1/2)^j)^s + (1+log n)^3*K) + 2*K)) := by
    induction i with
    | zero =>
      rw [pow_zero, mul_one, Finset.sum_range_zero, add_zero]
      refine cov_few hf hn le_rfl ?_
      rw [sub_self, mul_zero]; have := log_natCast_nonneg n; positivity
    | succ i ih =>
      have hr : 0 < δ*(1/2)^i := by positivity
      have hrδ : δ*(1/2)^i ≤ δ :=
        mul_le_of_le_one_right hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hhalf : δ*(1/2)^(i+1) = δ*(1/2)^i/2 := by rw [pow_succ]; ring
      rw [hhalf]
      set r := δ*(1/2)^i
      have hsh := ring_shell (u := z-r) (v := z-r/2) hf hα hα2 hc' h1 h2 hr (hrδ.trans hδr)
        (hrδ.trans hδ1) (by linarith) (by linarith) (by linarith) (by linarith)
        fun x hx => by
          rw [abs_of_nonpos (by linarith [hx.2])]
          constructor <;> linarith [hx.1, hx.2]
      refine (ih.join hf (hcov n G K hG hn hGC hf hF hr (hrδ.trans hδ1) hsh)).mono ?_
      rw [Finset.sum_range_succ]
      linarith
  have hr0 : 0 ≤ δ*(1/2)^I := by positivity
  have hrδ : δ*(1/2)^I ≤ δ :=
    mul_le_of_le_one_right hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hcore := cov_near (c := c) (K := K) (G := G) hf (fun x hx => hM (mem_image_of_mem f hx)) hn
    (show 0 ≤ z-δ*(1/2)^I by linarith) (by linarith) hz1 (by
      rw [sub_sub_cancel]; exact hlen δ hδ hδ1)
  refine ((hstep I).join hf hcore).mono (le_trans (le_of_eq ?_)
    (htot n G K I hG hn hT hK hI δ hδ hδ1))
  ring

/-- Every point of [0,1] has a neighbourhood with a good bound. -/
theorem good_local (hf : Dens f g) (hF : StrictMonoOn (prim f) (Icc 0 1)) (hc : 0 < c)
    (hC₀ : 0 < C₀) (hzero : ∀ z ∈ Icc (0:ℝ) 1, f z = 0 → PowerZero f g z)
    (hz : z ∈ Icc (0:ℝ) 1) :
    ∃ δ, 0 < δ ∧ Good f g c C₀ (max 0 (z-δ)) (min 1 (z+δ)) := by
  by_cases h0 : f z = 0
  · have hp := hzero z hz h0
    obtain ⟨δ₁, h1, h2⟩ : ∃ δ, 0 < δ ∧ Good f g c C₀ (max 0 (z-δ)) z := by
      rcases hz.1.eq_or_lt with h | h
      · refine ⟨1, one_pos, (Good.refl hf c C₀ z).sub ?_ le_rfl⟩
        rw [← h]; exact le_max_left _ _
      · obtain ⟨δ, h3, h4, h5⟩ := good_left hf hF hc hC₀ h hz.2 hp
        exact ⟨δ, h3, by rwa [max_eq_right h4]⟩
    obtain ⟨δ₂, h3, h4⟩ : ∃ δ, 0 < δ ∧ Good f g c C₀ z (min 1 (z+δ)) := by
      rcases hz.2.eq_or_lt with h | h
      · refine ⟨1, one_pos, (Good.refl hf c C₀ z).sub le_rfl ?_⟩
        rw [h]; exact min_le_left _ _
      · obtain ⟨δ, h3, h4, h5⟩ := good_right hf hF hc hC₀ hz.1 h hp
        exact ⟨δ, h3, by rwa [min_eq_right h4]⟩
    refine ⟨min δ₁ δ₂, lt_min h1 h3, (h2.join hf h4).sub ?_ ?_⟩
    · exact max_le_max le_rfl (by linarith [min_le_left δ₁ δ₂])
    · exact min_le_min le_rfl (by linarith [min_le_right δ₁ δ₂])
  · have hpos : 0 < f z := (hf.nonneg z).lt_of_ne' h0
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.mp hf.cont.continuousAt (f z/2) (by positivity)
    refine ⟨δ/2, by positivity, good_pos hf hF hc hC₀ (half_pos hpos) (le_max_left _ _) ?_
      (min_le_left _ _) fun x hx => ?_⟩
    · refine max_lt (lt_min one_pos (by linarith [hz.1])) (lt_min ?_ ?_) <;> linarith [hz.2]
    · have h2 : dist x z < δ := by
        rw [Real.dist_eq, abs_lt]
        have := (le_max_right _ _).trans hx.1
        have := hx.2.trans (min_le_right _ _)
        constructor <;> linarith
      have h3 := h1 h2
      rw [Real.dist_eq, abs_lt] at h3
      linarith [h3.1]

theorem good_unit (hf : Dens f g) (hF : StrictMonoOn (prim f) (Icc 0 1)) (hc : 0 < c)
    (hC₀ : 0 < C₀) (hzero : ∀ z ∈ Icc (0:ℝ) 1, f z = 0 → PowerZero f g z) :
    Good f g c C₀ 0 1 := by
  choose δ hδ hgood using fun z : Icc (0:ℝ) 1 => good_local hf hF hc hC₀ hzero z.2
  obtain ⟨t, h0, hmono, ⟨m, hm⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one
    (c := fun z : Icc (0:ℝ) 1 => {x : Icc (0:ℝ) 1 | |(x:ℝ)-z| < δ z})
    (fun z => isOpen_lt (by fun_prop) continuous_const)
    (fun z _ => mem_iUnion.mpr ⟨z, by simp [hδ z]⟩)
  have h (i : ℕ) : Good f g c C₀ 0 (t i) := by
    induction i with
    | zero => rw [h0]; exact Good.refl hf c C₀ 0
    | succ i ih =>
      refine ih.join hf ?_
      obtain ⟨z, hz⟩ := hcov i
      have hle : t i ≤ t (i+1) := hmono (Nat.le_succ i)
      have h1 : |((t i:Icc (0:ℝ) 1):ℝ)-z| < δ z := hz ⟨le_rfl, hle⟩
      have h2 : |((t (i+1):Icc (0:ℝ) 1):ℝ)-z| < δ z := hz ⟨hle, le_rfl⟩
      rw [abs_lt] at h1 h2
      exact (hgood z).sub (max_le (t i).2.1 (by linarith [h1.1]))
        (le_min (t (i+1)).2.2 (by linarith [h2.2]))
  have := h m
  rwa [hm m le_rfl] at this

/-- The distribution function is strictly increasing. -/
theorem power_strict (hf : Dens f g) (hzero : ∀ z ∈ Icc (0:ℝ) 1, f z = 0 → PowerZero f g z) :
    StrictMonoOn (prim f) (Icc 0 1) := by
  intro x hx y hy hxy
  by_cases h0 : f x = 0
  · obtain ⟨α, c', C, r₀, hα, -, hc', hr₀, h1, -⟩ := hzero x hx h0
    let d := min r₀ ((y-x)/2)
    have hd : 0 < d := lt_min hr₀ (by linarith)
    have hd2 : d ≤ (y-x)/2 := min_le_right _ _
    have h2 := (h1 (x+d) ⟨by linarith [hx.1], by linarith [hy.2]⟩ (by
      rw [add_sub_cancel_left, abs_of_pos hd]; exact min_le_left _ _)).1
    rw [add_sub_cancel_left, abs_of_pos hd] at h2
    have h3 : 0 < f (x+d) := lt_of_lt_of_le (by positivity) h2
    exact (hf.mono (by linarith)).trans_lt (hf.prim_lt (show x+d < y by linarith) (.inl h3))
  · exact hf.prim_lt hxy (.inl ((hf.nonneg x).lt_of_ne' h0))

/-- **The upper bound for densities with zeros.** -/
theorem max_upper_zero (hf : Dens f g)
    (hzero : ∀ z ∈ Icc (0:ℝ) 1, f z = 0 → PowerZero f g z) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ C₀*(n:ℝ)^(3/4:ℝ) →
      ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  have := hf.prob
  have hF := power_strict hf hzero
  obtain ⟨c, A, hc, hA, hlev⟩ := level_bound_zero
  obtain ⟨D, hD, hgood⟩ := good_unit hf hF hc hC₀ hzero
  obtain ⟨Q, hQ, hlog⟩ := log_order
  obtain ⟨N, hN⟩ := exists_nat_ge (C₀^4)
  refine ⟨(A+31)*Q+3*D+N, by positivity, fun n G hG hGn => ?_⟩
  have hint := (counts_integrable hf n G).2
  have hle : ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ≤ n := by
    refine (integral_mono hint (integrable_const (n:ℝ)) fun X => (counts_range f G X).2.2).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine hle.trans ?_
    rw [Nat.cast_zero]
    positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hG1 : (1:ℝ) ≤ G := (one_le_rpow hn1 (by norm_num)).trans hG
  have hG0 : 0 < G := by exact_mod_cast hG1
  change _ ≤ ((A+31)*Q+3*D+N)*gridOrder n G
  have hJ1 : 1 ≤ gridOrder n G := one_le_mul_of_one_le_of_one_le
    (one_le_rpow hn1 (by norm_num)) (one_le_rpow hG1 (by norm_num))
  have hJ0 : 0 ≤ gridOrder n G := by linarith
  rcases le_total n N with hnN | hnN
  · have h1 : (n:ℝ) ≤ N := by exact_mod_cast hnN
    have h2 : 0 ≤ ((A+31)*Q+3*D)*gridOrder n G := by positivity
    have h3 : (N:ℝ) ≤ N*gridOrder n G := le_mul_of_one_le_right (Nat.cast_nonneg N) hJ1
    linarith
  have hGle : G ≤ n := by
    have h1 : C₀ ≤ (n:ℝ)^(1/4:ℝ) := by
      have h2 : C₀^4 ≤ n := hN.trans (by exact_mod_cast hnN)
      calc C₀ = (C₀^4)^(1/4:ℝ) := by rw [← rpow_natCast, ← rpow_mul hC₀.le]; norm_num
        _ ≤ _ := by gcongr
    have h2 : (G:ℝ) ≤ n := by
      calc (G:ℝ) ≤ (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) := hGn.trans (by gcongr)
        _ = n := by rw [← rpow_add hn']; norm_num
    exact_mod_cast h2
  have hlog0 := log_natCast_nonneg n
  have h16 : (1:ℝ) ≤ 32*((G:ℝ)*(n+1)) := by nlinarith
  obtain ⟨K, hK1, hK2⟩ := log_power h16
  have hK : (K:ℝ) ≤ 10*(1+log n) := by
    have h1 : 32*((G:ℝ)*(n+1)) ≤ 2^6*(n:ℝ)^2 := by
      have : (G:ℝ) ≤ n := by exact_mod_cast hGle
      nlinarith
    have h2 := log_le_log (by linarith) h1
    have e : log (2^6*(n:ℝ)^2) = 6*log 2 + 2*log n := by
      rw [log_mul (by norm_num) (by positivity), log_pow, log_pow]; push_cast; ring
    rw [e] at h2
    linarith [log_two_lt_d9]
  have hK16 : 32*((G:ℝ)*(n+1)) ≤ 16^K :=
    hK1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) K)
  obtain ⟨Z, hZ, hZ0, hZm, hZa⟩ := hlev hf hF G n K hG0 hn hGle hK16
  obtain ⟨V, hV, hV0, hVm, hVa⟩ := hgood n G K hG0 hn hG hGn hK
  obtain ⟨E, hE, hEp, hEc⟩ := calm_event hf hG0 hGle
  let W : (Fin n → ℝ) → ℝ := E.indicator fun _ => (n:ℝ)
  have hW : Integrable W (iidLaw (densLaw f) n) := (integrable_const _).indicator hE
  have hW0 (X) : 0 ≤ W X := indicator_nonneg (fun _ _ => Nat.cast_nonneg n) X
  have hWm : ∫ X, W X ∂iidLaw (densLaw f) n ≤ 1 := by
    simp only [W]
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul]
    calc _ ≤ 1/(n:ℝ)*n := by gcongr
      _ = 1 := by field_simp
  have h1 : Integrable (fun X => Z X + 3*V X) (iidLaw (densLaw f) n) := hZ.add (hV.const_mul 3)
  have h2 : Integrable (fun X => Z X + 3*V X + W X) (iidLaw (densLaw f) n) := h1.add hW
  have h3 : ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ≤
      ∫ X, (Z X + 3*V X + W X + 3*K) ∂iidLaw (densLaw f) n := by
    refine integral_mono_ae hint (h2.add (integrable_const _)) ?_
    filter_upwards [hZa, hVa] with X hZX hVX
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
    have p1 := hZ0 X
    have p2 := hV0 X
    by_cases hXE : X ∈ E
    · have h4 : W X = n := indicator_of_mem hXE _
      have h5 := (counts_range f G X).2.2
      change gridMaxOf f G X ≤ Z X + 3*V X + W X + 3*K
      linarith
    · obtain ⟨B, hB, hmax, hfull⟩ := full_minimizer hf.cont X hn hG0
      obtain ⟨m, k, s⟩ := hB.1.gridSeq hG0
      have h4 := hZX B hB m k s
      have h5 := hVX (hEc X hXE) B hB m k s (hfull m k s)
      have h6 : (occupied X B:ℝ) ≤ m := by exact_mod_cast s.occupied_le X
      have h7 : ∑ j ∈ Finset.range (m-1), locLev f g c n G K (k j) (k (j+2)) ≤
          K + ∑ j ∈ pairsIn 0 1 G m k, locLev f g c n G K (k j) (k (j+2)) := by
        have hsub : Finset.range (m-1) ⊆ {0} ∪ pairsIn 0 1 G m k := by
          intro j hj
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hj0, by positivity, ?_⟩)
            have h8 := Finset.mem_range.mp hj
            have h9 := s.le_of_le (show j+2 ≤ m by omega) le_rfl
            rw [s.last] at h9
            exact (div_le_one (by positivity)).mpr (by exact_mod_cast h9)
        refine (Finset.sum_le_sum_of_subset hsub).trans ?_
        refine le_trans (Nat.le_add_right _ _) ((Finset.sum_union_inter (s₁ := {0})
          (s₂ := pairsIn 0 1 G m k)).le.trans (Nat.add_le_add_right ?_ _))
        rw [Finset.sum_singleton]; exact locLev_le _ _ _ _ _ _ _ _
      have h8 : ((∑ j ∈ Finset.range (m-1), locLev f g c n G K (k j) (k (j+2)) : ℕ):ℝ) ≤
          K + (∑ j ∈ pairsIn 0 1 G m k, locLev f g c n G K (k j) (k (j+2)) : ℕ) := by
        exact_mod_cast h7
      have h9 := hW0 X
      change gridMaxOf f G X ≤ Z X + 3*V X + W X + 3*K
      rw [hmax]
      linarith
  refine h3.trans ?_
  rw [integral_add h2 (integrable_const _), integral_add h1 hW, integral_add hZ (hV.const_mul 3),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have h4 := hlog n G hG0 hn hG
  have h5 : 1+log n ≤ (1+log n)^5 := le_self_pow₀ (by linarith) (by norm_num)
  have h6 : 1+log n ≤ Q*gridOrder n G := h5.trans h4
  have h7 : (A+31)*(1+log n) ≤ (A+31)*(Q*gridOrder n G) := by gcongr
  have h8 : 0 ≤ (N:ℝ)*gridOrder n G := by positivity
  linarith

end OracleCount.GridH1

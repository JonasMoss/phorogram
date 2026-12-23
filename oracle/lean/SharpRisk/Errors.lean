module

public import SharpRisk.Window
public import SharpRisk.Squares
public import SharpRisk.Scales

/-! # Expected count errors in a block

`block_errors` is Lemma 8 of the note. It gives random bounds for the two count errors that the
block comparison needs. The error ω of single cells is small when the cells are fine. The error R
at the four base points grows like the square root of the block length. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

/-- A square root has at most the root of the mean. -/
theorem mean_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {K : α → ℝ} (hi : Integrable K μ) (h0 : ∀ x, 0 ≤ K x) {M a : ℝ} (ha : 0 ≤ a)
    (h : ∫ x, K x ∂μ ≤ M*a^2) :
    Integrable (fun x => √(K x)) μ ∧ ∫ x, √(K x) ∂μ ≤ √M*a := by
  have hs : Integrable (fun x => √(K x)) μ := by
    refine (hi.add (integrable_const 1)).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hi.1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    nlinarith [Real.sq_sqrt (h0 x), sq_nonneg (√(K x) - 1)]
  refine ⟨hs, ?_⟩
  set c := ∫ x, √(K x) ∂μ
  have h1 : ∫ x, 2*c*√(K x) ∂μ ≤ ∫ x, (K x + c^2) ∂μ :=
    integral_mono (hs.const_mul _) (hi.add (integrable_const _)) fun x => by
      change 2*c*√(K x) ≤ K x + c^2
      nlinarith [Real.sq_sqrt (h0 x), sq_nonneg (√(K x) - c)]
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const, probReal_univ,
    one_smul] at h1
  rw [← Real.sqrt_sq ha, ← Real.sqrt_mul' _ (sq_nonneg a)]
  refine Real.le_sqrt_of_sq_le ?_
  linarith [show 2*c*c = 2*c^2 by ring]

/-- The density is bounded by its energy. -/
theorem dens_sup {f g : ℝ → ℝ} (hD : Dens f g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    f x ≤ 2 + ∫ x in (0:ℝ)..1, g x ^ 2 := by
  set γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hγ : 0 ≤ γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have h1 : ∀ y ∈ Icc (0:ℝ) 1, f x - (1+γ)/2 ≤ f y := fun y hy => by
    have := incr_sq hD hx hy
    rw [sub_zero, one_mul] at this
    nlinarith [sq_nonneg (f x - f y - 1)]
  have h2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one intervalIntegrable_const
    (hD.cont.intervalIntegrable _ _) h1
  rw [hD.mass, intervalIntegral.integral_const, sub_zero, one_smul] at h2
  linarith

theorem dens_mass_le {f g : ℝ → ℝ} (hD : Dens f g) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : prim f r - prim f l ≤ (2 + ∫ x in (0:ℝ)..1, g x ^ 2)*(r-l) := by
  rw [prim_sub hD.cont]
  have := intervalIntegral.integral_mono_on (μ := volume) hlr (hD.cont.intervalIntegrable _ _)
    intervalIntegrable_const fun x hx => dens_sup hD (x := x) ⟨hl.trans hx.1, hx.2.trans hr⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- The conclusion of `window_pairs` with a given constant. -/
def WindowBound (M : ℝ) : Prop := ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
      (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M * (n * (prim f q - prim f p) + 1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^4 ≤ K X

section
variable {M : ℝ} {f g : ℝ → ℝ} {n N T k J : ℕ}

/-- A window inside a block, with its mass replaced by S times a bound for the length. -/
theorem WindowBound.block (hM : WindowBound M) (hM0 : 0 ≤ M) (hD : Dens f g) (hn : 2 ≤ n)
    (hJ : J < N) (hN : 2*(2 + ∫ x in (0:ℝ)..1, g x ^ 2) ≤ N) {p q w : ℝ} (hp : (J:ℝ)/N ≤ p)
    (hpq : p ≤ q) (hq : q ≤ ((J:ℝ)+1)/N) (hw : q - p ≤ w) :
    ∃ K : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
      (∫ X, K X ∂iidLaw (densLaw f) n) ≤
        M * (n * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)*w) + 1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^2 ≤ √(K X) := by
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  have hS : 0 ≤ S := add_nonneg zero_le_two
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hp0 : 0 ≤ p := (by positivity : (0:ℝ) ≤ (J:ℝ)/N).trans hp
  have hq1 := hq.trans (block_end_le hJ)
  have h1 := dens_mass_le hD hp0 hpq hq1
  have h2 : q - p ≤ 1/N := by
    have : ((J:ℝ)+1)/N = (J:ℝ)/N + 1/N := by ring
    linarith
  have h3 : prim f q - prim f p ≤ 1/2 := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hS).trans ?_)
    rw [mul_one_div, div_le_iff₀ hN0]; linarith
  obtain ⟨K, -, h0, hi, he, h⟩ := hM f g hD n hn p q hp0 hpq hq1 h3
  refine ⟨K, h0, hi, he.trans ?_, ?_⟩
  · have h4 : prim f q - prim f p ≤ S*w := h1.trans (mul_le_mul_of_nonneg_left hw hS)
    have h5 : 0 ≤ prim f q - prim f p := sub_nonneg.mpr (hD.mono hpq)
    gcongr
  · filter_upwards [h] with X hX l r hl hlr hr
    refine Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_ (hX l r hl hlr hr))
    ring

/-- The error of single cells. -/
theorem cell_errors (hM : WindowBound M) (hM0 : 0 ≤ M) (hD : Dens f g) (hn : 2 ≤ n)
    (hJ : J < N) (hN : 2*(2 + ∫ x in (0:ℝ)..1, g x ^ 2) ≤ N) (hT : 0 < T) (hk : 0 < k) :
    ∃ ω : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ ω X) ∧ Integrable ω (iidLaw (densLaw f) n) ∧
      (∫ X, ω X ∂iidLaw (densLaw f) n) ≤
        √(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k + (N:ℝ)*T/n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i < T*k,
        ∀ y ∈ Icc (node N (T*k) J i) (node N (T*k) J (i+1)),
          (n * massErr f X (node N (T*k) J i) y)^2 * (N*T) / n ≤ ω X := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hS : 0 ≤ 2 + ∫ x in (0:ℝ)..1, g x ^ 2 := add_nonneg zero_le_two
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)
  have H : ∀ i ∈ Finset.range (T*k), _ := fun i hi =>
    hM.block hM0 hD hn hJ hN (w := 1/((N:ℝ)*(T*k))) (node_ge_first N (T*k) J i)
      (node_mono N (T*k) J (Nat.le_succ i)) (node_le_last hm (Finset.mem_range.mp hi) N J)
      (by rw [node_sub]; push_cast; rw [add_sub_cancel_left])
  choose! K h0 hi he h using H
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  let L (X : Fin n → ℝ) : ℝ := ∑ i ∈ Finset.range (T*k), K i X
  have hL0 (X) : 0 ≤ L X := Finset.sum_nonneg fun i hi => h0 i hi X
  have hLi : Integrable L (iidLaw (densLaw f) n) := integrable_finsetSum _ hi
  have hLe : ∫ X, L X ∂iidLaw (densLaw f) n ≤ (M*T*k) * (n * (S*(1/((N:ℝ)*(T*k)))) + 1)^2 := by
    unfold L
    rw [integral_finsetSum _ hi]
    refine (Finset.sum_le_sum he).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  obtain ⟨s1, s2⟩ := mean_sqrt hLi hL0 (by positivity) hLe
  refine ⟨fun X => (N:ℝ)*T/n*√(L X), fun X => by positivity, s1.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left s2 (by positivity)).trans_eq ?_
    field_simp
  · filter_upwards [(eventually_all_finset _).mpr h] with X hX i hi y hy
    have hi' := Finset.mem_range.mpr hi
    have h1 := (hX i hi' _ y le_rfl hy.1 hy.2).trans (Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun i => K i X) (fun i hi => h0 i hi X) hi'))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (N:ℝ)*T/n)
    refine le_of_eq_of_le ?_ h2
    ring

/-- The error at one base point, over all distances of at least one unit. -/
theorem base_error (hM : WindowBound M) (hM0 : 0 ≤ M) (hD : Dens f g) (hn : 2 ≤ n)
    (hJ : J < N) (hN : 2*(2 + ∫ x in (0:ℝ)..1, g x ^ 2) ≤ N) (hT : 0 < T) (hk : 0 < k)
    {b : ℕ} (hb : b ≤ T*k) :
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤
        √M * (3*(n*((2 + ∫ x in (0:ℝ)..1, g x ^ 2)*(√T/((N:ℝ)*T)))) + 2) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i ≤ T*k, ∀ j ≤ T*k, (i = b ∨ j = b) → i+k ≤ j →
        (n * massErr f X (node N (T*k) J i) (node N (T*k) J j))^2 * k / ((j:ℝ)-i) ≤ V X := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hs : 0 < √(T:ℝ) := Real.sqrt_pos.mpr hT0
  have hs1 : 1 ≤ √(T:ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT1
  have hs2 : √(T:ℝ)*√T = T := Real.mul_self_sqrt hT0.le
  have hS : 0 ≤ 2 + ∫ x in (0:ℝ)..1, g x ^ 2 := add_nonneg zero_le_two
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)
  let w := √T/((N:ℝ)*T)
  have hw : 0 < w := by positivity
  have b0 := node_ge_first N (T*k) J b
  have b1 := node_le_last hm hb N J
  have hJN : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := b0.trans b1
  obtain ⟨K, h0, hi, he, h⟩ := hM.block hM0 hD hn hJ hN (w := 2*w)
    (p := max ((J:ℝ)/N) (node N (T*k) J b - w)) (q := min (((J:ℝ)+1)/N) (node N (T*k) J b + w))
    (le_max_left _ _)
    ((max_le b0 (by linarith)).trans (le_min b1 (by linarith))) (min_le_left _ _)
    (by linarith [le_max_right ((J:ℝ)/N) (node N (T*k) J b - w),
      min_le_right (((J:ℝ)+1)/N) (node N (T*k) J b + w)])
  obtain ⟨Q, q0, qi, qe, q⟩ := hM.block hM0 hD hn hJ hN (w := 1/N) le_rfl hJN le_rfl
    (by rw [add_div, add_sub_cancel_left])
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  obtain ⟨s1, s2⟩ := mean_sqrt hi h0 (by positivity) he
  obtain ⟨t1, t2⟩ := mean_sqrt qi q0 (by positivity) qe
  refine ⟨fun X => √(K X) + √(Q X)/√T, fun X => by positivity, s1.add (t1.div_const _), ?_, ?_⟩
  · rw [integral_add s1 (t1.div_const _), integral_div]
    have h1 : (∫ X, √(Q X) ∂iidLaw (densLaw f) n)/√T ≤ √M*(n*(S*w) + 1) := by
      rw [div_le_iff₀ hs]
      refine t2.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have : (n:ℝ)*(S*w)*√T = n*(S*(1/N)) := by
        unfold w
        rw [show (n:ℝ)*(S*(√T/((N:ℝ)*T)))*√T = n*S*(√T*√T)/(N*T) by ring, hs2]
        field_simp
      linarith
    refine (add_le_add s2 h1).trans_eq ?_
    change _ = √M*(3*(n*(S*w)) + 2)
    ring
  · filter_upwards [h, q] with X hX qX i hi j hj hij hik
    have hv : (0:ℝ) < (j:ℝ)-i := by
      rw [sub_pos]; exact_mod_cast (show i < j by omega)
    have hv1 : (k:ℝ) ≤ (j:ℝ)-i := by
      have : (i:ℝ)+k ≤ j := by exact_mod_cast hik
      linarith
    have hle := node_mono N (T*k) J (show i ≤ j by omega)
    have hi0 := node_ge_first N (T*k) J i
    have hj1 := node_le_last hm hj N J
    have p1 : 0 ≤ √(K X) := Real.sqrt_nonneg _
    have p2 : 0 ≤ √(Q X) := Real.sqrt_nonneg _
    change _ ≤ √(K X) + √(Q X)/√T
    rw [mul_div_assoc]
    rcases le_or_gt ((j:ℝ)-i) (√T*k) with hc | hc
    · have hd : node N (T*k) J j - node N (T*k) J i ≤ w := by
        rw [node_sub]; push_cast
        calc ((j:ℝ)-i)/((N:ℝ)*(T*k)) ≤ (√T*k)/((N:ℝ)*(T*k)) := by gcongr
          _ = w := by unfold w; field_simp
      have h1 := hX (node N (T*k) J i) (node N (T*k) J j)
        (max_le hi0 (by rcases hij with rfl | rfl <;> linarith)) hle
        (le_min hj1 (by rcases hij with rfl | rfl <;> linarith))
      have h2 := mul_le_mul h1 ((div_le_one hv).mpr hv1) (by positivity) p1
      have : 0 ≤ √(Q X)/√T := by positivity
      linarith
    · have h1 := qX (node N (T*k) J i) (node N (T*k) J j) hi0 hle hj1
      have h3 : (k:ℝ)/((j:ℝ)-i) ≤ 1/√T := by
        rw [div_le_div_iff₀ hv hs]; linarith
      have h2 := mul_le_mul h1 h3 (by positivity) p2
      rw [mul_one_div] at h2
      linarith

/-- Lemma 8 for one block of a fine enough division. -/
theorem block_errors_at (hM : WindowBound M) (hM0 : 0 ≤ M) (hD : Dens f g) (hn : 2 ≤ n)
    (hJ : J < N) (hN : 2*(2 + ∫ x in (0:ℝ)..1, g x ^ 2) ≤ N) (hT : 0 < T) (hk : 0 < k) :
    ∃ ω R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ ω X) ∧ (∀ X, 0 ≤ R X) ∧
      Integrable ω (iidLaw (densLaw f) n) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∀ᵐ X ∂iidLaw (densLaw f) n, BlockBounds f X N T k J (ω X) (R X)) ∧
      (∫ X, ω X ∂iidLaw (densLaw f) n) ≤
        √(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k + (N:ℝ)*T/n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((N:ℝ)*T/n)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hS : 0 ≤ 2 + ∫ x in (0:ℝ)..1, g x ^ 2 := add_nonneg zero_le_two
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)
  obtain ⟨ω, w0, wi, we, w⟩ := cell_errors (k := k) hM hM0 hD hn hJ hN hT hk
  let s : Finset ℕ := {0, k, T*k-k, T*k}
  have hs : ∀ b ∈ s, b ≤ T*k := fun b hb => by
    have : k ≤ T*k := Nat.le_mul_of_pos_left _ hT
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hb
    omega
  have H : ∀ b ∈ s, _ := fun b hb => base_error hM hM0 hD hn hJ hN hT hk (hs b hb)
  choose! V v0 vi ve v using H
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  let R (X : Fin n → ℝ) : ℝ := 4*((N:ℝ)*T/n)*∑ b ∈ s, V b X
  have hc : 0 ≤ 4*((N:ℝ)*T/n) := by positivity
  refine ⟨ω, R, w0, fun X => mul_nonneg hc (Finset.sum_nonneg fun b hb => v0 b hb X), wi,
    (integrable_finsetSum _ vi).const_mul _, ?_, we, ?_⟩
  · filter_upwards [w, (eventually_all_finset _).mpr v] with X h1 h2
    refine ⟨h1, fun b hb i hi j hj hij hik => ?_⟩
    have h3 := (h2 b hb i hi j hj hij hik).trans
      (Finset.single_le_sum (f := fun b => V b X) (fun b hb => v0 b hb X) hb)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (N:ℝ)*T/n)
    have h5 : R X/4 = (N:ℝ)*T/n*∑ b ∈ s, V b X := by unfold R; ring
    rw [h5]
    refine le_of_eq_of_le ?_ h4
    rw [div_mul_div_comm]
    congr 1; ring
  · unfold R
    rw [integral_const_mul, integral_finsetSum _ vi]
    let A := √M * (3*(n*(S*(√T/((N:ℝ)*T)))) + 2)
    have hA : 0 ≤ A := by positivity
    have h1 : ∑ b ∈ s, ∫ X, V b X ∂iidLaw (densLaw f) n ≤ 4*A := by
      refine (Finset.sum_le_sum ve).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_four) hA
    refine (mul_le_mul_of_nonneg_left h1 hc).trans_eq ?_
    unfold A
    field_simp
    ring

end

/-- **Expected errors.** For large n both errors of the block comparison have small means. -/
theorem block_errors : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ T k : ℕ, 5 ≤ T → 0 < k →
    ∀ᶠ n : ℕ in atTop, ∀ J < blocks T n, ∃ ω R : (Fin n → ℝ) → ℝ,
      (∀ X, 0 ≤ ω X) ∧ (∀ X, 0 ≤ R X) ∧
      Integrable ω (iidLaw (densLaw f) n) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∀ᵐ X ∂iidLaw (densLaw f) n, BlockBounds f X (blocks T n) T k J (ω X) (R X)) ∧
      (∫ X, ω X ∂iidLaw (densLaw f) n) ≤
        √(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k + (blocks T n:ℝ)*T/n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n)) := by
  obtain ⟨M, hM, h⟩ := window_pairs
  refine ⟨M, hM, fun f g hD T k hT hk => ?_⟩
  have hT0 : 0 < T := by omega
  filter_upwards [eventually_ge_atTop 2, (tendsto_natCast_atTop_atTop.comp
    (blocks_atTop hT0)).eventually_ge_atTop (2*(2 + ∫ x in (0:ℝ)..1, g x ^ 2))] with n hn hN J hJ
  exact block_errors_at h (by linarith) hD hn hJ hN hT0 hk

end OracleCount.SharpRisk

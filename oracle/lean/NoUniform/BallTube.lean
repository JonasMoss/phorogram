module

public import NoUniform.Tube
import Mathlib.Tactic

/-! # The count errors on an interval

Two bounds for the empirical distribution function. The largest error on [0,1] has a mean square of
order 1/n. Around a point x of a short interval on which the density is at most two, the error stays
in the tube of `exists_tube` with probability at least 1/2. No constant depends on the density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open SharpRisk

/-- **The largest count error** of an interval in [0,1]. -/
theorem sup_err : ∃ C : ℝ, 0 < C ∧ ∀ f g : ℝ → ℝ, Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∃ K : (Fin n → ℝ) → ℝ, Integrable K (iidLaw (densLaw f) n) ∧
      ∫ X, K X ∂iidLaw (densLaw f) n ≤ C/n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → massErr f X p q ^ 2 ≤ K X := by
  obtain ⟨M, hM, hw⟩ := window_pairs
  refine ⟨2*(1+M), by linarith, fun f g hD n hn2 => ?_⟩
  have := hD.prob
  have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨z, hz, hz1⟩ : (1/2:ℝ) ∈ prim f '' Icc 0 1 := by rw [hD.image]; norm_num
  obtain ⟨K, -, a2, a3, a4, a5⟩ := hw f g hD n hn2 0 z le_rfl hz.1 hz.2 (by
    rw [hz1, prim_zero]; norm_num)
  obtain ⟨L, -, b2, b3, b4, b5⟩ := hw f g hD n hn2 z 1 hz.1 hz.2 le_rfl (by
    rw [hz1, hD.prim_one]; norm_num)
  rw [hz1, prim_zero] at a4
  rw [hz1, hD.prim_one] at b4
  have hsq : M*(n*(1/2) + 1)^2 ≤ M*n^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith)
  refine ⟨fun X => (2*n + (K X + L X)/n)/n^2,
    ((integrable_const _).add ((a3.add b3).div_const _)).div_const _, ?_, ?_⟩
  · have e1 := integral_add (integrable_const (μ := iidLaw (densLaw f) n) (2*(n:ℝ)))
      ((a3.add b3).div_const (n:ℝ))
    have e2 := integral_add a3 b3
    simp only [Pi.add_apply] at e1 e2
    rw [integral_div, e1, integral_div, e2, integral_const, probReal_univ, one_smul,
      div_le_div_iff₀ (by positivity) hn0]
    have h1 : ((∫ X, K X ∂iidLaw (densLaw f) n) + ∫ X, L X ∂iidLaw (densLaw f) n)/n ≤ 2*M*n := by
      rw [div_le_iff₀ hn0]; norm_num at a4 b4 hsq ⊢; linarith
    have := mul_le_mul_of_nonneg_right h1 hn0.le
    linarith
  filter_upwards [a5, b5] with X hX hY p q hp hpq hq
  have root (e k : ℝ) (h : (n*e)^4 ≤ k) : 2*(n*e)^2 ≤ n + k/n := by
    have h1 : k/n*n = k := by field_simp
    have h2 : 0 ≤ ((n*e)^2 - n)^2/n := by positivity
    have h3 : ((n*e)^2 - n)^2/n = (n*e)^4/n - 2*(n*e)^2 + n := by field_simp; ring
    have := div_le_div_of_nonneg_right h hn0.le
    linarith
  have hK := div_nonneg (a2 X) hn0.le
  have hL := div_nonneg (b2 X) hn0.le
  rw [le_div_iff₀ (by positivity), add_div]
  rcases le_total q z with h | h
  · linarith [root _ _ (hX p q hp hpq h), sq_nonneg (n*massErr f X p q)]
  rcases le_total z p with h' | h'
  · linarith [root _ _ (hY p q h' hpq hq), sq_nonneg (n*massErr f X p q)]
  have h1 := root _ _ (hX p z hp h' le_rfl)
  have h2 := root _ _ (hY z q le_rfl h hq)
  have e : massErr f X p q = massErr f X p z + massErr f X z q := by
    rw [massErr_cdf f X hpq, massErr_cdf f X h', massErr_cdf f X h]; ring
  rw [e]
  nlinarith [sq_nonneg (n*massErr f X p z - n*massErr f X z q)]

/-- Mass of an interval on which the density is at most two. -/
theorem mass_le_on {f g : ℝ → ℝ} (hD : Dens f g) {p q : ℝ} (h : p ≤ q)
    (h2 : ∀ x ∈ Icc p q, f x ≤ 2) : prim f q - prim f p ≤ 2*(q-p) := by
  rw [prim_sub hD.cont]
  refine (intervalIntegral.integral_mono_on h (hD.cont.intervalIntegrable _ _)
    intervalIntegrable_const h2).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **The tube on an interval.** -/
theorem exists_tube_on : ∃ y₀ : ℝ, 32 ≤ y₀ ∧ ∀ b l : ℝ, 0 < b → b ≤ 1 → 0 < l → l ≤ 1 →
    ∀ n : ℕ, 2 ≤ n → n*(b^2*l^3) = 1 → ∀ f g : ℝ → ℝ, Dens f g → ∀ lo hi : ℝ, 0 ≤ lo → hi ≤ 1 →
      hi - lo ≤ 1/4 → (∀ x ∈ Icc lo hi, f x ≤ 2) → ∀ x ∈ Icc lo hi,
        ∃ G : Set (Fin n → ℝ), MeasurableSet G ∧ 1/2 ≤ (iidLaw (densLaw f) n).real G ∧
          ∀ᵐ X ∂iidLaw (densLaw f) n, X ∈ G → ∀ t ∈ Icc lo hi,
            |cdfErr f X t - cdfErr f X x| ≤ b*l^2*((y₀^3 + y₀^2*(|t-x|/l))/400) := by
  obtain ⟨M, hM, hw⟩ := window_pairs
  let C : ℝ := 72*400^4*M
  have hC : 0 < C := by positivity
  let y := 32 + 16*C
  have hy : 32 + 16*C ≤ y := le_rfl
  refine ⟨y, by linarith, fun b l hb hb1 hl hl1 n hn2 hn f g hD lo hi hlo hhi hJ hf2 x hx => ?_⟩
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  clear_value y
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnl : 1 ≤ n*l := by
    have h1 : b^2*l^2 ≤ 1 := by
      have := mul_le_mul (pow_le_one₀ hb.le hb1 (n := 2)) (pow_le_one₀ hl.le hl1 (n := 2))
        (by positivity) zero_le_one
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ n*l by positivity)
    linarith
  set N := (n:ℝ)*(b*l^2) with hNd
  have hN : 0 < N := by positivity
  have hN4 : N^4 = (n*l)^2 := by
    have : N^4 = (n*l)^2*(n*(b^2*l^3))^2 := by rw [hNd]; ring
    rw [this, hn]; ring
  have := hD.prob
  set P := iidLaw (densLaw f) n
  -- the number of scales
  obtain ⟨I, hI⟩ : ∃ I : ℕ, 1/4 < 2^I*l := by
    obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (1/4/l) (one_lt_two (α := ℝ))
    exact ⟨I, by rwa [div_lt_iff₀ hl] at hI⟩
  let w (i : ℕ) : ℝ := (y^3 + y^2*((2^i-1)/2))/400
  have hp2 (i : ℕ) : (1:ℝ) ≤ 2^i := one_le_pow₀ one_le_two
  have hs0 (i : ℕ) : 0 < 2^i*l := by positivity
  have hw0 (i : ℕ) : 0 < w i := by
    have : (0:ℝ) ≤ 2^i - 1 := by linarith [hp2 i]
    simp only [w]; positivity
  have hsum : ∑ i ∈ Finset.range (I+1), C/y^9*(1/2)^i ≤ 1/8 := by
    rw [← Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range (I+1), (1/2:ℝ)^i ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have : (0:ℝ) ≤ (1/2)^(I+1) := by positivity
      have e : ((1/2:ℝ)^(I+1) - 1)/(1/2 - 1) = 2*(1 - (1/2)^(I+1)) := by ring
      linarith
    have h2 : C/y^9 ≤ 1/16 := by
      have : y ≤ y^9 := le_self_pow₀ hy1 (by norm_num)
      rw [div_le_iff₀ (by positivity)]; linarith
    have := mul_le_mul h2 h1 (Finset.sum_nonneg fun i _ => by positivity) (by norm_num)
    linarith
  have hmean (i : ℕ) {m k : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 2*(2^i*l))
      (hk : k ≤ M*(n*m+1)^2) : k ≤ C/y^9*(1/2)^i*(N*w i)^4 := by
    have h1 : n*m + 1 ≤ 3*2^i*(n*l) := by
      have a1 := mul_le_mul_of_nonneg_left hm hn0.le
      have a2 := mul_le_mul_of_nonneg_right (hp2 i) (show 0 ≤ n*l by positivity)
      linarith
    have h2 : k ≤ M*(3*2^i*(n*l))^2 := hk.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h1 2) (by linarith))
    refine h2.trans ?_
    have h3 := width hy1 (hp2 i)
    have h4 : C/y^9*(1/2)^i*(y^9*(2^i)^3/8/400^4) ≤ C/y^9*(1/2)^i*(w i)^4 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [w, div_pow]
      exact div_le_div_of_nonneg_right h3 (by positivity)
    have h5 : C/y^9*(1/2)^i*(y^9*(2^i)^3/8/400^4) = 9*M*(2^i)^2 := by
      have : (1/2:ℝ)^i = 1/2^i := by rw [div_pow, one_pow]
      rw [this]; simp only [C]; field_simp; norm_num
    rw [h5] at h4
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (n*l)^2 by positivity)
    rw [mul_pow N, hN4]
    linarith
  have hr0 (i : ℕ) : 0 < (N*w i)^4 := by have := hw0 i; positivity
  -- windows on the right and on the left
  have r1 (i : ℕ) : x ≤ min hi (x+2^i*l) := le_min hx.2 (by linarith [hs0 i])
  have r2 (i : ℕ) := mass_le_on hD (r1 i) fun t ht =>
    hf2 t ⟨hx.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have l1 (i : ℕ) : max lo (x-2^i*l) ≤ x := max_le hx.1 (by linarith [hs0 i])
  have l2 (i : ℕ) := mass_le_on hD (l1 i) fun t ht =>
    hf2 t ⟨(le_max_left _ _).trans ht.1, ht.2.trans hx.2⟩
  choose KR hR1 hR2 hR3 hR4 hR5 using fun i => hw f g hD n hn2 x (min hi (x+2^i*l))
    (hlo.trans hx.1) (r1 i) ((min_le_left _ _).trans hhi)
    (by linarith [r2 i, min_le_left hi (x+2^i*l), hx.1])
  choose KL hL1 hL2 hL3 hL4 hL5 using fun i => hw f g hD n hn2 (max lo (x-2^i*l)) x
    (hlo.trans (le_max_left _ _)) (l1 i) (hx.2.trans hhi)
    (by linarith [l2 i, le_max_left lo (x-2^i*l), hx.2])
  obtain ⟨mR, pR⟩ := all_small (P := P) (Finset.range (I+1)) (K := KR) (r := fun i => (N*w i)^4)
    (δ := fun i => C/y^9*(1/2)^i) (fun i _ => hR1 i) (fun i _ => hR2 i) (fun i _ => hR3 i)
    (fun i _ => hr0 i) fun i _ =>
      hmean i (sub_nonneg.mpr (hD.mono (r1 i)))
        (by linarith [r2 i, min_le_right hi (x+2^i*l)]) (hR4 i)
  obtain ⟨mL, pL⟩ := all_small (P := P) (Finset.range (I+1)) (K := KL) (r := fun i => (N*w i)^4)
    (δ := fun i => C/y^9*(1/2)^i) (fun i _ => hL1 i) (fun i _ => hL2 i) (fun i _ => hL3 i)
    (fun i _ => hr0 i) fun i _ =>
      hmean i (sub_nonneg.mpr (hD.mono (l1 i)))
        (by linarith [l2 i, le_max_right lo (x-2^i*l)]) (hL4 i)
  refine ⟨_, mR.inter mL, ?_, ?_⟩
  · have a1 := measureReal_union_add_inter (μ := P)
      (s := {ω | ∀ i ∈ Finset.range (I+1), KR i ω ≤ (N*w i)^4}) mL
    have a2 := measureReal_le_one (μ := P) (s := {ω | ∀ i ∈ Finset.range (I+1), KR i ω ≤ (N*w i)^4}
      ∪ {ω | ∀ i ∈ Finset.range (I+1), KL i ω ≤ (N*w i)^4})
    linarith
  filter_upwards [ae_all_iff.mpr hR5, ae_all_iff.mpr hL5] with X hXR hXL hG t ht
  obtain ⟨gR, gL⟩ := hG
  have root {u r : ℝ} (hr : 0 ≤ r) (h : u^4 ≤ r^4) : |u| ≤ r :=
    (pow_le_pow_iff_left₀ (abs_nonneg u) hr (by norm_num : 4 ≠ 0)).mp
      (by rwa [Even.pow_abs (by decide)])
  refine le_of_mul_le_mul_left ?_ hn0
  rw [← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]
  obtain ⟨i, hi, hi1, hi2⟩ : ∃ i < I+1, |t-x| ≤ 2^i*l ∧ (2^i-1)/2 ≤ |t-x|/l := by
    classical
    have hI' : |t-x| ≤ 2^I*l := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]
    have hex : ∃ i, |t-x| ≤ 2^i*l := ⟨I, hI'⟩
    refine ⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex hI'), Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | k
    · simp only [pow_zero, sub_self, zero_div]; positivity
    · have := not_le.mp (Nat.find_min hex (show k < Nat.find hex by omega))
      rw [le_div_iff₀ hl, pow_succ]; linarith
  have h1 : |n*(cdfErr f X t - cdfErr f X x)| ≤ N*w i := by
    refine root (mul_nonneg hN.le (hw0 i).le) ?_
    rcases le_total x t with h | h
    · rw [← massErr_cdf f X h]
      rw [abs_of_nonneg (by linarith)] at hi1
      exact (hXR i x t le_rfl h (le_min ht.2 (by linarith))).trans
        (gR i (Finset.mem_range.mpr hi))
    · rw [← Even.neg_pow (by decide), ← mul_neg, neg_sub, ← massErr_cdf f X h]
      rw [abs_of_nonpos (by linarith)] at hi1
      exact (hXL i t x (max_le ht.1 (by linarith)) h le_rfl).trans
        (gL i (Finset.mem_range.mpr hi))
  have h2 : w i ≤ (y^3 + y^2*(|t-x|/l))/400 := by
    have := mul_le_mul_of_nonneg_left hi2 (sq_nonneg y)
    simp only [w]; linarith
  have := mul_le_mul_of_nonneg_left h2 hN.le
  rw [hNd] at this h1
  linarith

end OracleCount.NoUniform

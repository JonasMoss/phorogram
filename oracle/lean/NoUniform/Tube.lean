module

public import SharpRisk.Window
public import SharpRisk.Squares
import Mathlib.Tactic

/-! # The count errors around a point

The error of the empirical distribution function around x stays in a tube that grows linearly, with
probability at least 1/2. If the tube is wide enough, this follows from the fourth moments on
windows whose lengths are powers of two. No constant depends on the density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open SharpRisk

/-- Finitely many bounds hold at the same time. -/
theorem all_small {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Finset ι) {K : ι → Ω → ℝ} {r δ : ι → ℝ} (hm : ∀ i ∈ F, Measurable (K i))
    (h0 : ∀ i ∈ F, ∀ ω, 0 ≤ K i ω) (hi : ∀ i ∈ F, Integrable (K i) P) (hr : ∀ i ∈ F, 0 < r i)
    (h : ∀ i ∈ F, ∫ ω, K i ω ∂P ≤ δ i * r i) :
    MeasurableSet {ω | ∀ i ∈ F, K i ω ≤ r i} ∧
      1 - ∑ i ∈ F, δ i ≤ P.real {ω | ∀ i ∈ F, K i ω ≤ r i} := by
  have hms : MeasurableSet {ω | ∀ i ∈ F, K i ω ≤ r i} := by
    have : {ω | ∀ i ∈ F, K i ω ≤ r i} = ⋂ i ∈ F, {ω | K i ω ≤ r i} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun i hi => measurableSet_le (hm i hi) measurable_const
  refine ⟨hms, ?_⟩
  have h1 : P.real {ω | ∀ i ∈ F, K i ω ≤ r i}ᶜ ≤ ∑ i ∈ F, δ i := by
    refine (measureReal_mono (s₂ := ⋃ i ∈ F, {ω | r i ≤ K i ω})
      (h₂ := measure_ne_top _ _) fun ω hω => ?_).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hiF => ?_))
    · simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨i, hi, hlt⟩ := hω
      exact mem_iUnion₂.mpr ⟨i, hi, hlt.le⟩
    · have := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (h0 i hiF)) (hi i hiF) (r i)).trans
        (h i hiF)
      rw [mul_comm] at this
      exact le_of_mul_le_mul_right this (hr i hiF)
  rw [measureReal_compl hms, probReal_univ] at h1
  linarith

/-- Mass of an interval under a density that is at most two. -/
theorem mass_le {f g : ℝ → ℝ} (hD : Dens f g) (h2 : ∀ x, f x ≤ 2) {p q : ℝ} (h : p ≤ q) :
    prim f q - prim f p ≤ 2*(q-p) := by
  rw [prim_sub hD.cont]
  refine (intervalIntegral.integral_mono_on h (hD.cont.intervalIntegrable _ _)
    intervalIntegrable_const fun x _ => h2 x).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The error of the empirical distribution function. -/
def cdfErr (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (t : ℝ) : ℝ := leftCDF X t - prim f t

theorem massErr_cdf (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) {p q : ℝ} (h : p ≤ q) :
    massErr f X p q = cdfErr f X q - cdfErr f X p := by
  rw [massErr, sampleMass_eq X h, cdfErr, cdfErr]; ring

/-- Two bounds for the width of the tube. -/
theorem width {y m : ℝ} (hy : 1 ≤ y) (hm : 1 ≤ m) :
    y^9*m^3/8 ≤ (y^3 + y^2*((m-1)/2))^4 := by
  set w := y^3 + y^2*((m-1)/2)
  have h1 : y^3 ≤ w := le_add_of_nonneg_right (by have : 0 ≤ m - 1 := by linarith
                                                  positivity)
  have h2 : y^2*(m/2) ≤ w := by
    have : y^2 ≤ y^3 := pow_le_pow_right₀ hy (by norm_num)
    have : 0 ≤ y^2 := sq_nonneg y
    simp only [w]; linarith
  have h3 : 0 ≤ y^2*(m/2) := by positivity
  calc y^9*m^3/8 = y^3*(y^2*(m/2))^3 := by ring
    _ ≤ w*w^3 := mul_le_mul h1 (pow_le_pow_left₀ h3 h2 3) (by positivity)
      (h3.trans h2)
    _ = _ := by ring

/-- **The tube.** -/
theorem exists_tube : ∃ y₀ : ℝ, 32 ≤ y₀ ∧ ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ ≤ 1/8 ∧ ∀ y b l : ℝ, y₀ ≤ y →
    0 < b → b ≤ 1 → 0 < l → l ≤ l₀ → ∀ n : ℕ, 2 ≤ n → n*(b^2*l^3) = 1 → ∀ f g : ℝ → ℝ, Dens f g →
      (∀ x, f x ≤ 2) → ∀ x ∈ Icc (0:ℝ) 1, ∃ G : Set (Fin n → ℝ), MeasurableSet G ∧
        1/2 ≤ (iidLaw (densLaw f) n).real G ∧ ∀ᵐ X ∂iidLaw (densLaw f) n, X ∈ G →
          ∀ t ∈ Icc (0:ℝ) 1, |cdfErr f X t - cdfErr f X x| ≤
            b*l^2*((y^3 + y^2*(|t-x|/l))/400) := by
  obtain ⟨M, hM, hw⟩ := window_pairs
  let C : ℝ := 72*400^4*M
  have hC : 0 < C := by positivity
  let C' : ℝ := 16*25600^4*M
  have hC' : 1 ≤ C' := by simp only [C']; linarith
  refine ⟨32 + 16*C, by linarith, 1/(8*C'), by positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith), fun y b l hy hb hb1 hl hl0 n hn2 hn f g hD
      hf2 x hx => ?_⟩
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hl8 : l ≤ 1/8 := hl0.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hnl : 1 ≤ n*l := by
    have h1 : b^2*l^2 ≤ 1 := by
      have := mul_le_mul (pow_le_one₀ hb.le hb1 (n := 2)) (pow_le_one₀ hl.le (by linarith) (n := 2))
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
  obtain ⟨I, hI1, hI2⟩ : ∃ I : ℕ, (∀ i < I, 2^i*l ≤ 1/4) ∧ 1/4 < 2^I*l := by
    have hex : ∃ I : ℕ, 1/4 < 2^I*l := by
      obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (1/4/l) (one_lt_two (α := ℝ))
      exact ⟨I, by rwa [div_lt_iff₀ hl] at hI⟩
    classical
    exact ⟨Nat.find hex, fun i hi => not_lt.mp (Nat.find_min hex hi), Nat.find_spec hex⟩
  let w (i : ℕ) : ℝ := (y^3 + y^2*((2^i-1)/2))/400
  have hp2 (i : ℕ) : (1:ℝ) ≤ 2^i := one_le_pow₀ one_le_two
  have hw0 (i : ℕ) : 0 < w i := by
    have : (0:ℝ) ≤ 2^i - 1 := by linarith [hp2 i]
    simp only [w]; positivity
  have hsum : ∑ i ∈ Finset.range I, C/y^9*(1/2)^i ≤ 1/8 := by
    rw [← Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range I, (1/2:ℝ)^i ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have : (0:ℝ) ≤ (1/2)^I := by positivity
      have e : ((1/2:ℝ)^I - 1)/(1/2 - 1) = 2*(1 - (1/2)^I) := by ring
      linarith
    have h2 : C/y^9 ≤ 1/16 := by
      have : y ≤ y^9 := le_self_pow₀ hy1 (by norm_num)
      rw [div_le_iff₀ (by positivity)]; linarith
    have := mul_le_mul h2 h1 (Finset.sum_nonneg fun i _ => by positivity) (by norm_num)
    linarith
  have hmean {i : ℕ} (hi : i < I) {m k : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 2*(2^i*l))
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
  have hR (i : ℕ) (hi : i < I) := hw f g hD n hn2 x (min 1 (x+2^i*l)) hx.1
    (le_min hx.2 (by linarith [show 0 < 2^i*l by positivity])) (min_le_left _ _) (by
      have := mass_le hD hf2 (le_min hx.2 (by linarith [show 0 < 2^i*l by positivity]) :
        x ≤ min 1 (x+2^i*l))
      linarith [min_le_right 1 (x+2^i*l), hI1 i hi])
  have hL (i : ℕ) (hi : i < I) := hw f g hD n hn2 (max 0 (x-2^i*l)) x (le_max_left _ _)
    (max_le hx.1 (by linarith [show 0 < 2^i*l by positivity])) hx.2 (by
      have := mass_le hD hf2 (max_le hx.1 (by linarith [show 0 < 2^i*l by positivity]) :
        max 0 (x-2^i*l) ≤ x)
      linarith [le_max_right 0 (x-2^i*l), hI1 i hi])
  have hQ (k : ℕ) (hk : k < 4) := hw f g hD n hn2 (k/4) ((k+1)/4) (by positivity) (by linarith) (by
      have : (k:ℝ)+1 ≤ 4 := by exact_mod_cast hk
      linarith) (by
      have := mass_le hD hf2 (show (k:ℝ)/4 ≤ (k+1)/4 by linarith)
      linarith)
  choose! KR hR1 hR2 hR3 hR4 hR5 using hR
  choose! KL hL1 hL2 hL3 hL4 hL5 using hL
  choose! KQ hQ1 hQ2 hQ3 hQ4 hQ5 using hQ
  obtain ⟨mR, pR⟩ := all_small (P := P) (Finset.range I) (K := KR) (r := fun i => (N*w i)^4)
    (δ := fun i => C/y^9*(1/2)^i) (fun i hi => hR1 i (Finset.mem_range.mp hi))
    (fun i hi => hR2 i (Finset.mem_range.mp hi)) (fun i hi => hR3 i (Finset.mem_range.mp hi))
    (fun i _ => hr0 i) fun i hi => by
      have hi := Finset.mem_range.mp hi
      have h1 : x ≤ min 1 (x+2^i*l) := le_min hx.2 (by linarith [show 0 < 2^i*l by positivity])
      refine hmean hi (sub_nonneg.mpr (hD.mono h1)) ((mass_le hD hf2 h1).trans ?_) (hR4 i hi)
      linarith [min_le_right 1 (x+2^i*l)]
  obtain ⟨mL, pL⟩ := all_small (P := P) (Finset.range I) (K := KL) (r := fun i => (N*w i)^4)
    (δ := fun i => C/y^9*(1/2)^i) (fun i hi => hL1 i (Finset.mem_range.mp hi))
    (fun i hi => hL2 i (Finset.mem_range.mp hi)) (fun i hi => hL3 i (Finset.mem_range.mp hi))
    (fun i _ => hr0 i) fun i hi => by
      have hi := Finset.mem_range.mp hi
      have h1 : max 0 (x-2^i*l) ≤ x := max_le hx.1 (by linarith [show 0 < 2^i*l by positivity])
      refine hmean hi (sub_nonneg.mpr (hD.mono h1)) ((mass_le hD hf2 h1).trans ?_) (hL4 i hi)
      linarith [le_max_right 0 (x-2^i*l)]
  let v := y^2/(25600*l)
  have hv : 0 < v := by positivity
  obtain ⟨mQ, pQ⟩ := all_small (P := P) (Finset.range 4) (K := KQ) (r := fun _ => (N*v)^4)
    (δ := fun _ => 1/16) (fun i hi => hQ1 i (Finset.mem_range.mp hi))
    (fun i hi => hQ2 i (Finset.mem_range.mp hi)) (fun i hi => hQ3 i (Finset.mem_range.mp hi))
    (fun i _ => by positivity) fun k hk => by
      have hk := Finset.mem_range.mp hk
      refine (hQ4 k hk).trans ?_
      have h1 := mass_le hD hf2 (show (k:ℝ)/4 ≤ (k+1)/4 by linarith)
      have h0 := sub_nonneg.mpr (hD.mono (show (k:ℝ)/4 ≤ (k+1)/4 by linarith))
      have h2 : n*(prim f ((k+1)/4) - prim f (k/4)) + 1 ≤ 2*n := by
        have := mul_le_mul_of_nonneg_left h1 hn0.le; linarith
      have h3 : M*(n*(prim f ((k+1)/4) - prim f (k/4)) + 1)^2 ≤ M*(2*n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) (by linarith)
      refine h3.trans ?_
      have h4 : 1/16*(N*v)^4 = n^2*(y^8/(16*25600^4*l^2)) := by
        rw [mul_pow, hN4]; simp only [v]; field_simp
      rw [h4]
      have h5 : 4*M ≤ y^8/(16*25600^4*l^2) := by
        rw [le_div_iff₀ (by positivity)]
        have a1 : l*(8*C') ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hl0
        have a2 : l^2*(8*C') ≤ 1 := by
          have := mul_le_mul_of_nonneg_left a1 hl.le
          linarith
        have a3 : (1:ℝ) ≤ y^8 := one_le_pow₀ hy1
        simp only [C'] at a2
        linarith
      have := mul_le_mul_of_nonneg_left h5 (sq_nonneg (n:ℝ))
      linarith
  refine ⟨_, (mR.inter mL).inter mQ, ?_, ?_⟩
  · have h1 (A E : Set (Fin n → ℝ)) (hE : MeasurableSet E) :
        P.real A + P.real E - 1 ≤ P.real (A ∩ E) := by
      have a1 := measureReal_union_add_inter (μ := P) (s := A) hE
      linarith [measureReal_le_one (μ := P) (s := A ∪ E)]
    have h2 := h1 {ω | ∀ i ∈ Finset.range I, KR i ω ≤ (N*w i)^4} _ mL
    have h3 := h1 ({ω | ∀ i ∈ Finset.range I, KR i ω ≤ (N*w i)^4} ∩
      {ω | ∀ i ∈ Finset.range I, KL i ω ≤ (N*w i)^4}) _ mQ
    have h4 : ∑ _i ∈ Finset.range 4, (1/16:ℝ) = 1/4 := by simp; norm_num
    rw [h4] at pQ
    linarith
  have aR : ∀ᵐ X ∂P, ∀ i < I, ∀ p q, x ≤ p → p ≤ q → q ≤ min 1 (x+2^i*l) →
      (n*massErr f X p q)^4 ≤ KR i X := by
    rw [ae_all_iff]; exact fun i => eventually_imp_distrib_left.mpr fun hi => hR5 i hi
  have aL : ∀ᵐ X ∂P, ∀ i < I, ∀ p q, max 0 (x-2^i*l) ≤ p → p ≤ q → q ≤ x →
      (n*massErr f X p q)^4 ≤ KL i X := by
    rw [ae_all_iff]; exact fun i => eventually_imp_distrib_left.mpr fun hi => hL5 i hi
  have aQ : ∀ᵐ X ∂P, ∀ k : ℕ, k < 4 → ∀ p q, (k:ℝ)/4 ≤ p → p ≤ q → q ≤ (k+1)/4 →
      (n*massErr f X p q)^4 ≤ KQ k X := by
    rw [ae_all_iff]; exact fun i => eventually_imp_distrib_left.mpr fun hi => hQ5 i hi
  filter_upwards [aR, aL, aQ] with X hXR hXL hXQ hG t ht
  obtain ⟨⟨gR, gL⟩, gQ⟩ := hG
  have root {u r : ℝ} (hr : 0 ≤ r) (h : u^4 ≤ r^4) : |u| ≤ r :=
    (pow_le_pow_iff_left₀ (abs_nonneg u) hr (by norm_num : 4 ≠ 0)).mp
      (by rwa [Even.pow_abs (by decide)])
  refine le_of_mul_le_mul_left ?_ hn0
  rw [← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]
  rcases lt_or_ge |t-x| (1/8) with hs | hs
  · -- near
    obtain ⟨i, hi, hi1, hi2⟩ : ∃ i < I, |t-x| ≤ 2^i*l ∧ (2^i-1)/2 ≤ |t-x|/l := by
      classical
      have hex : ∃ i, |t-x| ≤ 2^i*l := ⟨I, by linarith⟩
      have hlt {i : ℕ} (h : 2^i*l < 2^I*l) : i < I :=
        (pow_lt_pow_iff_right₀ one_lt_two).mp (lt_of_mul_lt_mul_right h hl.le)
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩ <;> rcases h : Nat.find hex with _ | k
      · exact hlt (by linarith)
      · have := not_le.mp (Nat.find_min hex (show k < Nat.find hex by omega))
        exact hlt (by rw [pow_succ]; linarith)
      · simp only [pow_zero, sub_self, zero_div]; positivity
      · have := not_le.mp (Nat.find_min hex (show k < Nat.find hex by omega))
        rw [le_div_iff₀ hl, pow_succ]; linarith
    have h1 : |n*(cdfErr f X t - cdfErr f X x)| ≤ N*w i := by
      refine root (mul_nonneg hN.le (hw0 i).le) ?_
      rcases le_total x t with h | h
      · rw [← massErr_cdf f X h]
        rw [abs_of_nonneg (by linarith)] at hi1
        exact (hXR i hi x t le_rfl h (le_min ht.2 (by linarith))).trans
          (gR i (Finset.mem_range.mpr hi))
      · rw [← Even.neg_pow (by decide), ← mul_neg, neg_sub, ← massErr_cdf f X h]
        rw [abs_of_nonpos (by linarith)] at hi1
        exact (hXL i hi t x (max_le ht.1 (by linarith)) h le_rfl).trans
          (gL i (Finset.mem_range.mpr hi))
    have h2 : w i ≤ (y^3 + y^2*(|t-x|/l))/400 := by
      have := mul_le_mul_of_nonneg_left hi2 (sq_nonneg y)
      simp only [w]; linarith
    have := mul_le_mul_of_nonneg_left h2 hN.le
    rw [hNd] at this h1
    linarith
  · -- far
    have hq (k : ℕ) (hk : k < 4) (p q : ℝ) (h1 : (k:ℝ)/4 ≤ p) (h2 : p ≤ q) (h3 : q ≤ (k+1)/4) :
        |n*(cdfErr f X q - cdfErr f X p)| ≤ N*v := by
      refine root (by positivity) ?_
      rw [← massErr_cdf f X h2]
      exact (hXQ k hk p q h1 h2 h3).trans (gQ k (Finset.mem_range.mpr hk))
    have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        |n*(cdfErr f X t - cdfErr f X (1/2))| ≤ 2*(N*v) := by
      have hv0 : 0 ≤ N*v := by positivity
      rcases le_total t (1/4) with h | h
      · have a1 := abs_le.mp (hq 0 (by norm_num) t (1/4) (by simpa using ht.1) h (by norm_num))
        have a2 := abs_le.mp (hq 1 (by norm_num) (1/4) (1/2) (by norm_num) (by norm_num)
          (by norm_num))
        rw [abs_le]; constructor <;> linarith
      rcases le_total t (1/2) with h' | h'
      · have a2 := abs_le.mp (hq 1 (by norm_num) t (1/2) (by norm_num; linarith) h' (by norm_num))
        rw [abs_le]; constructor <;> linarith
      rcases le_total t (3/4) with h | h
      · have a2 := abs_le.mp (hq 2 (by norm_num) (1/2) t (by norm_num) h' (by norm_num; linarith))
        rw [abs_le]; constructor <;> linarith
      · have a1 := abs_le.mp (hq 2 (by norm_num) (1/2) (3/4) (by norm_num) (by norm_num)
          (by norm_num))
        have a2 := abs_le.mp (hq 3 (by norm_num) (3/4) t (by norm_num) h
          (by norm_num; linarith [ht.2]))
        rw [abs_le]; constructor <;> linarith
    have h1 := abs_le.mp (hh t ht)
    have h2 := abs_le.mp (hh x hx)
    have h3 : |n*(cdfErr f X t - cdfErr f X x)| ≤ 4*(N*v) := by
      rw [abs_le]; constructor <;> linarith
    refine h3.trans ?_
    have h4 : 4*v ≤ (y^3 + y^2*(|t-x|/l))/400 := by
      have a1 : y^2*(1/8/l) ≤ y^2*(|t-x|/l) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs hl.le) (sq_nonneg y)
      have a2 : 4*v = y^2*(1/8/l)/800 := by simp only [v]; field_simp; norm_num
      have a3 : 0 ≤ y^2*(1/8/l) := by positivity
      have a4 : 0 ≤ y^3 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h4 hN.le
    rw [hNd] at this ⊢
    linarith

end OracleCount.NoUniform

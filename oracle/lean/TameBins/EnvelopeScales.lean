module

public import TameBins.EnvelopeShort
public import TameBins.EnvelopeMax
import Mathlib.Tactic

/-!
# One cell, with problems of every length

A window of length ℓ with nℓ ≥ 1/lo and nℓ³ ≤ κ. For each scale δ = ℓ/2^j cover it by 2^j windows of
length at most 2δ, and use `short_at` in each of them, as long as nδ ≥ 1/lo. At the last scale count
the observations. The largest of all bounds is of the order √(nℓ) (`exists_cell_bound`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open OracleCount OracleCount.CLT OracleCount.GeneralPilot OracleCount.AlmostSure

/-- One window at one scale. -/
theorem one_scale (hi Λ : ℝ) {lo ε κ : ℝ} (hlo : 0 < lo) (hε : 0 ≤ ε) :
    ∃ A : ℕ → ℝ, (∀ q, 0 ≤ A q) ∧ ∀ (f : ℝ → ℝ), Bounds f lo hi Λ → Continuous f → H1Density f →
      ∀ (n : ℕ) (T : ℝ), 1 ≤ T → (n:ℝ) = T^3 → ∀ x z δ : ℝ, 0 ≤ x → z ≤ 1 → 0 < δ → x + δ ≤ z →
        z ≤ x + 2*δ → 1 ≤ 2*(lo*(n*δ)) → n*δ^3 ≤ κ → ∃ Y : Batch → ℝ,
          Moments (poissonSample (densLaw f) n) Y (fun q => √(2*(n*δ))^q * A q) ∧
          ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, x ≤ a → a < c → c ≤ z →
            δ ≤ 2*(c-a) ∨ lo*(n*δ) < 1 → ∀ P, NearBest f n w a c ε P →
              ((occ w P).card : ℝ) ≤ Y w := by
  set μ := 2*|hi|/lo with hμ
  have hμ0 : 0 ≤ μ := by positivity
  obtain ⟨A, hA, hc⟩ := count_window (hi := hi) hμ0
  set S := fun q => |shortCell lo hi (8*(Λ^2*κ)+ε) q| with hS
  set C := fun q : ℕ => if q = 0 then (1:ℝ) else √lo^q * (μ * A (q-1)) with hC
  have hC0 (q) : 0 ≤ C q := by
    simp only [hC]; split_ifs
    · exact zero_le_one
    · have := hA (q-1); positivity
  refine ⟨fun q => S q + C q, fun q => add_nonneg (abs_nonneg _) (hC0 q),
    fun f hb hf hd n T hT hn x z δ hx hz hδ hxz hzx hN hκ' => ?_⟩
  have := hd.prob
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_or_gt 1 (lo*(n*δ)) with h1 | h1
  · have h2 : (z-x) ≤ 2*δ := by linarith
    have h3 : δ ≤ z-x := by linarith
    obtain ⟨Y, hY, h⟩ := short_at (D := 8*(Λ^2*κ)) (ε := ε) hb hf hd hT hn hx hz
      (h1.trans (by gcongr)) (by
        calc (n:ℝ)*(Λ^2*(z-x)^3) ≤ n*(Λ^2*(2*δ)^3) := by gcongr; linarith
          _ = 8*(Λ^2*(n*δ^3)) := by ring
          _ ≤ _ := by gcongr) hε
    refine ⟨Y, hY.weaken fun q => ?_, ?_⟩
    · refine mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) q)
        ((le_abs_self _).trans (le_add_of_nonneg_right (hC0 q))) ?_ (by positivity)
      · nlinarith
      · have h4 : 0 < √(n*(z-x))^q := by
          refine pow_pos (Real.sqrt_pos.mpr ?_) q
          have : 0 < n*δ := pos_of_mul_pos_right (zero_lt_one.trans_le h1) hlo.le
          nlinarith
        exact nonneg_of_mul_nonneg_right
          ((integral_nonneg fun w => pow_nonneg (hY.nonneg w) q).trans (hY.le q)) h4
    · filter_upwards [h] with w hw a c h4 h5 h6 h7 P hP
      exact hw a c h4 h5 h6 (by linarith [h7.resolve_right h1.not_gt]) P hP
  · have h2 : (n:ℝ)*(hi*(z-x)) ≤ μ := by
      have h3 : 0 ≤ z-x := by linarith
      rw [hμ, le_div_iff₀ hlo]
      calc (n:ℝ)*(hi*(z-x))*lo ≤ n*(|hi| * (2*δ))*lo := by
            gcongr
            · exact le_abs_self hi
            · linarith
        _ = 2*|hi| * (lo*(n*δ)) := by ring
        _ ≤ 2*|hi| * 1 := by gcongr
        _ = _ := mul_one _
    refine ⟨_, (hc f lo Λ hb hf hd n x z hx (by linarith) hz h2).weaken fun q => ?_,
      ae_of_all _ fun w a c h4 _ h6 _ P hP =>
        Nat.cast_le.mpr (card_window hP.part h4 h6 Ico_subset_Icc_self w)⟩
    have h3 : √(2*(n*δ))^q * C q ≤ √(2*(n*δ))^q * (S q + C q) := by
      gcongr; exact le_add_of_nonneg_left (abs_nonneg _)
    refine le_trans ?_ h3
    simp only [hC]
    split_ifs with hq
    · simp [hq]
    · have h4 : 1 ≤ √(2*(n*δ))^q * √lo^q := by
        rw [← mul_pow, ← Real.sqrt_mul (by positivity)]
        exact one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith))
      have h5 := hA (q-1)
      calc _ ≤ 1*(μ*A (q-1)) := by rw [one_mul]; gcongr
        _ ≤ √(2*(n*δ))^q * √lo^q*(μ*A (q-1)) := by gcongr
        _ = _ := by ring

/-- **One cell.** All near-best partitions of all subintervals have one bound of the order
√(nℓ). -/
theorem exists_cell_bound (hi Λ : ℝ) {lo ε κ : ℝ} (hlo : 0 < lo) (hε : 0 ≤ ε) :
    ∃ A : ℕ → ℝ, (∀ q, 0 ≤ A q) ∧ ∀ (f : ℝ → ℝ), Bounds f lo hi Λ → Continuous f → H1Density f →
      ∀ (n : ℕ) (T : ℝ), 1 ≤ T → (n:ℝ) = T^3 → ∀ x z : ℝ, 0 ≤ x → z ≤ 1 → x ≤ z →
        1 ≤ lo*(n*(z-x)) → n*(z-x)^3 ≤ κ → ∃ Y : Batch → ℝ,
          Moments (poissonSample (densLaw f) n) Y (fun q => √(n*(z-x))^q * A q) ∧
          ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, x ≤ a → a < c → c ≤ z →
            ∀ P, NearBest f n w a c ε P → ((occ w P).card : ℝ) ≤ Y w := by
  obtain ⟨A, hA, hs⟩ := one_scale hi Λ (κ := κ) hlo hε
  refine ⟨fun q => 1 + 8*2^q*A (q+4), fun q => by have := hA (q+4); positivity,
    fun f hb hf hd n T hT hn x z hx hz hxz hN hκ' => ?_⟩
  have := hd.prob
  have hNp : 0 < n*(z-x) := pos_of_mul_pos_right (zero_lt_one.trans_le hN) hlo.le
  have hℓ : 0 < z-x := pos_of_mul_pos_right hNp (Nat.cast_nonneg n)
  set ℓ := z-x with hℓd
  have hn0 : (0:ℝ) < n := pos_of_mul_pos_left hNp hℓ.le
  let δ (j : ℕ) : ℝ := ℓ/2^j
  have hδ (j) : 0 < δ j := by positivity
  have hδs (j) : δ j = 2*δ (j+1) := by simp only [δ]; rw [pow_succ]; field_simp
  have hδℓ (j) : δ j ≤ ℓ := div_le_self hℓ.le (one_le_pow₀ one_le_two)
  -- the last scale
  have hex : ∃ j, lo*(n*δ j) < 1 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (lo*(n*ℓ)) one_lt_two
    refine ⟨j, ?_⟩
    have : lo*(n*δ j) = lo*(n*ℓ)/2^j := by simp only [δ]; ring
    rwa [this, div_lt_one (by positivity)]
  classical
  set J := Nat.find hex with hJ
  have hJ1 : lo*(n*δ J) < 1 := Nat.find_spec hex
  have hJ2 (j) (hj : j < J) : 1 ≤ lo*(n*δ j) := not_lt.mp (Nat.find_min hex hj)
  have hJ3 (j) (hj : j ≤ J) : 1 ≤ 2*(lo*(n*δ j)) := by
    rcases j with _ | j
    · have : δ 0 = ℓ := by simp [δ]
      rw [this]; linarith
    · have := hJ2 j hj
      rw [hδs] at this; linarith
  -- the windows
  let I : Finset (Σ _ : ℕ, ℕ) := (Finset.range (J+1)).sigma fun j => Finset.range (2^j)
  have hI (i) (hi' : i ∈ I) : i.1 ≤ J ∧ i.2 < 2^i.1 := by
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hi'
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h1), Finset.mem_range.mp h2⟩
  have key (i) (hi' : i ∈ I) : ∃ Y : Batch → ℝ,
      Moments (poissonSample (densLaw f) n) Y (fun q => √(2*(n*δ i.1))^q * A q) ∧
      ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, x + i.2*δ i.1 ≤ a → a < c →
        c ≤ min z (x + i.2*δ i.1 + 2*δ i.1) → δ i.1 ≤ 2*(c-a) ∨ lo*(n*δ i.1) < 1 →
          ∀ P, NearBest f n w a c ε P → ((occ w P).card : ℝ) ≤ Y w := by
    obtain ⟨h1, h2⟩ := hI i hi'
    have h3 : ((i.2:ℝ)+1)*δ i.1 ≤ ℓ := by
      have h4 : (i.2:ℝ)+1 ≤ 2^i.1 := by exact_mod_cast h2
      calc _ ≤ 2^i.1*δ i.1 := by gcongr
        _ = ℓ := by simp only [δ]; field_simp
    have h4 := hδ i.1
    refine hs f hb hf hd n T hT hn _ _ (δ i.1) (by positivity) ((min_le_left _ _).trans hz) h4
      (le_min (by linarith) (by linarith)) (min_le_right _ _) (hJ3 _ h1) (le_trans ?_ hκ')
    gcongr; exact hδℓ _
  choose! Y hY hYw using key
  have hsum : ∑ i ∈ I, √(2*(n*δ i.1))^4 ≤ 8*√(n*ℓ)^4 := by
    have h1 (r : ℝ) (hr : 0 ≤ r) : √r^4 = r^2 := by
      rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt hr]
    rw [h1 _ hNp.le, Finset.sum_sigma]
    calc _ = ∑ j ∈ Finset.range (J+1), 4*(n*ℓ)^2*(1/2:ℝ)^j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h1 _ (by have := hδ j; positivity)]
          simp only [δ]
          push_cast
          rw [one_div_pow]; field_simp; ring
      _ = 4*(n*ℓ)^2*∑ j ∈ Finset.range (J+1), (1/2:ℝ)^j := by rw [Finset.mul_sum]
      _ ≤ 4*(n*ℓ)^2*2 := by gcongr; exact sum_geometric_two_le _
      _ = _ := by ring
  obtain ⟨M, hM, hMw⟩ := moments_max (I := I) (Z := Y) (σ := fun i => √(2*(n*δ i.1))) (A := A)
    (s := √(n*ℓ)) (B := 2) (D := 8) ⟨⟨0,0⟩, by simp [I]⟩ (Real.sqrt_pos.mpr hNp) hA
    (fun i _ => Real.sqrt_nonneg _) (fun i _ => by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hNp.le]
      have : (n:ℝ)*δ i.1 ≤ n*ℓ := by gcongr; exact hδℓ _
      linarith) hsum hY
  refine ⟨M, hM, ?_⟩
  have hall := (ae_ball_iff (Finset.countable_toSet I)).mpr hYw
  filter_upwards [hall] with w hw a c hxa hac hcz P hP
  -- the scale
  have hsc : ∃ j ≤ J, c-a ≤ δ j ∧ (δ j ≤ 2*(c-a) ∨ lo*(n*δ j) < 1) := by
    rcases le_or_gt (c-a) (δ J) with h1 | h1
    · exact ⟨J, le_rfl, h1, .inr hJ1⟩
    have hex' : ∃ j, δ j < c-a := ⟨J, h1⟩
    have h2 := Nat.find_spec hex'
    have h3 := Nat.find_min' hex' h1
    have h4 (j) (hj : j < Nat.find hex') := Nat.find_min hex' hj
    rcases hj : Nat.find hex' with _ | j
    · rw [hj] at h2
      have : δ 0 = ℓ := by simp [δ]
      rw [this] at h2; linarith
    · rw [hj] at h2 h3 h4
      exact ⟨j, (Nat.le_succ j).trans h3, not_lt.mp (h4 j j.lt_succ_self),
        .inl (by rw [hδs]; linarith)⟩
  obtain ⟨j, hj, h1, h2⟩ := hsc
  have hδj := hδ j
  have h3 : 0 ≤ (a-x)/δ j := div_nonneg (by linarith) hδj.le
  have h4 := Nat.floor_le h3
  have h5 := Nat.lt_floor_add_one ((a-x)/δ j)
  set k := ⌊(a-x)/δ j⌋₊ with hk
  rw [le_div_iff₀ hδj] at h4
  rw [div_lt_iff₀ hδj] at h5
  have h6 : k < 2^j := by
    refine (Nat.floor_lt h3).mpr ?_
    rw [div_lt_iff₀ hδj]
    have : ((2^j:ℕ):ℝ)*δ j = ℓ := by simp only [δ]; push_cast; field_simp
    rw [this]; linarith
  have h7 : (⟨j, k⟩ : Σ _ : ℕ, ℕ) ∈ I := Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Finset.mem_range.mpr h6⟩
  exact (hw _ h7 a c (by linarith) hac (le_min hcz (by linarith)) h2 P hP).trans (hMw w _ h7)

end TameBins.Envelope

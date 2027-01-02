module

public import SharpRisk.Errors
import Mathlib.Tactic

/-! # Uniform mass errors on arbitrary short intervals in a block -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {M : ℝ} {f g : ℝ → ℝ} {n N T k J : ℕ}

def RunOsc (f : ℝ → ℝ) (X : Fin n → ℝ) (N T k J : ℕ) (ω : ℝ) : Prop :=
  ∀ u v : ℝ, (J:ℝ)/N ≤ u → u ≤ v → v ≤ ((J:ℝ)+1)/N → v-u ≤ (1/((N:ℝ)*T))/k →
    n * massErr f X u v ^ 2 ≤ ω * (1/((N:ℝ)*T))

private theorem find_cell (p : ℕ → ℝ) {u : ℝ} (hu : p 0 ≤ u) {m : ℕ} (hm : 0 < m)
    (hv : u ≤ p m) : ∃ i < m, p i ≤ u ∧ u ≤ p (i+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : p m ≤ u
    · exact ⟨m, by omega, h, hv⟩
    have h0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact h hu)
    obtain ⟨i, hi, h'⟩ := ih h0 (le_of_not_ge h)
    exact ⟨i, by omega, h'⟩

/-- Apply the fourth-moment estimate to overlapping windows of twice the mesh width. -/
private theorem osc_at (hM : WindowBound M) (hM0 : 0 ≤ M) (hD : Dens f g) (hn : 2 ≤ n)
    (hJ : J < N) (hN : 2*(2 + ∫ x in (0:ℝ)..1, g x ^ 2) ≤ N) (hT : 0 < T) (hk : 0 < k) :
    ∃ ω : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ ω X) ∧ Integrable ω (iidLaw (densLaw f) n) ∧
      (∫ X, ω X ∂iidLaw (densLaw f) n) ≤
        √(M*T*k) * (2*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k + (N:ℝ)*T/n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, RunOsc f X N T k J (ω X) := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hS : 0 ≤ 2 + ∫ x in (0:ℝ)..1, g x ^ 2 := add_nonneg zero_le_two
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)
  let w := 2/((N:ℝ)*(T*k))
  have H : ∀ i ∈ Finset.range (T*k), _ := fun i hi =>
    hM.block hM0 hD hn hJ hN (w := w) (node_ge_first N (T*k) J i)
      (le_min (node_le_last hm (Finset.mem_range.mp hi).le N J)
        (le_add_of_nonneg_right (show 0 ≤ w by unfold w; positivity)))
      (min_le_left _ _) (sub_le_iff_le_add'.mpr (min_le_right _ _))
  choose! K h0 hi he h using H
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  let L (X : Fin n → ℝ) : ℝ := ∑ i ∈ Finset.range (T*k), K i X
  have hL0 (X) : 0 ≤ L X := Finset.sum_nonneg fun i hi => h0 i hi X
  have hLi : Integrable L (iidLaw (densLaw f) n) := integrable_finsetSum _ hi
  have hLe : ∫ X, L X ∂iidLaw (densLaw f) n ≤ (M*T*k) * (n * (S*(2/((N:ℝ)*(T*k)))) + 1)^2 := by
    unfold L
    rw [integral_finsetSum _ hi]
    refine (Finset.sum_le_sum he).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  obtain ⟨s1, s2⟩ := mean_sqrt hLi hL0 (by positivity) hLe
  refine ⟨fun X => (N:ℝ)*T/n*√(L X), fun X => by positivity, s1.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left s2 (by positivity)).trans_eq ?_
    field_simp
  · filter_upwards [(eventually_all_finset _).mpr h] with X hX u v hu huv hv hw
    rw [← node_first N (T*k) J] at hu
    obtain ⟨i, hi, hl, hr⟩ := find_cell _ hu hm (by rw [node_end N J hm]; exact huv.trans hv)
    have hi' := Finset.mem_range.mpr hi
    have hv' : v ≤ node N (T*k) J i + w := by
      have hd := node_sub N (T*k) J i (i+1)
      push_cast at hd
      rw [add_sub_cancel_left] at hd
      have he : 1/((N:ℝ)*(T*k)) + 1/(N*T)/k = w := by unfold w; field_simp; ring
      linarith
    have h1 := (hX i hi' u v hl huv (le_min hv hv')).trans (Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun i => K i X) (fun i hi => h0 i hi X) hi'))
    rw [show (N:ℝ)*T/n*√(L X)*(1/(N*T)) = √(L X)/n by field_simp, le_div_iff₀ hn0]
    refine le_of_eq_of_le ?_ h1
    ring

theorem osc_small (hD : Dens f g) (hT : 0 < T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ J < blocks T n,
      ∃ ω : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ ω X) ∧ Integrable ω (iidLaw (densLaw f) n) ∧
        (∫ X, ω X ∂iidLaw (densLaw f) n) ≤ ε ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, RunOsc f X (blocks T n) T k J (ω X) := by
  obtain ⟨M, hM, h⟩ := window_pairs
  have hM0 : 0 ≤ M := by linarith
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  have hlim : Tendsto (fun k : ℕ => √(M*T*k) * (2*S/k)) atTop (𝓝 0) := by
    have h' : Tendsto (fun k : ℕ => √(M*T)*(2*S)/√k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Real.sqrt_mul (by positivity : 0 ≤ M*T)]
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg k)]
  have h0 : Tendsto (fun n : ℕ => (blocks T n:ℝ)*T/n) atTop (𝓝 0) := by
    refine (cell_count_atTop hT Nat.one_pos).inv_tendsto_atTop.congr' (Eventually.of_forall fun n => ?_)
    simp [inv_div]
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const he] with k hk hke
  have h1 := (h0.const_add (2*S/k)).const_mul (√(M*T*k))
  rw [add_zero] at h1
  filter_upwards [eventually_ge_atTop 2, (tendsto_natCast_atTop_atTop.comp
    (blocks_atTop hT)).eventually_ge_atTop (2*S), h1.eventually_lt_const hke] with n hn hN hne J hJ
  obtain ⟨ω, hω, hi, hb, ha⟩ := osc_at h hM0 hD hn hJ hN hT hk
  exact ⟨ω, hω, hi, hb.trans hne.le, ha⟩

end OracleCount.PseudoRegular

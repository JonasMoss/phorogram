module

public import WeakTrend.Near
public import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic

/-! # The gaps between the cells near zero

`nearGaps n K l` is six times the sum of e - k over the pairs of cells k < e such that no cell from
k to e is near zero. If K² = o(n) its mean is at least (1/5 - o(1)) n³, as for the gaps between
the zeros (`nearGaps_lower`). -/

open Finset Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n g m q : ℕ} {K : ℕ}

def nearGaps (n K : ℕ) (l : List ℕ) : ℝ :=
  6 * ∑ p ∈ cellPairs n, ((p.1:ℝ) - p.2) * ind (∀ j, p.2 ≤ j → j ≤ p.1 → ¬ Near K j l)

theorem nearGaps_nonneg (n K : ℕ) (l : List ℕ) : 0 ≤ nearGaps n K l := by
  refine mul_nonneg (by norm_num) (sum_nonneg fun p hp => mul_nonneg ?_ (ind_nonneg _))
  have : (p.2:ℝ) < p.1 := by exact_mod_cast (mem_cellPairs.mp hp).2.1
  linarith

theorem cellPairs_card (n : ℕ) : ((cellPairs n).card : ℝ) ≤ (n:ℝ)^2 := by
  have h : (cellPairs n).card ≤ n * n := by
    rw [cellPairs, card_sigma]
    calc _ ≤ ∑ e ∈ Icc 1 n, n := sum_le_sum fun e he => by
          have := mem_Icc.mp he; rw [Nat.card_Ico]; omega
      _ = n * n := by simp
  rw [sq]; exact_mod_cast h

theorem late_card (hg : g ≤ n) (m : ℕ) :
    (((cellPairs n).filter fun p => n - g + m + 1 < p.1).card : ℝ) ≤ n * g := by
  have h : ((cellPairs n).filter fun p => n - g + m + 1 < p.1).card ≤ g * n := by
    calc _ ≤ ((Ioc (n-g) n).sigma fun _ => Ico 1 n).card := by
          refine card_le_card fun p hp => ?_
          have h1 := mem_cellPairs.mp (mem_filter.mp hp).1
          have h2 := (mem_filter.mp hp).2
          simp only [mem_sigma, mem_Ioc, mem_Ico]; omega
      _ ≤ _ := by
          rw [card_sigma, sum_const, Nat.card_Ico, Nat.card_Ioc, smul_eq_mul,
            show n-(n-g) = g by omega]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [mul_comm]; exact_mod_cast h

theorem near_pairs {θ : ℝ} (hg : g ≤ n) (hθ0 : 0 ≤ θ)
    (hθ : ∀ i ≤ n-g, ∀ a : ℤ, |a| ≤ (K+q:ℕ) → ∀ r : ℕ, (r:ℤ) + a = (n-i:ℕ) →
      tot (n-i) r (fun l => ind (¬ ∃ j, 0 < j ∧ j ≤ m ∧ At0 a j l)) ≤ θ * tot (n-i) r fun _ => 1) :
    cubes n - W n * (n + 6*((n:ℝ)^2*(m+1) + (n:ℝ)^2*g + (n:ℝ)^3*(n/(q.factorial:ℝ) + θ))) ≤
      tot n n (nearGaps n K) := by
  have hW := W_pos n
  set δ := (n:ℝ)/(q.factorial:ℝ) + θ
  have hδ : 0 ≤ δ := by positivity
  let G (p : Σ _ : ℕ, ℕ) : ℝ :=
    ((p.1:ℝ) - p.2) * tot n n (fun l => ind (∀ j, p.2 ≤ j → j ≤ p.1 → ¬ Near K j l))
  have hG0 (p) (hp : p ∈ cellPairs n) : 0 ≤ G p := by
    have : (p.2:ℝ) < p.1 := by exact_mod_cast (mem_cellPairs.mp hp).2.1
    exact mul_nonneg (by linarith) (tot_nonneg fun _ => ind_nonneg _)
  have h1 : cubes n - n * W n ≤ 6 * ∑ p ∈ cellPairs n, ((p.1:ℝ) - p.2) *
      tot n n (fun l => ind (NoZero p.2 p.1 l)) := by
    have h := tot_mono' (M := n) (r := n) (pairs_ge n)
    rw [tot_sub, tot_gapCubes, tot_mul, tot_sum] at h
    simp only [tot_mul] at h
    have e : tot n n (fun _ => (n:ℝ)) = n * W n := by
      rw [W_eq, ← tot_mul]; simp
    rw [e] at h; exact h
  have h2 : tot n n (nearGaps n K) = 6 * ∑ p ∈ cellPairs n, G p := by
    change tot n n (fun l => 6 * ∑ p ∈ cellPairs n, _) = _
    rw [tot_mul, tot_sum]; simp only [tot_mul, G]
  have hN (k e : ℕ) : tot n n (fun l => ind (NoZero k e l)) ≤ W n := by
    rw [W_eq]; exact tot_mono' fun l => ind_le_one _
  let good (p : Σ _ : ℕ, ℕ) : Prop := p.2 + m + 1 < p.1 ∧ p.1 ≤ n - g + m + 1
  let φ (p : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨p.1 - (m+1), p.2⟩
  classical
  have h3 : ∀ p ∈ cellPairs n, ((p.1:ℝ) - p.2) * tot n n (fun l => ind (NoZero p.2 p.1 l)) ≤
      (if good p then G (φ p) else 0) + W n * ((m+1) + n * δ) +
        if n - g + m + 1 < p.1 then n * W n else 0 := by
    intro p hp
    obtain ⟨e, k⟩ := p
    have hp' := mem_cellPairs.mp hp
    simp only at hp' ⊢
    have hek : (k:ℝ) < e := by exact_mod_cast hp'.2.1
    have hen : (e:ℝ) ≤ n := by exact_mod_cast hp'.2.2
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have c1 : 0 ≤ W n * ((m+1) + n * δ) := by positivity
    by_cases hg' : good ⟨e, k⟩
    · have hgg : k + m + 1 < e ∧ e ≤ n - g + m + 1 := hg'
      rw [ite_eq_left hg', ite_eq_right (by omega), add_zero]
      have h4 := near_noZero (n := n) (K := K) (q := q) (m := m) (k := k) (e := e-(m+1)) (by omega)
        (by omega) hθ0 fun i hi => hθ i (by omega)
      rw [show e-(m+1)+m+1 = e by omega] at h4
      have h5 : ((e-(m+1):ℕ):ℝ) = e - (m+1) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h6 : (0:ℝ) ≤ e - (m+1) - k := by
        have : ((k+m+1:ℕ):ℝ) < e := by exact_mod_cast hgg.1
        push_cast at this; linarith
      simp only [G, φ]
      rw [h5]
      have h7 := mul_le_mul_of_nonneg_left h4 h6
      have h8 := hN k e
      have h9 : (e - (m+1) - k:ℝ) * (δ * W n) ≤ n * (δ * W n) := by gcongr; linarith
      nlinarith
    · rw [ite_eq_right hg', zero_add]
      have h8 := hN k e
      have h9 : 0 ≤ tot n n (fun l => ind (NoZero k e l)) := tot_nonneg fun _ => ind_nonneg _
      split_ifs with h10
      · have : ((e:ℝ) - k) * tot n n (fun l => ind (NoZero k e l)) ≤ n * W n := by
          gcongr; linarith
        linarith
      · have h11 : (e:ℝ) ≤ k + m + 1 := by
          have : e ≤ k + m + 1 := by
            by_contra h12; exact hg' ⟨by simp only; omega, by simp only; omega⟩
          exact_mod_cast this
        have : ((e:ℝ) - k) * tot n n (fun l => ind (NoZero k e l)) ≤ (m+1) * W n := by
          gcongr; linarith
        have c2 : 0 ≤ W n * (n * δ) := by positivity
        linarith
  have h4 := sum_le_sum h3
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, ← sum_filter,
    sum_const, nsmul_eq_mul] at h4
  have h5 : ∑ p ∈ (cellPairs n).filter good, G (φ p) ≤ ∑ p ∈ cellPairs n, G p := by
    rw [← sum_image (f := G) (g := φ)]
    · refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ => hG0 p hp
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
      have a1 := mem_cellPairs.mp (mem_filter.mp hp').1
      have a2 : good p' := (mem_filter.mp hp').2
      have a3 := a2.1
      rw [mem_cellPairs]; simp only [φ]; omega
    · rintro ⟨e, k⟩ hp ⟨e', k'⟩ hp' h
      have a2 : good ⟨e, k⟩ := (mem_filter.mp hp).2
      have a3 : good ⟨e', k'⟩ := (mem_filter.mp hp').2
      have a4 := a2.1
      have a5 := a3.1
      simp only [φ, Sigma.mk.injEq, heq_eq_eq] at h a4 a5 ⊢
      omega
  have h6 : ((cellPairs n).card:ℝ) * (W n * ((m+1) + n * δ)) ≤ (n:ℝ)^2 * (W n * ((m+1) + n * δ)) := by
    have := cellPairs_card n
    gcongr
  have h7 : (((cellPairs n).filter fun p => n - g + m + 1 < p.1).card : ℝ) * (n * W n) ≤
      n * g * (n * W n) := by
    have := late_card hg m
    gcongr
  rw [h2]
  have h8 : 6*((n:ℝ)^2*(W n * ((m+1) + n * δ)) + n * g * (n * W n)) + n * W n =
      W n * (n + 6*((n:ℝ)^2*(m+1) + (n:ℝ)^2*g + (n:ℝ)^3*δ)) := by ring
  linarith

/-- The number of observations that is too large for one cell. -/
def cap (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

theorem cap_tendsto : Tendsto cap atTop atTop := by
  have h : Tendsto Nat.sqrt atTop atTop := tendsto_atTop_mono' _
    (Eventually.of_forall fun _ => le_rfl) (tendsto_atTop.mpr fun b => by
      filter_upwards [eventually_ge_atTop (b*b)] with n hn
      exact Nat.le_sqrt.mpr hn)
  exact h.comp h

theorem cap_pow (n : ℕ) : n < (cap n + 1)^4 := by
  have h1 := Nat.lt_succ_sqrt n
  have h2 := Nat.lt_succ_sqrt (Nat.sqrt n)
  have h3 : Nat.sqrt n + 1 ≤ (cap n + 1) * (cap n + 1) := h2
  calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := h1
    _ ≤ ((cap n + 1) * (cap n + 1)) * ((cap n + 1) * (cap n + 1)) := Nat.mul_le_mul h3 h3
    _ = _ := by ring

theorem cap_fact : Tendsto (fun n : ℕ => (n:ℝ)/((cap n).factorial:ℝ)) atTop (𝓝 0) := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (16:ℝ)).comp cap_tendsto
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  simp only [Function.comp]
  gcongr
  have h1 : n ≤ 16^(cap n) := by
    calc n ≤ (cap n + 1)^4 := (cap_pow n).le
      _ ≤ (2^(cap n))^4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) 4
      _ = 16^(cap n) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact_mod_cast h1

theorem cap_sq : Tendsto (fun n : ℕ => (cap n:ℝ)^2/n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1/√(n:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (cap n:ℝ)^2 ≤ Nat.sqrt n := by
    rw [sq]; exact_mod_cast Nat.sqrt_le (Nat.sqrt n)
  have h2 : (Nat.sqrt n:ℝ) ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by
    rw [sq]; exact_mod_cast Nat.sqrt_le n)
  have h3 : √(n:ℝ)*√(n:ℝ) = n := Real.mul_self_sqrt hn0.le
  have h4 : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
  rw [div_le_div_iff₀ hn0 h4]
  calc _ ≤ √(n:ℝ)*√(n:ℝ) := by gcongr; exact h1.trans h2
    _ = _ := by rw [h3]; ring

/-- **The gaps between the cells near zero.** -/
theorem nearGaps_lower {K : ℕ → ℕ} (hK : Tendsto (fun n : ℕ => (K n:ℝ)^2/n) atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (1/5 - ε) * (W n * (n:ℝ)^3) ≤ tot n n (nearGaps n (K n)) := by
  -- the small constant
  obtain ⟨η, hη0, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 400*η ≤ ε :=
    ⟨min (1/2) (ε/400), by positivity, min_le_left _ _, by
      have := min_le_right (1/2:ℝ) (ε/400); linarith⟩
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hKq : Tendsto (fun n : ℕ => 2*((K n:ℝ)^2/n) + 2*((cap n:ℝ)^2/n)) atTop (𝓝 0) := by
    simpa using (hK.const_mul 2).add (cap_sq.const_mul 2)
  filter_upwards [cubes_tendsto.eventually_const_lt (show 1/5 - η < 1/5 by linarith),
    hinv.eventually_lt_const (show 0 < η^4/4 by positivity),
    hKq.eventually_lt_const (show 0 < η^5/4 by positivity),
    cap_fact.eventually_lt_const hη0, eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h2' : 1 < η^4/4 * n := by rwa [inv_lt_iff_one_lt_mul₀' hn0, mul_comm] at h2
  have hη2 : η^2 ≤ 1 := pow_le_one₀ hη0.le (by linarith)
  have hη4 : η^4 ≤ η^2 := pow_le_pow_of_le_one hη0.le (by linarith) (by norm_num)
  have hη42 : η^4 ≤ η^2/4 := by
    have h6 : η^2 ≤ 1/4 := by nlinarith
    calc η^4 = η^2*η^2 := by ring
      _ ≤ η^2*(1/4) := by gcongr
      _ = _ := by ring
  let g := ⌈η*n⌉₊
  let m := ⌊η^2*n⌋₊
  let k := ⌊η^4*n⌋₊
  have g1 : η*n ≤ g := Nat.le_ceil _
  have g2 : (g:ℝ) < η*n + 1 := Nat.ceil_lt_add_one (by positivity)
  have m1 : (m:ℝ) ≤ η^2*n := Nat.floor_le (by positivity)
  have m2 : η^2*n < m + 1 := Nat.lt_floor_add_one _
  have k1 : (k:ℝ) ≤ η^4*n := Nat.floor_le (by positivity)
  have k2 : η^4*n < k + 1 := Nat.lt_floor_add_one _
  have hk0 : 0 < k := by
    have : (0:ℝ) < k := by linarith
    exact_mod_cast this
  have hkm : k ≤ m := Nat.floor_le_floor (by gcongr)
  have hη22 : η^2 ≤ η/2 := by nlinarith
  have hmg : m < g := by
    have h5 : η^2*n ≤ η/2*n := by gcongr
    have : (m:ℝ) < g := by
      have : 0 < η*n := by positivity
      linarith
    exact_mod_cast this
  have hη43 : η^4/4 ≤ 1/2 := by linarith
  have hgn : g ≤ n := by
    have : (g:ℝ) ≤ n := by
      have h6 : η*n ≤ 1/2*n := by gcongr
      have h7 : η^4/4*n ≤ 1/2*n := by gcongr
      linarith
    exact_mod_cast this
  have hg0 : (0:ℝ) < g := lt_of_lt_of_le (by positivity) g1
  have hm0 : (0:ℝ) < m := by exact_mod_cast hk0.trans_le hkm
  have hkR : (0:ℝ) < k := by exact_mod_cast hk0
  set θ := 20*η
  have h5 := near_pairs (n := n) (g := g) (m := m) (q := cap n) (K := K n) (θ := θ) hgn
    (by positivity) (by
      intro i hi a ha r hr
      have hM : g ≤ n-i := by omega
      refine (fail_le hr hk0 hkm (hmg.trans_le hM)).trans
        (mul_le_mul_of_nonneg_right ?_ (tot_nonneg fun _ => zero_le_one))
      have a1 : (m:ℝ)/((n-i:ℕ):ℝ) ≤ η := by
        have : (g:ℝ) ≤ ((n-i:ℕ):ℝ) := by exact_mod_cast hM
        rw [div_le_iff₀ (hg0.trans_le this)]
        calc (m:ℝ) ≤ η^2*n := m1
          _ = η*(η*n) := by ring
          _ ≤ η*((n-i:ℕ):ℝ) := by gcongr; exact g1.trans this
      have a2 : (a:ℝ)^2/k ≤ η := by
        have b1 : |(a:ℝ)| ≤ K n + cap n := by exact_mod_cast ha
        have b2 : (a:ℝ)^2 ≤ (K n + cap n)^2 := by
          rw [← sq_abs]; gcongr
        have b3 : ((K n:ℝ) + cap n)^2 ≤ 2*(K n:ℝ)^2 + 2*(cap n:ℝ)^2 := by
          nlinarith [sq_nonneg ((K n:ℝ) - cap n)]
        have b4 : 2*(K n:ℝ)^2 + 2*(cap n:ℝ)^2 < η^5/4*n := by
          have : 2*((K n:ℝ)^2/n) + 2*((cap n:ℝ)^2/n) = (2*(K n:ℝ)^2 + 2*(cap n:ℝ)^2)/n := by ring
          rw [this, div_lt_iff₀ hn0] at h3; exact h3
        rw [div_le_iff₀ hkR]
        have b5 : η^4*n/2 ≤ k := by linarith
        calc (a:ℝ)^2 ≤ η^5/4*n := by linarith
          _ ≤ η*(η^4*n/2) := by
            have : 0 ≤ η^5*n := by positivity
            nlinarith
          _ ≤ η*k := by gcongr
      have a3 : 9*√((k:ℝ)/m) ≤ 18*η := by
        have b1 : √((k:ℝ)/m) ≤ 2*η := by
          rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hm0]
          have b2 : η^4/4*n ≤ η^2/4*n := by gcongr
          have b3 : η^2*n/2 ≤ m := by linarith [show 0 ≤ η^2*n by positivity]
          calc (k:ℝ) ≤ η^4*n := k1
            _ ≤ (2*η)^2*(η^2*n/2) := by
              have : 0 ≤ η^4*n := by positivity
              nlinarith
            _ ≤ _ := by gcongr
        linarith
      simp only [θ]; linarith)
  refine le_trans ?_ h5
  have hWn : 0 < W n * (n:ℝ)^3 := mul_pos (W_pos n) (by positivity)
  rw [lt_div_iff₀ hWn] at h1
  have c1 : (n:ℝ) + 6*((n:ℝ)^2*(m+1) + (n:ℝ)^2*g + (n:ℝ)^3*(n/((cap n).factorial:ℝ) + θ)) ≤
      200*η*(n:ℝ)^3 := by
    have hη4' : η^4 ≤ η := by linarith
    have d0 : (1:ℝ) ≤ η*n/4 := by
      have : η^4/4*n ≤ η/4*n := by gcongr
      linarith
    have d1 : (n:ℝ) ≤ η*(n:ℝ)^3 := by
      have d3 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have d4 : 1 ≤ η*n := by linarith
      calc (n:ℝ) = 1*n*1 := by ring
        _ ≤ (η*n)*n*n := by gcongr
        _ = _ := by ring
    have d2 : (n:ℝ)^2*(m+1) ≤ (n:ℝ)^2*(η*n) := by
      have : η^2*n ≤ η/2*n := by gcongr
      gcongr; linarith
    have d3 : (n:ℝ)^2*g ≤ (n:ℝ)^2*(2*(η*n)) := by gcongr; linarith
    have d4 : (n:ℝ)^3*(n/((cap n).factorial:ℝ) + θ) ≤ (n:ℝ)^3*(21*η) := by
      gcongr; simp only [θ]; linarith
    have d5 : 0 ≤ η*(n:ℝ)^3 := by positivity
    nlinarith
  have c2 := mul_le_mul_of_nonneg_left c1 (W_pos n).le
  have c3 : 400*η*(W n * (n:ℝ)^3) ≤ ε*(W n * (n:ℝ)^3) := by gcongr
  have c4 : 0 ≤ η*(W n * (n:ℝ)^3) := by positivity
  linarith

end OracleCount.WeakTrend

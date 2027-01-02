module

public import StringBins.Blocks
public import StringBins.Gap
public import BrownianRange.Upper
public import EdgePlaces.Share
import Mathlib.Tactic

/-! # An upper bound for the price curve

The partition with two edges per block bounds the least mean cost per unit length, with a price s for
each bin. The number of bins per unit length is at most 2/L. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringBins
open Penalised.Local (Path wiener wiener_brownian)
open BrownianC BrownianRange AlmostSure PseudoRegular Budget

variable {b δ s L T ε : ℝ} {N n : ℕ} {a : ℕ → ℝ}

theorem resid_sq (hb : 0 < b) (hs : 0 ≤ s) (hsT : s ≤ T) :
    Integrable (fun W : Path => resid b T W s^2) wiener ∧
      ∫ W : Path, resid b T W s^2 ∂wiener ≤ 1/(4*b) := by
  constructor
  · have h : MemLp (fun W : Path => resid b T W s) 2 wiener := by
      have := ((fwd_L2 b hs).sub (bwd_L2 b hs hsT)).const_mul (1/2)
      convert this using 2 with W
      simp only [resid, Pi.sub_apply]; ring
    exact h.integrable_sq
  · simp only [sq]
    rw [resid_var hb hs hsT]
    have h1 := exp_pos (-(2*b*s))
    have h2 := exp_pos (-(2*b*(T-s)))
    have : vr b T s ≤ 1 := by unfold vr; linarith
    gcongr

/-- The least priced cost is at most the priced cost of any partition. -/
theorem best_le (hs : 0 ≤ s) (W : ℝ → ℝ) {B : Bins} (hB : PartOn 0 T B) :
    pathBest false s (fun t => W t.toNNReal) T ≤ ∑ e ∈ B, pinCost W e + s*B.card := by
  refine (pathBest_le false hs _ hB).trans (le_of_eq ?_)
  simp only [pathPay, thinCount, Bool.false_eq_true, ite_false]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hp := hB.proper e he
  rw [← pinCost_eq]
  simp only [pinCost, Real.coe_toNNReal _ hp.1, Real.coe_toNNReal _ (hp.1.trans hp.2.1.le)]

/-- The part of the bound that does not grow with n. -/
def fixed (b δ L ε : ℝ) (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  2*((1+1/ε)*(2*(1/(4*b)) + 2*(1/(4*b)))/L) + 4*L^3 + gapSum b δ N a + gapSum b δ N a

theorem block_mean (hb : 0 < b) (hδ : 0 < δ) (hL : 0 < L) (hε : 0 < ε) (hs : 0 ≤ s)
    (ha : ∀ k, 0 ≤ a k)
    (harc : ∀ x, 0 ≤ x → x ≤ 1 → arcsin x ≤ ∑ k ∈ Finset.range N, a k * x^(2*k+1)) (n : ℕ) :
    priceP s * ((n+2)*L) ≤ (1+ε)*(b/4*((n+2)*L)) + n*(L^3/12) + n*gapSum b δ N a/12 +
      fixed b δ L ε N a + s*(2*n+1) := by
  set T := ((n:ℝ)+2)*L with hTd
  have hT : 0 < T := by positivity
  have hgap (k : ℕ) : ∃ ψ : Path → ℝ, k ≤ n → Integrable ψ wiener ∧ (∀ W, 0 ≤ ψ W) ∧
      ∫ W, ψ W ∂wiener ≤ gapSum b δ N a ∧ ∀ (W : Path) (u v : ℝ), 0 ≤ u → u ≤ (k+1)*L →
        (k+1)*L ≤ v → v ≤ T → Free (resid b T W) u v → (v-u)^3 ≤ ψ W := by
    by_cases h : k ≤ n
    · have h1 : (k:ℝ) ≤ n := by exact_mod_cast h
      obtain ⟨ψ, h2⟩ := gap_mean (T := T) (t := (k+1)*L) hb hδ (by positivity)
        (by rw [hTd]; gcongr; linarith) ha harc
      exact ⟨ψ, fun _ => h2⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ψ hψ using hgap
  let φ (k : ℕ) : Path → ℝ := if k ≤ n then ψ k else 0
  have hφ {k : ℕ} (h : k ≤ n) : φ k = ψ k := by simp [φ, h]
  have hφ0 (W : Path) (k : ℕ) : 0 ≤ φ k W := by
    by_cases h : k ≤ n
    · rw [hφ h]; exact (hψ k h).2.1 W
    · simp [φ, h]
  have hφi (k : ℕ) (h : k ≤ n) : Integrable (φ k) wiener := by rw [hφ h]; exact (hψ k h).1
  have hφm (k : ℕ) (h : k ≤ n) : ∫ W, φ k W ∂wiener ≤ gapSum b δ N a := by
    rw [hφ h]; exact (hψ k h).2.2.1
  obtain ⟨hi, hm⟩ := energy_mean hb hT.le
  obtain ⟨i0, m0⟩ := resid_sq (T := T) hb le_rfl hT.le
  obtain ⟨iT, mT⟩ := resid_sq (T := T) hb hT.le le_rfl
  let G : Path → ℝ := fun W => (1+ε)*(∫ t in (0:ℝ)..T, slope b T W t^2) + n*(L^3/12) +
      (∑ j ∈ Finset.range n, φ j W)/12 +
      (2*((1+1/ε)*(2*resid b T W 0^2 + 2*resid b T W T^2)/L) + 4*L^3 + φ 0 W + φ n W) + s*(2*n+1)
  have hpt (W : Path) : pathBest false s (fun t => W t.toNNReal) T ≤ G W := by
    obtain ⟨B, hB, hc, hcost⟩ := partition (w := W) (R := resid b T W) (p := slope b T W)
      (ψ := fun k => φ k W) (n := n) hL hε (slope_cont W.continuous b T)
      (resid_cont W hb.ne' T) (smooth_deriv W.continuous b T) (hφ0 W) (fun k hk u v h1 h2 h3 h4 h5 => by
        simp only [hφ hk]; exact (hψ k hk).2.2.2 W u v h1 h2 h3 h4 h5)
    refine (best_le hs W hB).trans ?_
    have hc' : (B.card:ℝ) ≤ 2*n+1 := by exact_mod_cast hc
    have := mul_le_mul_of_nonneg_left hc' hs
    simp only [G]; linarith
  have j1 : Integrable (fun W : Path => ∑ j ∈ Finset.range n, φ j W) wiener :=
    integrable_finsetSum _ fun j hj => hφi j (Finset.mem_range.1 hj).le
  have hG : Integrable G wiener := by
    refine (((hi.const_mul _).add (integrable_const _)).add (j1.div_const _)).add ?_ |>.add
      (integrable_const _)
    exact (((((((i0.const_mul 2).add (iT.const_mul 2)).const_mul (1+1/ε)).div_const L).const_mul
      2).add (integrable_const _)).add (hφi 0 (Nat.zero_le _))).add (hφi n le_rfl)
  have hbest := pathBest_integral_ge wiener_brownian false hs hT
  simp only [Bool.false_eq_true, ite_false] at hbest
  refine hbest.trans ((integral_mono (pathBest_integrable wiener_brownian false hs T) hG hpt).trans ?_)
  have hsum : ∫ W, ∑ j ∈ Finset.range n, φ j W ∂wiener ≤ n*gapSum b δ N a := by
    rw [integral_finsetSum _ fun j hj => hφi j (Finset.mem_range.1 hj).le]
    refine (Finset.sum_le_sum fun j hj => hφm j (Finset.mem_range.1 hj).le).trans (le_of_eq ?_)
    simp
  have e : ∫ W, G W ∂wiener = (1+ε)*(∫ W : Path, (∫ t in (0:ℝ)..T, slope b T W t^2) ∂wiener) +
      n*(L^3/12) + (∫ W, ∑ j ∈ Finset.range n, φ j W ∂wiener)/12 +
      (2*((1+1/ε)*(2*(∫ W : Path, resid b T W 0^2 ∂wiener) +
        2*(∫ W : Path, resid b T W T^2 ∂wiener))/L) + 4*L^3 + (∫ W, φ 0 W ∂wiener) +
        ∫ W, φ n W ∂wiener) + s*(2*n+1) := by
    simp only [G]
    have k1 := (hi.const_mul (1+ε)).add (integrable_const (n*(L^3/12) : ℝ))
    have k2 := j1.div_const 12
    have k3 := ((((i0.const_mul 2).add (iT.const_mul 2)).const_mul (1+1/ε)).div_const L).const_mul 2
    have k4 := k3.add (integrable_const (4*L^3))
    have k5 := k4.add (hφi 0 (Nat.zero_le _))
    have k6 := k5.add (hφi n le_rfl)
    have k7 := k1.add k2
    have k8 := k7.add k6
    simp only [Pi.add_def] at k1 k2 k3 k4 k5 k6 k7 k8
    rw [integral_add k8 (integrable_const _), integral_add k7 k6,
      integral_add k1 k2, integral_add (hi.const_mul _) (integrable_const _),
      integral_add k5 (hφi n le_rfl), integral_add k4 (hφi 0 (Nat.zero_le _)),
      integral_add k3 (integrable_const _)]
    simp only [integral_const_mul, integral_div, integral_const, probReal_univ, one_smul]
    rw [integral_add (i0.const_mul 2) (iT.const_mul 2)]
    simp only [integral_const_mul]
  rw [e]
  have m1 := hφm 0 (Nat.zero_le _)
  have m2 := hφm n le_rfl
  unfold fixed
  gcongr

theorem price_grid (hb : 0 < b) (hδ : 0 < δ) (hL : 0 < L) (hε : 0 < ε) (hs : 0 ≤ s)
    (ha : ∀ k, 0 ≤ a k)
    (harc : ∀ x, 0 ≤ x → x ≤ 1 → arcsin x ≤ ∑ k ∈ Finset.range N, a k * x^(2*k+1)) :
    priceP s * L ≤ (1+ε)*(b/4*L) + L^3/12 + gapSum b δ N a/12 + 2*s := by
  by_contra! h
  set X := priceP s * L - ((1+ε)*(b/4*L) + L^3/12 + gapSum b δ N a/12 + 2*s) with hX
  have hX0 : 0 < X := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((fixed b δ L ε N a + s - 2*(priceP s*L - (1+ε)*(b/4*L)))/X)
  rw [div_lt_iff₀ hX0] at hn
  have := block_mean hb hδ hL hε hs ha harc n
  simp only [hX] at hn
  linarith

/-- **An upper bound for the price curve**, for every scale b of the smoother, every length L of the
blocks and every polynomial bound for the arcsine. -/
theorem price_le (hb : 0 < b) (hL : 0 < L) (hs : 0 ≤ s) (ha : ∀ k, 0 ≤ a k)
    (harc : ∀ x, 0 ≤ x → x ≤ 1 → arcsin x ≤ ∑ k ∈ Finset.range N, a k * x^(2*k+1)) :
    priceP s ≤ b/4 + L^2/12 + (∑ k ∈ Finset.range N, a k/(2*k+1)^3)/(2*π*b^3*L) + 2/L*s := by
  have h1 : priceP s * L ≤ (1+0)*(b/4*L) + L^3/12 + gapSum b 0 N a/12 + 2*s := by
    have hc : Continuous fun ε => (1+ε)*(b/4*L) + L^3/12 + gapSum b ε N a/12 + 2*s := by
      unfold gapSum; fun_prop
    refine ge_of_tendsto (x := 𝓝[>] (0:ℝ)) ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using price_grid hb hε hL hε hs ha harc
  have e : gapSum b 0 N a = 6*(∑ k ∈ Finset.range N, a k/(2*k+1)^3)/(π*b^3) := by
    unfold gapSum
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp; ring
  rw [e] at h1
  refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) hL
  field_simp; ring

end OracleCount.StringBins

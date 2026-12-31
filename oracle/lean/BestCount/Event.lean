module
public import BestCount.Det
import Mathlib.Tactic

/-! The noise behaves as expected, except with small probability. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestCount
open Penalised.Local BestWidth DropCuts

variable {W : Path} {d L H Λ e ε τ : ℝ} {r : ℕ}

/-- The width of the real bins, (6Λ)^(1/3). -/
def real (d : ℝ) : ℝ := (6*logs d)^(1/3:ℝ)

theorem real_tendsto : Tendsto real (𝓝[>] 0) atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp (logs_tendsto.const_mul_atTop (by norm_num))

theorem real_cube (h : 0 ≤ logs d) : real d^3 = 6*logs d := by
  unfold real
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num

theorem width_logs : Tendsto (fun d => d*(3+2*real d^2)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_log_mul_rpow_nhdsGT_zero one_pos
  have h3 : Tendsto (fun d : ℝ => 5*d-24*(Real.log d*d^(1:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.const_mul 5).sub (h2.const_mul 24)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hd : 0 < d := hd
    positivity
  · filter_upwards [self_mem_nhdsWithin,logs_tendsto.eventually (eventually_ge_atTop 0),
      real_tendsto.eventually (eventually_ge_atTop 1)] with d hd h0 h1
    have hd : 0 < d := hd
    have e := real_cube h0
    have : real d^2 ≤ real d^3 := pow_le_pow_right₀ h1 (by norm_num)
    have e2 : logs d = -(2*Real.log d) := by unfold logs; rw [one_div,Real.log_inv]; ring
    rw [e,e2] at this
    rw [Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left this hd.le]

/-- The comparison partitions for a path with few bad sites. -/
theorem few_of (z : Sizes e d L H Λ r) (he1 : e ≤ 1/100) (hd : 4*d ≤ 1) (hH : 4 ≤ H) (hL : H ≤ L)
    (hX : ∀ l, BestWidth.Wide d 0 L l →
      |2*total (cross W 1) l| ≤ e*total (Penalised.Local.bias 1) l+e*(H^2*L))
    (hM : Λ*∑ i ∈ Finset.range (r-1), miss √((1-e)*Λ) d (L/r) (1+i) W ≤ e*(H^2*L)) {j : ℕ} (hj : j+1 ≤ r) :
    ∃ l, BestWidth.Wide d 0 L l ∧ l.length = r+j ∧ total (cost W 1 0 0) l ≤ (1/12+5*e)*(H^2*L)-(1-e)*Λ*j := by
  have L0 := z.L0
  have H0 := z.H0
  have Λ0 : 0 < Λ := by have := z.cube; have : 0 < H^3 := by positivity
                        linarith
  have he : 0 < e := by by_contra hc; have := z.H1; nlinarith
  obtain ⟨n,rfl⟩ : ∃ n, r = n+1 := ⟨r-1,by omega⟩
  set R : ℝ := ((n+1:ℕ):ℝ) with hR
  have R0 : 0 < R := by simp only [R]; positivity
  set h := L/R
  have hRh : R*h = L := by simp only [h]; field_simp
  have h1 : h ≤ H := by simp only [h]; rw [div_le_iff₀ R0]; linarith [z.r1]
  have h2 : 2 ≤ h := by simp only [h]; rw [le_div_iff₀ R0]; nlinarith [z.r2]
  obtain ⟨l,g1,g2,g3,g4⟩ := spend (w := √((1-e)*Λ)) z.d0 hd (Real.sqrt_nonneg _) h2 W n 0 j 0 (by omega) (by simp) (by simp)
  rw [zero_add] at g1
  simp only [zero_add] at g4
  change BestWidth.Wide d 0 (R*h) l at g1
  rw [hRh] at g1
  rw [Real.sq_sqrt (mul_nonneg (by linarith) Λ0.le)] at g4
  refine ⟨l,g1,g2,?_⟩
  have hnR : (n:ℝ) = R-1 := by simp only [R]; push_cast; ring
  have b1 : total (Penalised.Local.bias 1) l ≤ (1/12+e)*(H^2*L) := by
    rw [hnR] at g3
    have c1 : R*(h+1)^3 ≤ (H+1)^2*(L+R) := by
      calc R*(h+1)^3 = (h+1)^2*(R*h+R) := by ring
        _ ≤ _ := by rw [hRh]; gcongr
    have c2 : R*H ≤ 2*L := by linarith [z.r2]
    have c3 : ((H+1)^2*(L+R)/12+R)*H ≤ (1/12+e)*(H^2*L)*H := by
      have d1 : (H+1)^2*R*H ≤ (H+1)^2*(2*L) := by rw [mul_assoc]; gcongr
      have d2 : H^2*L*1 ≤ H^2*L*(e*H) := by gcongr; exact z.H1
      have d3 : (H+1)^2*(H+2)/12+2 ≤ H^3/12+H^2 := by nlinarith
      have d4 : L*((H+1)^2*(H+2)/12+2) ≤ L*(H^3/12+H^2) := by gcongr
      linarith
    have := le_of_mul_le_mul_right c3 H0
    linarith
  have hX' := abs_le.mp (hX l g1)
  rw [cost_parts]
  have hM' : (1-e)*(Λ*∑ i ∈ Finset.range n, miss √((1-e)*Λ) d h (1+i) W) ≤ e*(H^2*L) := by
    have p : 0 ≤ Λ*∑ i ∈ Finset.range n, miss √((1-e)*Λ) d h (1+i) W :=
      mul_nonneg Λ0.le (Finset.sum_nonneg fun i _ => (miss_bounds ..).1)
    have : Λ*∑ i ∈ Finset.range n, miss √((1-e)*Λ) d h (1+i) W ≤ e*(H^2*L) := hM
    nlinarith
  have P0 : 0 < H^2*L := by positivity
  have b2 : e*total (Penalised.Local.bias 1) l ≤ e*((1/12+e)*(H^2*L)) := by gcongr
  have b3 : e*(e*(H^2*L)) ≤ 1/100*(e*(H^2*L)) := by gcongr
  have b4 : 0 < e*(H^2*L) := by positivity
  linarith

theorem many_of (z : Sizes e d L H Λ r) (he1 : e ≤ 1/100) (hd : 4*d ≤ 1) (hL : 8*d ≤ L) (hτ : 0 < τ)
    (hdH : d*(3+2*H^2) ≤ τ/16)
    (hX : ∀ l, BestWidth.Wide d 0 L l →
      |2*total (cross W 1) l| ≤ e*total (Penalised.Local.bias 1) l+e*(H^2*L))
    (hQ : 2*∑ i ∈ Finset.range ⌊L/(4*d)⌋₊, quiet τ d i W ≤ (⌊L/(4*d)⌋₊:ℕ)) {m : ℕ} (h1 : L < m*(2*d)) (h2 : m*d ≤ L) :
    ∃ l, BestWidth.Wide d 0 L l ∧ l.length = m ∧ total (cost W 1 0 0) l ≤ -(H^2*L) := by
  have d0 := z.d0
  have L0 := z.L0
  have H0 := z.H0
  have he : 0 < e := by by_contra hc; have := z.H1; nlinarith
  obtain ⟨l,g1,g2,g3,g4⟩ := crowd d0 hd hτ.le W h1 h2
  refine ⟨l,g1,g2,?_⟩
  have hX' := abs_le.mp (hX l g1)
  have hn : L/(8*d) ≤ (⌊L/(4*d)⌋₊:ℕ) := by
    have := Nat.lt_floor_add_one (L/(4*d))
    have q1 : 1 ≤ L/(8*d) := (one_le_div (by positivity)).mpr hL
    have q2 : L/(4*d) = 2*(L/(8*d)) := by field_simp; norm_num
    linarith
  have c1 : (3+2*H^2)*L ≤ τ*(L/(8*d))/2 := by
    have : (3+2*H^2)*L*(16*d) ≤ τ*L := by nlinarith
    calc (3+2*H^2)*L = (3+2*H^2)*L*(16*d)/(16*d) := by field_simp
      _ ≤ τ*L/(16*d) := by gcongr
      _ = _ := by field_simp; norm_num
  have c2 : τ*(L/(8*d)) ≤ τ*(⌊L/(4*d)⌋₊:ℕ) := by gcongr
  have c3 : τ*(2*∑ i ∈ Finset.range ⌊L/(4*d)⌋₊, quiet τ d i W) ≤ τ*(⌊L/(4*d)⌋₊:ℕ) := by gcongr
  have B0 := bias_nonneg d0 g1
  have b2 : e*total (Penalised.Local.bias 1) l ≤ 1/100*(2*L) := by gcongr
  have b3 : e*(H^2*L) ≤ 1/100*(H^2*L) := by gcongr
  have P0 : 0 < H^2*L := by positivity
  rw [cost_parts]
  linarith

end OracleCount.BestCount

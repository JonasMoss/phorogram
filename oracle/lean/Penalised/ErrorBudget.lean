module
public import Penalised.SumBaseline
public import Penalised.Scaling
import Mathlib.Tactic

/-! Uniform control of the comparison error from weighted second moments.
Rescale each local discrepancy by a common small parameter. -/
open Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem block_error_budget {n : ℕ} {w F A δ M r : ℝ} (p : ℝ)
    (hw : 0 < w) (hw' : w ≤ r) (hr : r ≤ 1) (hF : 0 < F) (hM : F ≤ M)
    (ha : 0 ≤ A) (hd : 0 ≤ δ) (hs : √(M/(n*w)) ≤ r) :
    penaltyError n w F p (A+δ) + 18*F*δ*(A+δ) ≤
      (|p| *(19+2*M^2)+36*M)*r * (1+A^2+(δ/r)^2) := by
  have hr₀ := hw.trans_le hw'
  let u := δ/r
  let T := 1+A^2+u^2
  have hT : 1 ≤ T := by unfold T; nlinarith
  have hu : δ ≤ u := (le_div_iff₀ hr₀).mpr (mul_le_of_le_one_right hd hr)
  have hsq : (A+δ)^2 ≤ 2*T := by
    unfold T
    nlinarith [sq_nonneg (A-δ),pow_le_pow_left₀ hd hu 2]
  have hlin : 2*(A+δ) ≤ 3*T := by nlinarith [sq_nonneg (A+δ-1)]
  let d := √(F/(n*w)) * (2*(A+δ))
  have hd₀ : 0 ≤ d := by unfold d; positivity
  have hs' : √(F/(n*w)) ≤ r :=
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hM (by positivity))).trans hs
  have hd₁ : d ≤ r * (3*T) := mul_le_mul hs' hlin (by positivity) hr₀.le
  have hd₂ : d^2 ≤ 8*T := by
    have h : d ≤ 2*(A+δ) := mul_le_of_le_one_left (by positivity) (hs'.trans hr)
    linarith [pow_le_pow_left₀ hd₀ h 2]
  have hb : (F+d)^2 ≤ (16+2*M^2)*T := by
    nlinarith [sq_nonneg (F-d),pow_le_pow_left₀ hF.le hM 2,
      le_mul_of_one_le_right (sq_nonneg M) hT]
  have h₁ : d + w*(F+d)^2 ≤ (19+2*M^2)*r*T := by
    have h := mul_le_mul hw' hb (sq_nonneg _) hr₀.le
    linarith
  have h₂ : δ*(A+δ) ≤ 2*r*T := by
    have h : u*(A+δ) ≤ 2*T := by
      have hu' : u^2 ≤ T := by unfold T; nlinarith
      nlinarith [sq_nonneg (u-(A+δ))]
    have eq : r*u = δ := mul_div_cancel₀ _ hr₀.ne'
    calc
      _ = r*(u*(A+δ)) := by rw [← mul_assoc,eq]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h hr₀.le]
  have h₃ := mul_le_mul hM h₂ (by positivity) (hF.le.trans hM)
  change |p| * (d+w*(F+d)^2) + 18*F*δ*(A+δ) ≤ _ * T
  linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg p)]

theorem sumError_small {c M K p ε : ℝ} {J : ℕ} {w : ℕ → ℝ}
    (hc : 0<c) (hM : 0<M) (hK : 0<K) (hJ : 0<J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (he : 0<ε) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ n in atTop, ∀ {k : ℕ} {F A δ : Fin k → ℝ},
      w n*k ≤ 1 → (∀ i, 0<F i ∧ F i ≤ M) → (∀ i,0 ≤ A i) → (∀ i,0 ≤ δ i) →
      w n*(∑ i, A i ^2) ≤ K → w n*(∑ i, δ i ^2) ≤ d →
      sumError F A δ (w n) p n J ≤ ε := by
  let L := |p| * (19+2*M^2)+36*M
  have hL : 0 < L := by unfold L; positivity
  let r := min 1 (ε/(J*L*(1+K+1)))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have he' : r * (J*L*(1+K+1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < J*L*(1+K+1))).mp (min_le_right _ _)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop
  have htw : Tendsto (fun n : ℕ => (n:ℝ)*w n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [width_window hc hr hw,ht.eventually (eventually_ge_atTop (b*(2/c)))]
      with n hn hb
    have hn' : 0 < (n:ℝ)*w n := lt_of_lt_of_le zero_lt_one hn.2.2.2.1
    apply (mul_le_mul_iff_left₀ (show 0 < 2/c by positivity)).mp
    exact hb.trans (by rw [mul_comm]; exact (div_le_iff₀ hn').mp hn.2.2.2.2.2)
  have hs : Tendsto (fun n : ℕ => √(M/(n*w n))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := M)).div_atTop htw).sqrt
  refine ⟨r^2,by positivity,?_⟩
  filter_upwards [width_window hc hr hw, hs.eventually_lt_const hr]
    with n hn hs' k F A δ hk hf ha hd hA hδ
  have hw₀ := hn.2.1
  have hsum : w n * ∑ i, (1+A i^2+(δ i/r)^2) ≤ 1+K+1 := by
    simp only [div_pow,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,Fintype.card_fin,mul_one,← Finset.sum_div,mul_add,← mul_div_assoc]
    exact add_le_add (add_le_add hk hA) (div_le_one_of_le₀ hδ (sq_nonneg _))
  calc
    _ ≤ w n * ∑ i, J * (L*r*(1+A i^2+(δ i/r)^2)) := by
      apply mul_le_mul_of_nonneg_left _ hw₀.le
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (block_error_budget p hw₀ hn.2.2.1 hr' (hf i).1 (hf i).2 (ha i) (hd i) hs'.le)
        (Nat.cast_nonneg _)
    _ = J * L * r * (w n * ∑ i, (1+A i^2+(δ i/r)^2)) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      ring
    _ ≤ J * L * r * (1+K+1) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ ε := by linarith

end OracleCount.Penalised.Local

module

public import PseudoRegular.ScoreControl
public import PseudoRegular.ContactError
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open PriceLimit

variable {q : ℕ} {A δ τ N e ε : ℝ}

private def mainError (r : Bool) (q : ℕ) (A z δ e : ℝ) : ℝ :=
  1000*A*(e+thinGamma r*δ+z) +
    (thinGamma r / thinGamma (!r)) * (1000*A*(e+thinGamma (!r)*δ+z/√q))

private theorem score_close (r upper : Bool) (hN : 0 < N) (he : 0 < e)
    (h : ∀ x, |thinMean r N x - thinGamma r * hat x| ≤ e/2*exp (-|x|)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x, |scoreMean (envScore r upper N (4*δ)) x -
      thinGamma r * hat x| ≤ e*exp (-|x|) := by
  have ht : Tendsto (fun δ : ℝ => 4*δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun δ : ℝ => 4*δ) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos (by norm_num) hδ
  filter_upwards [ht.eventually (thinEnv_estimate r upper hN (e/2) (half_pos he))] with δ hδ x
  refine (abs_sub_le _ (thinMean r N x) _).trans ?_
  exact (add_le_add (hδ x) (h x)).trans_eq (by ring)

private theorem choose_scales (r : Bool) (A : ℝ) (hq : 0 < q) (he : 0 < ε) :
    ∃ N δ e : ℝ, 0 < N ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < e ∧ e ≤ 1 ∧
      (∀ x, |scoreMean (envScore r true N (4*δ)) x - thinGamma r * hat x| ≤ e*exp (-|x|)) ∧
      (∀ x, |scoreMean (envScore (!r) false (q*N) (4*δ)) x -
        thinGamma (!r) * hat x| ≤ e*exp (-|x|)) ∧
      mainError r q A (1/√N) δ e < ε := by
  have h0 : mainError r q A 0 0 0 < ε := by simpa [mainError] using he
  have hc : Continuous (fun e => mainError r q A 0 0 e) := by
    unfold mainError
    fun_prop
  have he₀ : ∀ᶠ e : ℝ in 𝓝[>] 0, mainError r q A 0 0 e < ε :=
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually_lt_const h0
  obtain ⟨e,h1,h2⟩ := (he₀.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  have he' := half_pos h2.1
  have hu : ∀ᶠ n : ℕ in atTop, ∀ x, |thinMean r ((n:ℝ)^2) x - thinGamma r * hat x| ≤
      e/2*exp (-|x|) := by
    simpa only [Nat.cast_one,one_mul] using thinMean_near r Nat.one_pos he'
  have hv := thinMean_near (!r) hq he'
  have hi := tendsto_natCast_atTop_atTop (R := ℝ)
  have hz : Tendsto (fun n : ℕ => (1:ℝ)/√((n:ℝ)^2)) atTop (𝓝 0) := by
    simp only [sqrt_sq (Nat.cast_nonneg _)]
    exact tendsto_const_nhds.div_atTop hi
  have hcz : Continuous (fun z => mainError r q A z 0 e) := by
    unfold mainError
    fun_prop
  have hn := (hcz.continuousAt.tendsto.comp hz).eventually_lt_const h1
  obtain ⟨n,hn0,hn1,hn2,hn3⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hu.and (hv.and hn))).exists
  let N : ℝ := (n:ℝ)^2
  have hN : 0 < N := by unfold N; positivity
  have hcd : Continuous (fun δ => mainError r q A (1/√N) δ e) := by
    unfold mainError
    fun_prop
  have hd := (hcd.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually_lt_const hn3
  have h₄ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 (1/4) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ,hδ,hd1,hd2,hd3⟩ := (h₄.and
    ((score_close r true hN h2.1 hn1).and
      ((score_close (!r) false (show 0 < q*N by positivity) h2.1 hn2).and hd))).exists
  exact ⟨N,δ,e,hN,hδ.1,hδ.2.le,h2.1,h2.2.le,hd1,hd2,hd3⟩

/-- Fix the score tolerance first. At the common square scale N and its
multiple qN choose one admissible perturbation radius, and then shrink
the physical block width τ. -/
theorem contact_parameters (r : Bool) (_hA : 1 ≤ A) (hq : 0 < q) (he : 0 < ε) :
    ∃ N δ e : ℝ, 0 < N ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < e ∧ e ≤ 1 ∧
      (∀ x, |scoreMean (envScore r true N (4*δ)) x - thinGamma r * hat x| ≤ e*exp (-|x|)) ∧
      (∀ x, |scoreMean (envScore (!r) false (q*N) (4*δ)) x -
        thinGamma (!r) * hat x| ≤ e*exp (-|x|)) ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, √τ ≤ δ^2 ∧
        contactError r N A δ τ e + (thinGamma r / thinGamma (!r)) *
          contactError (!r) (q*N) A δ τ e ≤ ε := by
  obtain ⟨N,δ,e,hN,hδ,hδ',he₀,he₁,h₁,h₂,h₃⟩ := choose_scales r A hq he
  refine ⟨N,δ,e,hN,hδ,hδ',he₀,he₁,h₁,h₂,?_⟩
  let F (τ : ℝ) := contactError r N A δ τ e +
    (thinGamma r / thinGamma (!r)) * contactError (!r) (q*N) A δ τ e
  have hF : Continuous F := by unfold F contactError; fun_prop
  have hF₀ : F 0 < ε := by
    simp only [F,contactError,sqrt_zero,mul_zero,zero_div,add_zero,sqrt_mul (Nat.cast_nonneg q)]
    rw [mul_comm (√(q:ℝ)),← div_div]
    exact h₃
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  filter_upwards [hs.eventually_lt_const (sq_pos_of_pos hδ),
    (hF.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.eventually_lt_const hF₀]
    with τ hτ hτ' using ⟨hτ.le,hτ'.le⟩

end OracleCount.PseudoRegular

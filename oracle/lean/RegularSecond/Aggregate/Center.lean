module

public import RegularSecond.Aggregate.Remainder

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {h : ℝ → ℝ}

private theorem avg_abs {d : Draw} (hn : 0 < N d) {g : ℝ → ℝ} {B : ℝ}
    (hb : ∀ i, |g (d.X i)| ≤ B) : |emp d g| ≤ B := by
  rw [emp, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [N, mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

/-- Subtract the empirical mean before charging a misspecified model on
atypical samples. The resulting residual vanishes uniformly on the menu. -/
theorem centered_pair (hf : UnitDensity f f') (hh : Feature h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X →
      let d := Draw.mk n X
      let g := model h (emp d h) - f
      ∀ m ∈ menu n, |pairing d m g - emp d g| ≤ K * N d ^ (-(1/8):ℝ) := by
  obtain ⟨B, hb⟩ := hh.bdd
  obtain ⟨L, hl, lip⟩ := hh.lip
  obtain ⟨v,C,hv,hp⟩ := hf.slopeData
  have hb0 := (abs_nonneg _).trans (hb 0)
  have ha : 0 < slopeEnergy f' := hf.nonuniform
  refine ⟨B*L + √(slopeEnergy f'), by positivity, ?_⟩
  filter_upwards [menu_ord, eventually_ge_atTop 1] with n ho hn X hx
  let d := Draw.mk n X
  let u := model h (emp d h)
  let g := u - f
  have hn1 : 1 ≤ N d := by unfold N d; exact_mod_cast hn
  have hn0 : 0 < N d := by linarith
  have hu : MemLp u 2 unitVol := model_mem hh _
  have hf2 : MemLp f 2 unitVol := hf.memLp.restrict _
  have ha' : |emp d h| ≤ B := avg_abs hn0 fun i => hb _
  intro _ _ m hm
  have h0 := (ho m hm).1
  have eq : pairing d m g - emp d g = -emp d (dev m g) := by
    unfold pairing
    rw [hist_pair h0 hx (show MemLp g 2 unitVol from hu.sub hf2)]
    simp only [emp, N, dev, Finset.sum_sub_distrib]
    ring
  change |pairing d m g - emp d g| ≤ _
  rw [eq, abs_neg]
  apply avg_abs hn0
  intro i
  have hlip (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) (y : ℝ) (_ : y ∈ Icc (0:ℝ) 1) :
      |u x - u y| ≤ B*L*|x-y| := by
    simp only [u, model, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul ha' (lip x y) (abs_nonneg _) hb0
  have hi := (ho m hm).2.2
  have h1 : (m:ℝ)⁻¹ ≤ N d ^ (-(1/8):ℝ) := by
    simpa only [one_mul] using (hi.mono hn1 (by norm_num : -(1/3-1/100:ℝ) ≤ -(1/8))).2
  have h2 : √((m:ℝ)⁻¹) ≤ N d ^ (-(1/8):ℝ) := by
    simpa using ((hi.sqrt hn0).mono hn1 (by norm_num : -(1/3-1/100:ℝ)/2 ≤ -(1/8))).2
  rw [add_mul]
  change |dev m (fun x => u x - f x) (X i)| ≤ _
  rw [dev_sub h0 hu hf2 (hx i)]
  refine (abs_sub _ _).trans (add_le_add ((dev_lip h0 hu (by positivity) hlip (hx i)).trans ?_)
    ((dev_f_sup hv hp h0 (hx i)).trans ?_))
  · rw [div_eq_mul_inv]; gcongr
  · rw [div_eq_mul_inv, sqrt_mul ha.le]; gcongr

theorem Budget.damp {Z : Draw → ℝ} (h : Budget f Z) :
    Remainder f (fun d => N d ^ (-(1/8):ℝ) * Z d) := by
  obtain ⟨hz,K,hk,he⟩ := h
  refine ⟨fun d => mul_nonneg (by unfold N; positivity) (hz d), K, hk, ?_⟩
  filter_upwards [he, eventually_ge_atTop 1] with n hn h1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hn0 : (0:ℝ) < n := by linarith
  refine ⟨hn.1.const_mul ((n:ℝ)^(-(1/8):ℝ)), ?_⟩
  unfold N
  change (∫ X, (n:ℝ)^(-(1/8):ℝ)*Z ⟨n,X⟩ ∂sampleLaw f n) ≤ _
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hn.2 (by positivity : 0 ≤ (n:ℝ)^(-(1/8):ℝ))).trans ?_
  rw [mul_left_comm, ← rpow_add hn0]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hk

end OracleCount.RegularSecond.Aggregate

module
public import Patterns.EqualBinary
public import Halving.Linear
import Mathlib.Tactic

/-! # Equal splits on nonuniform linear densities

See oracle/notes/split-patterns.md, §4, Corollary 5b. The scaled
expected loss has two distinct limits along geometric sample sizes.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory Set Filter HaarRisk Template Information
open scoped Topology

variable {α c : ℝ}

/-- Two phases give different subsequential limits of the exact scaled
risk. Their sample sizes grow by the same factor k³. -/
theorem linear_oscillation (k : ℕ) (hk : 2 ≤ k)
    (hf : H1Density fun x => α + c*x) (hc : c ≠ 0) :
    ∃ θ φ a b : ℝ, a < b ∧
      (Tendsto (Halving.phaseIndex k θ) atTop atTop ∧
        Tendsto (patternRisk (base (pieces k hk)) (fun x => α + c*x) ∘
          Halving.phaseIndex k θ) atTop (𝓝 a)) ∧
      (Tendsto (Halving.phaseIndex k φ) atTop atTop ∧
        Tendsto (patternRisk (base (pieces k hk)) (fun x => α + c*x) ∘
          Halving.phaseIndex k φ) atTop (𝓝 b)) := by
  obtain ⟨P,hp,_⟩ := exists_profile (base (pieces k hk))
  obtain ⟨C,_,hC⟩ := hp.bound
  obtain ⟨hcont,rigid⟩ := Halving.linear_phases hf hc hp.cont hC
  have he := hp.empirical hf
  let R := fun θ => phaseIntegral P (fun x => α + c*x) (Real.exp θ)
  have different : ∃ θ φ, R θ < R φ := by
    by_contra! hall
    have same (θ : ℝ) : R θ = R 0 := le_antisymm (hall 0 θ) (hall θ 0)
    rcases hk.eq_or_lt with h2|h3
    · subst k
      have hl : Tendsto (fun n => phaseIntegral P (fun x => α + c*x) (widthScale n))
          atTop (𝓝 (R 0)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [scale_top.eventually (eventually_gt_atTop 0)] with n hn
        simpa only [R,Real.exp_log hn] using (same (Real.log (widthScale n))).symm
      have h := he.add hl
      simp only [sub_add_cancel,zero_add,risk_two] at h
      exact Halving.linear_no_limit hf hc ⟨_,h⟩
    · obtain ⟨hm,hM,_,_,_,gap⟩ := extrema (uniform k hk) hp
      obtain ⟨x,hx⟩ := hm.1
      obtain ⟨y,hy⟩ := hM.1
      exact (gap h3).ne (hx.symm.trans ((rigid (R 0) same x y).trans hy))
  have visit (θ : ℝ) : Tendsto (Halving.phaseIndex k θ) atTop atTop ∧
      Tendsto (patternRisk (base (pieces k hk)) (fun x => α + c*x) ∘
        Halving.phaseIndex k θ) atTop (𝓝 (R θ)) := by
    have hb : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
    have per : Function.Periodic P (Real.log k) := period (uniform k hk) hp
    obtain ⟨hn,hs⟩ := Halving.phase_samples hb hcont per θ
    refine ⟨hn,?_⟩
    simpa only [Function.comp_def,sub_add_cancel,zero_add,R] using (he.comp hn).add hs
  obtain ⟨θ,φ,h⟩ := different
  exact ⟨θ,φ,_,_,h,visit θ,visit φ⟩

theorem linear_no_limit (k : ℕ) (hk : 2 ≤ k)
    (hf : H1Density fun x => α + c*x) (hc : c ≠ 0) :
    ¬ ∃ l, Tendsto (patternRisk (base (pieces k hk)) (fun x => α + c*x)) atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  obtain ⟨_,_,_,_,hab,⟨hn,ha⟩,hm,hb⟩ := linear_oscillation k hk hf hc
  exact hab.ne ((tendsto_nhds_unique ha (hl.comp hn)).trans
    (tendsto_nhds_unique (hl.comp hm) hb))

/-- In particular the scaled risk oscillates on the density 1/2 + x. -/
theorem ramp_no_limit (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ l, Tendsto (patternRisk (base (pieces k hk)) (fun x => 1/2 + x)) atTop (𝓝 l) := by
  simpa only [one_mul] using linear_no_limit k hk
    (Halving.linear_density (α := 1/2) (c := 1) (by norm_num) (by norm_num) (by norm_num))
    one_ne_zero

#print axioms linear_oscillation
#print axioms linear_no_limit
#print axioms ramp_no_limit

end OracleCount.Patterns.Equal

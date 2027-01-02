module
public import KernelSlope.Uniform
public import KernelSlope.UniformMeanEnds
import Mathlib.Tactic

/-! # When uniform slope consistency extends to the endpoints

For oracle/notes/ratio-one-general.md, §1. Use the one-sided slopes
of the density so the criterion is independent of its extension.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

theorem kernel_global_iff {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real
      {X | ∃ x ∈ Icc (0:ℝ) 1, ε < |deriv (kernelPilot (b n) X) x - derivWithin f (Icc 0 1) x|})
        atTop (𝓝 0)) ↔ derivWithin f (Icc 0 1) 0 = 0 ∧ derivWithin f (Icc 0 1) 1 = 0 := by
  constructor
  · intro hprob
    have hend (x : ℝ) (hx : x = 0 ∨ x = 1) : derivWithin f (Icc 0 1) x = 0 := by
      by_contra hn
      have ha := abs_pos.mpr hn
      obtain ⟨n,hpos,hm⟩ := ((hb.eventually self_mem_nhdsWithin).and
        ((hprob _ (half_pos ha)).eventually (gt_mem_nhds zero_lt_one))).exists
      let ε := |derivWithin f (Icc 0 1) x| / 2
      let bad := {X : Fin n → ℝ | ∃ t ∈ Icc (0:ℝ) 1,
        ε < |deriv (kernelPilot (b n) X) t - derivWithin f (Icc 0 1) t|}
      have heq : bad = univ := by
        apply eq_univ_of_forall
        intro X
        have he := kernelPilot_endpoint_slopes (show 0 < b n from hpos) X
        have hz : deriv (kernelPilot (b n) X) x = 0 := by
          rcases hx with rfl | rfl
          · exact he.1
          · exact he.2
        refine ⟨x,by rcases hx with rfl | rfl <;> simp,?_⟩
        rw [hz,zero_sub,abs_neg]
        exact half_lt_self ha
      change (iidLaw (densLaw f) n).real bad < 1 at hm
      rw [heq,probReal_univ] at hm
      exact (lt_irrefl _) hm
    exact ⟨hend 0 (.inl rfl),hend 1 (.inr rfl)⟩
  · rintro ⟨h0,h1⟩ ε he
    have h := smooth_h1_density hf hp
    refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_
      (show Tendsto (fun n : ℕ => 4/(n:ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [uniform_noise h hb hnb (half_pos he),
      hb.eventually (uniform_mean_ends h hf h0 h1 (half_pos he))] with n hn hmean
    obtain ⟨bad,_,hm,hgood⟩ := hn
    refine (measureReal_mono ?_).trans hm
    rintro X ⟨x,hx,ht⟩
    exact by_contra fun hh => ht.not_ge ((abs_sub_le _ _ _).trans
      ((add_le_add (hgood X hh x hx) (hmean x hx)).trans_eq (add_halves ε)))

end OracleCount.KernelSlope

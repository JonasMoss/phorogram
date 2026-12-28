module

public import FixedBin.Events
import FixedBin.Cone
import Mathlib.Tactic

/-! # One good event for the two scales

See oracle/note/fixed-bin/README.md, “Proof order and local tools”.
Use one KMT coupling with its own Brownian motion for both centers.
The estimates are outer probability bounds, so no measurability of the
uncountable exceptional sets is required. -/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

/-- Choose the intercept for a profitable displacement before choosing the
slope of the envelope. The constants work at every center and scale. -/
private theorem window_bound {ε : ℝ} (he : 0 < ε) :
    ∃ a > (0:ℝ), ∃ L > (0:ℝ),
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {W : ℝ≥0 → Ω → ℝ}, IsBrownianReal W μ → ∀ v : ℝ≥0, ∀ r : ℝ, 0 < r →
      μ.real {ω | ¬ Window a L r v (fun t => W t ω)} ≤ ε := by
  obtain ⟨z,hz,hd⟩ := dip (half_pos he) (by norm_num : (0 : ℝ) < 500)
  let a := z / 100
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨L,hL,hc⟩ := cone (half_pos he) ha
  refine ⟨a,ha,L,hL,?_⟩
  intro Ω _ μ _ W hw v r hr
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (hc hw v r hr) (hd hw v r hr)).trans_eq (add_halves ε)))
  intro ω hbad
  by_cases h : ∀ t : ℝ≥0, |W t ω - W v ω| ≤ √r * (a + L * (|(t:ℝ)-(v:ℝ)| / r))
  · right
    intro u hu
    by_contra! hlt
    exact hbad ⟨h,u,hu,by rwa [show 100*a = z by unfold a; ring]⟩
  · left
    push Not at h
    exact h

/-- For all sufficiently large samples, the empirical process and both local
Brownian windows satisfy their deterministic bounds except on a set of
arbitrarily small outer probability. The coupling may depend on n. -/
theorem coupling {ε : ℝ} (he : 0 < ε) :
    ∃ A > (0:ℝ), ∃ K > (0:ℝ), ∃ a > (0:ℝ), ∃ L > (0:ℝ),
    ∀ᶠ n : ℕ in atTop,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin n → ℝ) (W : ℝ≥0 → Ω → ℝ),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧ IsBrownianReal W μ ∧
          μ.real {ω | ¬ Good A K a L (X ω) (fun t => W t ω)} ≤ ε := by
  have hq : 0 < ε/4 := by positivity
  obtain ⟨C,hC,D,_,lam,hlam,hk⟩ := Penalised.exists_density_kmt h1
  obtain ⟨B,hB,hb⟩ := cone hq (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨a,ha,L,hL,hwnd⟩ := window_bound hq
  refine ⟨C+1,by positivity,1+B,by positivity,a,ha,L,hL,?_⟩
  have ht : Tendsto (fun n : ℕ => D * exp (-lam * log n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hlam))).const_mul D
  filter_upwards [eventually_ge_atTop 1, ht.eventually_lt_const hq] with n hn herr
  obtain ⟨Ω,m,μ,hμ,X,W,hX,hW,hkmt⟩ := hk n hn
  refine ⟨Ω,m,μ,hμ,X,W,hX,hW,?_⟩
  have hsup := hb hW 0 1 zero_lt_one
  have happ := (hkmt (log n) (log_natCast_nonneg n)).trans herr.le
  have hlocal (s : ℝ) := hwnd hW (F s).toNNReal (radius n s) (scale_pos hn _)
  have hglobal := (measureReal_union_le _ _).trans (add_le_add hsup happ)
  have hpair := (measureReal_union_le _ _).trans (add_le_add (hlocal first) (hlocal second))
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add hglobal hpair).trans_eq (by ring)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hzero
  intro hbad
  by_contra hnone
  obtain ⟨hg,hp⟩ := not_or.mp hnone
  obtain ⟨hs,hm⟩ := not_or.mp hg
  obtain ⟨hleft,hright⟩ := not_or.mp hp
  apply hbad
  constructor
  · intro t ht
    have ht' := le_of_not_gt (fun h => hs ⟨t,h⟩)
    simp only [sqrt_one, NNReal.coe_zero, sub_zero, div_one, one_mul, hzero,
      abs_of_nonneg t.coe_nonneg] at ht'
    exact ht'.trans (add_le_add le_rfl (mul_le_of_le_one_right hB.le ht))
  · intro t ht
    have hu := cuts_unit ht
    have ht' := le_of_not_gt (fun h => hm ⟨t,hu,h⟩)
    rw [prim_ext_eq_F hu] at ht'
    rw [add_mul, one_mul]
    exact ht'
  · rintro s (rfl | rfl)
    · exact not_not.mp hleft
    · exact not_not.mp hright

end OracleCount.FixedBin

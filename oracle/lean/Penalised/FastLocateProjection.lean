module
public import Penalised.FastLocateVariation
import Mathlib.Tactic

/-! Pointwise projection lower bounds and replacement of population averages on long bins. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateProjection
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks LocateProfile LocatePenalty
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {γ b U T h L d : ℝ} {D S : Bins} {e : ℝ × ℝ}

variable (P : MarkedCell.Model f g b U T) (hg : 0 ≤ γ)
include P hg

theorem lower (hn : 2 ≤ n) (he : Bias.Inside e) (X : Fin n → ℝ) :
    Bias.gap f (Bias.phi γ) e ≤ MarkedBase.cell γ f X e := by
  obtain ⟨x,hx,heq⟩ := Bias.avg_attained P.dens.cont he
  have hp := P.positive x (Icc_subset_Icc he.1 he.2.2 (Ioo_subset_Icc_self hx))
  rw [heq] at hp
  have hy : 0 ≤ sampleHeight X e.1 e.2 :=
    div_nonneg (mass_bounds X _ _).1 (sub_nonneg.mpr he.2.1.le)
  unfold MarkedBase.cell powerDev
  rw [Bias.decomposition P.dens.cont ((Bias.phi_cont hg).comp P.dens.cont) he]
  apply le_add_of_nonneg_right
  apply mul_nonneg (sub_nonneg.mpr he.2.1.le)
  rcases hg.eq_or_lt with h|h
  · subst γ
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [mix,↓reduceIte]
    exact dev_nn hp ((by positivity : 0 < 1/(n:ℝ)).trans_le (blend_floor hn hy))
  exact power_nonneg h hp (by simpa [mix,h.ne',mixHeight] using hy)

theorem loss :
    ∃ B ≥ (0:ℝ), ∀ {n : ℕ} {h L : ℝ} {D : Bins}, 2 ≤ n → 0 < h → 1 ≤ L →
      (n:ℝ)*h^3 = L → FreePartition D → ∀ X : Fin n → ℝ,
      h⁻¹^2 * total D (Bias.gap f (Bias.phi γ)) ≤
      h⁻¹^2 * powerLoss γ (mix γ n) f X (longs D (h/L^6)) + B/L * (h*D.card) := by
  obtain ⟨K,hK,hk⟩ := curvature_cap P.pos P.ordered γ
  refine ⟨K*T^2,by positivity,?_⟩
  intro n h L D hn hh hl hc hd X
  have hp := zero_lt_one.trans_le hl
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold total powerLoss longs
  rw [Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,
    show K*T^2/L*(h*D.card) = ∑ _e ∈ D, K*T^2/L*h by
      rw [Finset.sum_const,nsmul_eq_mul]; ring,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hi := hd.proper e he
  split
  · exact (mul_le_mul_of_nonneg_left (lower P hg hn hi X) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  rename_i hs
  obtain ⟨x,hx,heq⟩ := Bias.avg_attained P.dens.cont hi
  have hF : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ Icc b U := fun t ht => ⟨P.lower t ht,P.upper t ht⟩
  have ha : Bias.avg f e ∈ Icc b U := heq ▸ hF x
    (Icc_subset_Icc hi.1 hi.2.2 (Ioo_subset_Icc_self hx))
  have hb := (le_abs_self _).trans (MarkedBias.projection P.dens.cont hg P.pos hK hk hF
    P.nn P.lip hi ha (MarkedBias.small_cube hh hl hc (not_not.mp hs)))
  rw [mul_zero,zero_add,← hc]
  field_simp
  linarith only [hb]

theorem count :
    ∃ A : ℝ, ∀ {D : Bins}, FreePartition D → ∀ d,
      total (longs D d) (powerWeight f γ) ≤ RawWeight.total false d (value f γ) D + A := by
  obtain ⟨J,hJ,hpow⟩ := lipschitz P.pos U γ
  have hU := P.pos.trans_le P.ordered
  have hm (x) (hx : x ∈ Icc (0:ℝ) 1) : f x ∈ Icc (b/2) (2*U) :=
    ⟨(half_le_self P.pos.le).trans (P.lower _ hx),(P.upper _ hx).trans (by linarith)⟩
  refine ⟨J*T+U^γ,?_⟩
  intro D hd d
  have hw : ∑ e ∈ D, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq hd (intervalIntegrable_const (c := (1:ℝ)))
  have hc : total (longs D d) (powerWeight f γ) + RawWeight.total true d (value f γ) D ≤
      (∑ e ∈ D, value f γ (chosen d e)) + J*T := by
    unfold total longs RawWeight.total
    rw [Finset.sum_filter,← Finset.sum_add_distrib,show J*T = ∑ e ∈ D, J*T*(e.2-e.1) by
      rw [← Finset.mul_sum,hw,mul_one],← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hi := hd.proper e he
    have ht := P.nn
    have hl := sub_pos.mpr hi.2.1
    by_cases hs : e.2-e.1 ≤ d
    · simpa [RawWeight.weight,EventRaw.keep,EventRaw.point,hs,chosen] using
        (show 0 ≤ J*T*(e.2-e.1) by positivity)
    obtain ⟨x,hx,hx'⟩ := Bias.avg_attained P.dens.cont hi
    have h₁ := hm x (Icc_subset_Icc hi.1 hi.2.2 (Ioo_subset_Icc_self hx))
    rw [hx'] at h₁
    have h₂ := hm e.2 (RawWeight.point_mem hd he false)
    have hu := MarkedBias.oscillation P.dens.cont ht P.lip hi (right_mem_Icc.mpr hi.2.1.le)
    rw [abs_sub_comm] at hu
    have hv := (le_abs_self _).trans ((hpow _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_left hu hJ))
    simp only [RawWeight.weight,EventRaw.keep,hs,chosen,↓reduceIte,
      not_false_eq_true,add_zero]
    change Bias.avg f e ^ γ ≤ f e.2 ^ γ + _
    linarith only [hv]
  have hterm := (abs_le.mp (terminal P hg hd d)).2
  unfold proxyWeight at hterm
  linarith only [hc,hterm]

end OracleCount.Penalised.Extreme.Fast.LocateProjection

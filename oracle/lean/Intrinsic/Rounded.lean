module

public import Intrinsic.RoundError
public import Intrinsic.CountChoice
import Mathlib.Tactic

/-! The fine dyadic grid supports the priced block comparison for every
compact H¹ density. The deterministic pool is independent of the error
tolerance used to prove convergence in probability. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Rounding
open GeneralPilot SharpRisk SharpCount Budget OracleCount.Intrinsic.Dyadic

variable {N m G n q : ℕ} {f g : ℝ → ℝ} {t ε δ : ℝ}

theorem compare (ht : 0 ≤ t) (h : Dens f g) (X : Fin n → ℝ)
    (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    (he : 0 < ε) (he' : ε ≤ 1/3) (hsize : (N:ℝ)*m ≤ ε*G) :
    ∃ B, FreePartition B ∧ B ⊆ pool G N m ∧ n * histLoss f X B + t * B.card ≤
      (∑ J ∈ Finset.range N, blockP t f X N m J) + overhead t ε f g G N m X := by
  have hng : N*m ≤ G := by
    have : (N:ℝ)*m ≤ G := hsize.trans (by nlinarith)
    exact_mod_cast this
  obtain ⟨B,hB,hs,hc⟩ := join ht h.cont X hN hm hG hng
  refine ⟨B,hB,hs,hc.trans ?_⟩
  unfold overhead
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  exact (priced_block (J := J) ht h X hN hm hG he he' hsize).trans_eq (by ring)

theorem fine_enough (q m : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (blocks q n:ℝ)*m ≤ ε*Intrinsic.Dyadic.cells n := by
  have h := ((blocks_ratio q).mul fine_growth.inv_tendsto_atTop).mul_const (m:ℝ)
  rw [mul_zero,zero_mul] at h
  filter_upwards [h.eventually_lt_const he,eventually_gt_atTop 0] with n hi hn
  have hg := cells_pos n
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  simp only [Pi.inv_apply] at hi
  rw [← div_le_iff₀ (by positivity : (0:ℝ) < Intrinsic.Dyadic.cells n)]
  exact le_of_eq_of_le (by field_simp) hi.le

/-- The mean overhead in units nL is arbitrarily small relative to n^(1/3).
Choose the auxiliary factor after fixing the mesh and failure probability. -/
theorem small_mean (ht : 0 ≤ t) (h : Dens f g) (hq : 0 < q) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/3 ∧ ∀ᶠ n : ℕ in atTop,
      (∫ X, overhead t ε f g (Intrinsic.Dyadic.cells n) (blocks q n) (q*q) X
        ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(1/3:ℝ) := by
  let L := (∫ x in (0:ℝ)..1, priceRisk t |g x| (f x) (1/q) (q*q)) / q
  have hc : Tendsto (fun ε : ℝ => 3*ε*L + 0) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun ε : ℝ => 3*ε*L + 0) (𝓝 0) (𝓝 (3*0*L+0)) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using ht'.mono_left nhdsWithin_le_nhds
  obtain ⟨ε,hε,hε1,hε0⟩ := ((hc.eventually_lt_const hd).and
    ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/3))).and self_mem_nhdsWithin)).exists
  have he : 0 < ε := hε0
  refine ⟨ε,he,hε1,?_⟩
  have hl := ((blockSumP_tendsto ht h hq hq).const_mul (3*ε)).add
    (grid_err fine_growth q (q*q) hq ε (∫ x in (-1:ℝ)..1, g x ^ 2)
      (2 + ∫ x in (0:ℝ)..1, g x ^ 2))
  filter_upwards [hl.eventually_lt_const hε,eventually_gt_atTop 0] with n hu hn
  refine (overhead_mean ht h hn (blocks_pos hq hn) (Nat.mul_pos hq hq) (cells_pos n) he).2.trans ?_
  rw [← div_le_iff₀ (by positivity : 0 < (n:ℝ)^(1/3:ℝ)),add_div,mul_div_assoc (3*ε)]
  exact hu.le

theorem rounded_h1 (h : H1Density f) : Cuts.Rounded f := by
  intro t ht q hq η hη
  let m := q*q
  have hm := Nat.mul_pos hq hq
  refine ⟨fun n => pool (Intrinsic.Dyadic.cells n) (blocks q n) m,
    (m+1)^2,2*q,by positivity,?_,?_⟩
  · filter_upwards [fine_enough q m one_pos,eventually_gt_atTop 0] with n hu hn
    rw [one_mul] at hu
    exact geometry (blocks_pos hq hn) hm (by exact_mod_cast hu) hq rfl
  intro δ hd
  obtain ⟨ε,he,he',hmean⟩ := small_mean ht.le h.dens hq (mul_pos hd hη)
  apply Mostly.of_bad
  filter_upwards [hmean,fine_enough q m he,eventually_gt_atTop 0] with n hu hsize hn
  have hN := blocks_pos hq hn
  have hG := cells_pos n
  have hi := (overhead_mean ht.le h.dens hn hN hm hG he).1
  have hb := markov_scale (ae_of_all _ (overhead_nonneg ht.le he _ _ _ _ _)) hi hu
    (by positivity) hη
  rw [mul_div_cancel_right₀ _ hη.ne'] at hb
  have := h.dens.prob
  rw [sampleLaw,← h.law_ext]
  refine (measureReal_mono ?_).trans hb
  intro X hx
  by_contra hbig
  obtain ⟨B,hB,hs,hc⟩ := compare ht.le h.dens X hN hm hG he he' hsize
  rw [histLoss_ext] at hc
  exact hx ⟨B,hB,hs,hc.trans (add_le_add le_rfl (not_le.mp hbig).le)⟩

/-- Unconditional priced comparison for the actual count-selected pins. -/
theorem price_access (h : H1Density f) : PriceAccess f (Cuts.mandatoryMenu rule) :=
  (repair_count_rule h (rounded_h1 h)).access h

end OracleCount.Intrinsic.Rounding

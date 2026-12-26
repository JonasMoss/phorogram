module

public import PseudoRegular.LogDual
public import PseudoRegular.CountOverlap
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

/-- One regular run chosen after seeing the path. The grid can depend on
the horizon, so a common multiple can accommodate any finite count menu. -/
def CountSearch : Prop :=
  ∀ a : ℝ, a < 1 → ∀ᶠ H : ℝ in atTop, ∃ m : ℕ, 0 < m ∧
    ∃ Z : (ℕ → ℝ) → ℝ, Integrable Z gaussLaw ∧
      (∀ᵐ g ∂gaussLaw, runEdge (modelCost 1 1 (H/m) g) 0 m ≤ Z g) ∧
      (∫ g, Z g ∂gaussLaw) ≤ regularK*H - a*√(binRate*H*log H)

/-- A simultaneous bound over movable runs. The potential can absorb
the shared centered noise and the accumulated local positive excess. -/
def MovingRuns : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 0 < m →
    ∃ Z : (ℕ → ℝ) → ℝ, Integrable Z gaussLaw ∧
      (∫ g, Z g ∂gaussLaw) ≤ ε*log t/t*(m*δ) ∧
      ∀ᵐ g ∂gaussLaw, ∃ M : ℕ → ℝ, M m - M 0 ≤ Z g ∧
        ∀ i w q : ℕ, 0 < w → 0 < q → i+q*w ≤ m →
          (regularK-binRate/2*log t/t)*(↑(q*w)*δ) ≤
            stretch (modelCost 1 1 δ g) i w q + t + (M (i+q*w)-M i)

private theorem sum_moving {c : ℕ → ℕ → ℝ} {m : ℕ} {t r δ : ℝ} {M : ℕ → ℝ}
    (h : ∀ i w q : ℕ, 0 < w → 0 < q → i+q*w ≤ m →
      r*(↑(q*w)*δ) ≤ stretch c i w q + t + (M (i+q*w)-M i)) :
    r*(m*δ) ≤ opt (fun i j => runEdge c i j + t) m + (M m-M 0) := by
  suffices ∀ j ≤ m, r*(j*δ) ≤ opt (fun i j => runEdge c i j + t) j + (M j-M 0) from
    this m le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hz : j = 0
    · simp [hz,opt_zero]
    obtain ⟨i,hi,ho⟩ := opt_eq (fun i j => runEdge c i j + t) (Nat.pos_of_ne_zero hz)
    obtain ⟨w,q,hw,hq,he,hc⟩ := runEdge_eq c hi
    have hb := h i w q hw hq (he.trans_le hj)
    rw [he] at hb
    rw [ho,hc]
    have he' : (j:ℝ) = i + ↑(q*w) := by exact_mod_cast he.symm
    have heq : r*(j*δ) = r*(i*δ) + r*(↑(q*w)*δ) := by rw [he']; ring
    linarith [ih i hi (hi.le.trans hj)]

theorem MovingRuns.upper (h : MovingRuns) {y : ℝ} (hy : binRate/2 < y) :
    ∀ᶠ t : ℝ in atTop, t/log t*(regularK-priceU t) < y := by
  obtain ⟨z,hz,hzy⟩ := exists_between hy
  filter_upwards [h _ (sub_pos.mpr hz),eventually_gt_atTop 1] with t hh ht
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  have hu : regularK-z*log t/t ≤ priceU t := by
    refine le_ciInf fun p => ?_
    obtain ⟨⟨m,δ⟩,hm,hd⟩ := p
    obtain ⟨Z,hi,hZ,hg⟩ := hh δ hd m hm
    have h1 : (regularK-binRate/2*log t/t)*(m*δ) ≤ runRisk t 1 1 δ m + ∫ g, Z g ∂gaussLaw := by
      rw [runRisk_def,← integral_add (optU_integrable _ _ _ _ _) hi]
      refine le_trans (le_of_eq (by rw [integral_const,probReal_univ,one_smul] :
        _ = ∫ _g, (regularK-binRate/2*log t/t)*(m*δ) ∂gaussLaw))
        (integral_mono_ae (integrable_const _) ((optU_integrable _ _ _ _ _).add hi) ?_)
      filter_upwards [hg] with g hmg
      obtain ⟨M,hM,hb⟩ := hmg
      exact (sum_moving hb).trans (add_le_add le_rfl hM)
    change _ ≤ runRisk t 1 1 δ m / (m*δ)
    rw [le_div_iff₀ (by positivity)]
    simp only [div_eq_mul_inv] at hZ h1 ⊢
    linarith
  refine lt_of_le_of_lt ?_ hzy
  rw [div_mul_eq_mul_div,div_le_iff₀ hl]
  linarith [(le_div_iff₀ ht0).mp (sub_le_comm.mp hu)]


/-- The relevant one-run horizon at price t. -/
def searchLength (t : ℝ) := 2*t^2/(binRate*log t)

theorem searchLength_top : Tendsto searchLength atTop atTop := by
  have hv := binRate_pos
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop (show 0 < 2/binRate by positivity))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  unfold searchLength
  dsimp
  field_simp
  linarith [log_le_sub_one_of_pos ht0]

theorem searchLength_gain :
    Tendsto (fun t => √(binRate*searchLength t*log (searchLength t))/t) atTop (𝓝 2) := by
  have hv := binRate_pos
  have hh := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hc := (tendsto_const_nhds (x := log 2 - log binRate)).div_atTop tendsto_log_atTop
  have hlim := (((hc.sub hh).const_add 2).const_mul 2).sqrt
  rw [show √(2*(2+(0-0)):ℝ) = 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  have hd : log (searchLength t) = log 2 + 2*log t - (log binRate + log (log t)) := by
    rw [searchLength,log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_mul hv.ne' hl.ne',log_pow]
    norm_num
  simp only [Function.comp_apply,id_eq]
  conv_rhs => arg 2; rw [← sqrt_sq ht0.le]
  rw [← sqrt_div' _ (sq_nonneg t),hd,searchLength]
  congr 1
  field_simp
  ring

theorem CountSearch.lower (h : CountSearch) {y : ℝ} (hy : y < binRate/2) :
    ∀ᶠ t : ℝ in atTop, y < t/log t*(regularK-priceU t) := by
  have hv := binRate_pos
  obtain ⟨a,ha,ha1⟩ := exists_between (show y/binRate+1/2 < 1 by
    have := (div_lt_iff₀ hv).mpr (show y < 1/2*binRate by linarith)
    linarith)
  have hay : y < binRate/2*(a*2-1) := by
    linarith [(div_lt_iff₀ hv).mp (show y/binRate < a-1/2 by linarith)]
  have htend := (((searchLength_gain.const_mul a).sub_const 1).const_mul (binRate/2))
  filter_upwards [searchLength_top.eventually (h a ha1),htend.eventually_const_lt hay,
    eventually_gt_atTop (1:ℝ)] with t hn hgain ht
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  let H := searchLength t
  have hH : 0 < H := by unfold H searchLength; positivity
  obtain ⟨m,hm,Z,hi,hZ,hb⟩ := hn
  have hcost : priceU t * H ≤ (∫ g, Z g ∂gaussLaw) + t := by
    have hh := priceU_mul_le ht0.le (div_pos hH (show (0:ℝ) < m by positivity)) hm
    rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),runRisk_def] at hh
    refine hh.trans ((integral_mono_ae (optU_integrable _ _ _ _ _) (hi.add (integrable_const t))
      ?_).trans_eq ?_)
    · filter_upwards [hZ] with g hg
      exact (opt_le_one _ hm).trans (add_le_add hg le_rfl)
    · rw [integral_add' hi (integrable_const _),integral_const,probReal_univ,one_smul]
  have hh : a*√(binRate*H*log H)-t ≤ (regularK-priceU t)*H := by
    unfold H at *
    linarith
  refine hgain.trans_le ?_
  calc
    _ = (a*√(binRate*H*log H)-t)*(binRate/(2*t)) := by unfold H; field_simp
    _ ≤ (regularK-priceU t)*H*(binRate/(2*t)) := by gcongr
    _ = _ := by unfold H searchLength; field_simp

theorem largePrice_of_search (hs : CountSearch) (hm : MovingRuns) : LargePrice :=
  tendsto_order.mpr ⟨fun _ hy => hs.lower hy,fun _ hy => hm.upper hy⟩

end OracleCount.PseudoRegular

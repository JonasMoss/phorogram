module
public import Penalised.FastRefreshRate
import Mathlib.Tactic

/-! Polynomial dimension and failure costs together with any fixed power saving in the weighted retention bound imply uniform decay of the scale correlation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshPowers
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound RefreshBatch PressureGaussian RefreshFrame RefreshPilot RefreshSum RefreshPlan RefreshTies PressureGrid RefreshGrid RefreshSupport RefreshRetention RefreshRate
open scoped Classical

variable {m : ℕ} {κ : Type} [Fintype κ] {P : Plan m κ} {L : κ → Limits m}
  {k H p a u : ℝ} {I : Finset κ}

/-- u allows a constant times any fixed power of log p. We absorb
constants in the other polynomial bounds by leaving slack in the exponents. -/
structure Local (P : Plan m κ) (L : κ → Limits m) (I : Finset κ) (k H p a u : ℝ) : Prop where
  block : 0 < k
  horizon : 0 < H
  dim : (m : ℝ) ≤ p ^ (40:ℝ)
  groups : (Fintype.card κ : ℝ) ≤ p ^ (40:ℝ)
  size : I.card * k ≤ 3*H
  tail : ∀ j, (joint (Axis m)).real (L j).bad ≤ p ^ (-120:ℝ)
  cap : ∀ j ∈ I, |(L j).cap| ≤ u/H
  saving : ∀ j ∈ I, (joint (Axis m)).real (L j).miss * expected P j ≤ k^2*(u*p^(-a))
  other : ∀ j ∉ I, (L j).cap = 0 ∧ (L j).miss = ∅

theorem Local.rates (h : Local P L I k H p a u) (hp : 1 ≤ p) (ha : a ≤ 1)
    (hu : u ≤ p^(a/5)) : Rates P L I k H (p^(-(a/5))) := by
  have hp' := zero_lt_one.trans_le hp
  have hh := h.horizon
  refine ⟨h.block,hh,by positivity,h.size,?_,?_,?_,h.other⟩
  · have ht : ∑ j, (joint (Axis m)).real (L j).bad ≤
        (Fintype.card κ:ℝ) * p^(-120:ℝ) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => h.tail j)
    unfold rare
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul h.dim (mul_le_mul_of_nonneg_right h.groups (by positivity :
      0 ≤ p^(-120:ℝ))) (by positivity) (by positivity)).trans ?_
    rw [← rpow_add hp',← rpow_add hp',← rpow_mul_natCast hp'.le]
    apply rpow_le_rpow_of_exponent_le hp
    push_cast
    linarith
  · intro j hj
    refine (h.cap j hj).trans ((div_le_div_of_nonneg_right hu hh.le).trans_eq ?_)
    rw [rpow_neg hp'.le]
    field_simp
  intro j hj
  refine (h.saving j hj).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg k)
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ p^(-a))).trans_eq ?_
  rw [← rpow_add hp',← rpow_mul_natCast hp'.le]
  push_cast
  ring_nf

theorem logs (K d : ℝ) (ha : 0 < a) :
    ∀ᶠ p : ℝ in atTop, K * (log p)^d ≤ p^(a/5) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop d (show 0 < a/5 by positivity)).tendsto_div_nhds_zero
    ).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)]
    with p hi hp
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < p^(a/5)),one_mul] at hi
  exact hi.le


/-- The redraw plan may depend on the amplitude. The menu and statistic
are held fixed while computing the derivative. -/
def Witness (A : Grid m) (p a u t : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Q : Plan m ι) (J : ι → Limits m)
    (R : Rotation m) (s : Finset ι) (b Y : ℝ),
    Local Q J s b Y p a u ∧ ∀ j, Check A R Q J t j

theorem Witness.bound {A : Grid m} {t : ℝ} (h : Witness A p a u t)
    (hw : HalfWidth A) (hp : 1 ≤ p) (ha : a ≤ 1) (hu : u ≤ p^(a/5)) :
    |PressureScore.corr (PressureGrid.rate A) t| ≤ 15*p^(-(a/5)) := by
  obtain ⟨ι,_,Q,J,R,s,b,Y,hl,hc⟩ := h
  exact small_corr (hl.rates hp ha hu) hw hc

open PressureSlope

def Experiments {d : ℝ → ℕ} (G : ∀ p, Grid (d p)) :=
  ∃ a ∈ Ioc (0:ℝ) 1, ∃ K D : ℝ, ∀ᶠ p in atTop,
    HalfWidth (G p) ∧ ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
      Witness (G p) p a (K * (log p)^D) t

theorem Experiments.correlation {d : ℝ → ℕ} {G : ∀ p, Grid (d p)} (h : Experiments G) :
    ∀ ε > (0:ℝ), ∀ᶠ p in atTop, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
      |PressureScore.corr (PressureGrid.rate (G p)) t| ≤ ε := by
  obtain ⟨a,⟨ha,ha'⟩,K,D,h⟩ := h
  intro ε he
  have ht := (tendsto_rpow_neg_atTop (show 0 < a/5 by positivity)).const_mul 15
  rw [mul_zero] at ht
  filter_upwards [h,logs K D ha,eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds he)]
    with p hh hu hp hr t htp
  exact ((hh.2 t htp).bound hh.1 hp ha' hu).trans hr.le

end OracleCount.Penalised.Extreme.Fast.RefreshPowers

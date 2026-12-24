module

public import Intrinsic.Budget
import Mathlib.Tactic

/-! A fixed block mesh can be picked before the sample size. It suffices
to repair that mesh at negligible cost in probability. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic
open GeneralPilot Budget SharpRisk SharpCount

def meshCost (f : ℝ → ℝ) (t : ℝ) (q n : ℕ) (X : Fin n → ℝ) :=
  ∑ J ∈ Finset.range (blocks q n), blockP t (ext f) X (blocks q n) (q*q) J

variable {f : ℝ → ℝ} {t ε δ : ℝ}

theorem mesh_close (h : H1Density f) (ht : 0 ≤ t) (he : 0 < ε) (hd : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ Mostly f δ fun n X =>
      meshCost f t q n X ≤ pricedLoss f t X + ε*(n:ℝ)^(1/3:ℝ) := by
  have he' : 0 < δ*ε/2 := by positivity
  have hm := mesh_limitP h.dens ht
  rw [priceG_ext] at hm
  obtain ⟨q,hq,hq'⟩ := ((eventually_gt_atTop 0).and
    (hm.eventually_lt_const (lt_add_of_pos_right _ he'))).exists
  refine ⟨q,hq,Mostly.of_bad ?_⟩
  filter_upwards [(blockSumP_tendsto ht h.dens hq hq).eventually_lt_const hq',
    (priced_mean h ht).eventually_const_lt (sub_lt_self _ he'), eventually_gt_atTop 0]
    with n hu hl hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [sampleLaw, ← h.law_ext] at hl ⊢
  simp only [← pricedLoss_ext f] at hl ⊢
  have hI : ∀ J ∈ Finset.range (blocks q n), Integrable
      (fun X => blockP t (ext f) X (blocks q n) (q*q) J) (iidLaw (densLaw (ext f)) n) :=
    fun J hJ => integrable_blockP ht h.dens hn (Nat.mul_pos hq hq) (Finset.mem_range.mp hJ)
  rw [← integral_finsetSum _ hI,div_lt_iff₀ hT] at hu
  rw [lt_div_iff₀ hT] at hl
  have hi := (integrable_finsetSum _ hI).sub (integrable_priced ht h.dens hn)
  have hh := markov_scale (C := δ*ε) (ae_of_all _ fun X => sub_nonneg.mpr
    (priced_le_blocks ht h.dens X (blocks_pos hq hn) (Nat.mul_pos hq hq))) hi
    (by rw [integral_sub (integrable_finsetSum _ hI) (integrable_priced ht h.dens hn)]
        linarith) hT he
  rw [mul_div_cancel_right₀ _ he.ne'] at hh
  have := sampleLaw_prob h n
  rw [sampleLaw, ← h.law_ext] at this
  refine (measureReal_mono ?_).trans hh
  intro X hx
  change ¬ meshCost f t q n X ≤ _ at hx
  exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact (not_le.mp hx).le)

/-- Compare only to the upstream finite block construction. -/
def Repairs (f : ℝ → ℝ) (A : Menu) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → WHP f fun n X =>
    ∃ B, FreePartition B ∧ A n X B ∧
      n * histLoss f X B + t * B.card ≤ meshCost f t q n X + ε * (n:ℝ)^(1/3:ℝ)

theorem Repairs.access {A : Menu} (hr : Repairs f A) (h : H1Density f) : PriceAccess f A := by
  intro t ht ε he δ hd
  obtain ⟨q,hq,hm⟩ := mesh_close h ht.le (half_pos he) (half_pos hd)
  refine (hm.and ((hr t ht q hq _ (half_pos he)).mostly (half_pos hd))).transfer
    (by linarith) (Eventually.of_forall fun n X hx => ?_)
  obtain ⟨h1,B,hB,hA,h2⟩ := hx
  exact ⟨B,hB,hA,by linarith⟩

end OracleCount.Intrinsic

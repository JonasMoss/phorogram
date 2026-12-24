module
public import HaarRisk.DictCode
public import HaarRisk.DictLocal
public import HaarRisk.DictQuantTest
public import HaarRisk.DictUnion
public import HaarRisk.DictTruncate
public import HaarRisk.FiniteRate
import Mathlib.Tactic

/-! The local leaf budget of a finite dictionary. The budget coefficient
is chosen before the balance parameter or truncation threshold. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk AlmostSure
variable {f : ℝ → ℝ}

theorem dict_budget (hf : H1Density f) {C u v d : ℝ}
    (hC : 0 ≤ C) (hu : 0 < u) (huv : u < v) (hv : v < 1) (hd : 0 < d)
    (hfd : ∀ x ∈ Icc u v, d ≤ f x) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) (η τ : ℝ), 0 < η → 0 < τ →
    ∀ D : ℕ → ℝ → ℝ → Finset ℝ, (∀ n l r, (D n l r).card ≤ q) →
    Sure f fun n X => ∀ T : Tree, T.Valid η 0 1 → T.Allowed (D n) 0 1 →
      (∀ e ∈ T.bins 0 1, τ ≤ widthScale n*(e.2-e.1)) →
      widthScale n^2 * lossOf f X (T.bins 0 1) ≤ C+1 →
      ((pricedList u v (T.bins 0 1)).card:ℝ) ≤ K*((q:ℝ)+1)^2 * widthScale n := by
  obtain ⟨H,hH,test⟩ := dict_test_quant hf (half_pos hd) hC
  refine ⟨32*H,by positivity,fun q η τ hη hτ D hD => ?_⟩
  let z := 4*((q:ℝ)+1)
  have hz : 1 < z := by unfold z; linarith [Nat.cast_nonneg (α := ℝ) q]
  let a := Real.log z
  have ha : 0 < a := Real.log_pos hz
  let K := H*z^2
  have hK : 0 < K := by have := zero_lt_one.trans hz; unfold K; positivity
  have hke : 32*H*((q:ℝ)+1)^2 = 2*K := by unfold K z; ring
  rw [hke]
  obtain ⟨w,hw,trim⟩ := dict_local hf hη hu huv hv hd hfd
  choose M hM using fun n j => dict_code_quant q (D n) (hD n) j
  let S := fun n j => (M n j).filter fun B => B.card = j
  have hc : ∀ n j, ((S n j).card:ℝ) ≤ Real.exp (a*j) :=
    fun n j => (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hM n j).1
  let E := fun (n : ℕ) (B : Bins) => {X : Fin n → ℝ |
    FreePartition B ∧ (a+1)*(B.card:ℝ) ≤ (a+2)*(shortList w B).card ∧
    K*widthScale n ≤ ((shortList w B).card:ℝ) ∧
    (∀ e ∈ shortList w B, τ ≤ widthScale n*(e.2-e.1) ∧ ∀ x ∈ Icc e.1 e.2, d/2 ≤ f x) ∧
    widthScale n^2 * lossOf f X (shortList w B) ≤ C+1}
  have he : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, ∀ B ∈ S n j,
      (sampleLaw f n).real (E n B) ≤ Real.exp (-(a+1)*j-widthScale n) := by
    filter_upwards [test z hz.le τ hτ] with n hn j B hB
    rcases (E n B).eq_empty_or_nonempty with h|⟨X,hX⟩
    · rw [h,measureReal_empty]; positivity
    obtain ⟨hb,hcnt,hsize,hdense,_⟩ := hX
    have := sampleLaw_prob hf n
    refine (measureReal_mono (fun Y (hy : Y ∈ E n B) => hy.2.2.2.2)).trans
      ((hn (shortList w B) ⟨B,hb,Finset.filter_subset _ _⟩ hdense hsize).trans ?_)
    apply Real.exp_le_exp.mpr
    rw [← (Finset.mem_filter.mp hB).2]
    change -(a+2)*((shortList w B).card:ℝ)-widthScale n ≤ _
    linarith only [hcnt]
  apply (dict_union hf ha S hc E he).mono
  filter_upwards [scale_top.eventually_ge_atTop ((a+1)*(1/w)/K)] with n hn X hx T hT haT hwidth hr
  obtain ⟨U,hp,hprice,hsub,hdense⟩ := trim T hT
  let B := U.bins 0 1
  have hu' := hp.dict_valid hT
  have hb : FreePartition B := hu'.bins_free
  have hmem : B ∈ S n B.card := Finset.mem_filter.mpr
    ⟨(hM n B.card).2 U (hp.allowed haT) η hu' le_rfl,rfl⟩
  have hsmall := short_count hb hw
  have hlarge : (a+1)*(1/w) ≤ K*widthScale n := by rw [mul_comm K]; exact (div_le_iff₀ hK).mp hn
  have hunit : 1/w ≤ (a+1)*(1/w) := le_mul_of_one_le_left (by positivity) (by linarith)
  have hle : ((pricedList u v (T.bins 0 1)).card:ℝ) ≤ B.card :=
    Nat.cast_le.mpr (Finset.card_le_card hprice)
  by_contra! hbad
  apply hx B.card B hmem
  refine ⟨hb,by linarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ a+1 by positivity)],by linarith,fun e he => ⟨hwidth e (hsub he),hdense e he⟩,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hr
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun e he _ => SharpRisk.binLossOf_nonneg (hT.bins_free.proper e he).2.1.le)

end OracleCount.HaarRisk

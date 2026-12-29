module
public import HistogramAIC.LikelihoodScoreTests
import Mathlib.Tactic

/-! Transfer a small iid probability on one block record to the Poisson law.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace ScorePair

open Growth MeasureTheory

namespace Transfer
open ProbabilityTheory

variable {n j : ℕ}

theorem second (r : ℝ≥0) :
    HasSum (fun k : ℕ => (poissonMeasure r).real {k} * ((k:ℝ)-r)^2) (r:ℝ) := by
  let p := fun k : ℕ => (poissonMeasure r).real {k}
  have h : HasSum p 1 := by simpa only [p,poissonMeasure_real_singleton] using
    hasSum_one_poissonMeasure r
  have step (k : ℕ) : p (k+1) * ((k:ℝ)+1) = (r:ℝ)*p k := by
    simp only [p,poissonMeasure_real_singleton,Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
  have h1 : HasSum (fun k : ℕ => p k * k) (r:ℝ) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,
      Nat.cast_one,step,mul_one] using
      ((h.mul_left (r:ℝ)).congr_fun (g:=fun k => p (k+1)*((k:ℝ)+1)) step)
  have h2 : HasSum (fun k : ℕ => p k * k * ((k:ℝ)-1)) ((r:ℝ)*r) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero,Nat.cast_add,
      Nat.cast_one,step,add_sub_cancel_right]
    exact (h1.mul_left (r:ℝ)).congr_fun (fun _ => by ring)
  have hh := (h2.add (h1.mul_left (1-2*(r:ℝ)))).add (h.mul_left ((r:ℝ)^2))
  convert hh.congr_fun (g:=fun k : ℕ => p k*((k:ℝ)-r)^2) (fun k => by ring) using 1
  ring

theorem poisson_tail (r : ℝ≥0) (hn : 0 < (n:ℝ)) :
    (poissonMeasure r).real {k : ℕ | (n:ℝ) < ((k:ℝ)-r)^2} ≤ (r:ℝ)/n := by
  let S := {k : ℕ | (n:ℝ) < ((k:ℝ)-r)^2}
  have hm : MeasurableSet S := Set.to_countable S |>.measurableSet
  have h := hasSum_integral_poissonMeasure (r:=r)
    ((integrable_const (μ:=poissonMeasure r) (1:ℝ)).indicator hm)
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at h
  apply (le_div_iff₀ hn).mpr
  refine hasSum_le ?_ (h.mul_right (n:ℝ)) (second r)
  intro k
  rw [poissonMeasure_real_singleton,smul_eq_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk,one_mul]
    exact le_of_lt hk
  rw [indicator_of_notMem hk,zero_mul]
  exact sq_nonneg _

theorem near_atom {r : ℝ≥0} {k : ℕ} (hr : 0 < (r:ℝ))
    (h : ((k:ℝ)-r)^2 ≤ 2*r) :
    atom k ≤ exp 2 * (poissonMeasure r).real {k} := by
  have he : (k:ℝ) ≤ r * exp ((k:ℝ)/r-1) := by
    rw [← div_le_iff₀' hr]
    linarith [add_one_le_exp ((k:ℝ)/r-1)]
  have hu : -(k:ℝ)+k*((k:ℝ)/r-1) ≤ 2 + -(r:ℝ) := by
    field_simp
    nlinarith
  rw [atom,poissonMeasure_real_singleton,poissonMeasure_real_singleton,NNReal.coe_natCast,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he k) (exp_pos _).le).trans ?_
  rw [mul_pow,← exp_natCast_mul,mul_comm ((r:ℝ)^k),← mul_assoc,← exp_add,← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (by positivity)


def region (i : Fin (j+1)) := Ioc (start i) (stop i)
def intensity (n : ℕ) (s : Set ℝ) : ℝ≥0 := n*(linearLaw s).toNNReal

theorem split (i : Fin (j+1)) (w : Batch) :
    record i w (stop i) + countIn (region i)ᶜ w = w.1 := by
  simp only [record,PoissonGrid.cell,min_self]
  change countIn (region i) w + countIn (region i)ᶜ w = _
  unfold countIn
  rw [← Finset.sum_add_distrib]
  apply Eq.trans _ (show (∑ _ : Fin w.1, (1:ℕ)) = w.1 by simp)
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : w.2 k ∈ region i
  · rw [ite_eq_left hk,ite_eq_right (show w.2 k ∉ (region i)ᶜ from fun h => h hk)]
  rw [ite_eq_right hk,ite_eq_left (show w.2 k ∈ (region i)ᶜ from hk)]

theorem outside (n : ℕ) (i : Fin (j+1)) :
    IndepFun (record i) (countIn (region i)ᶜ) (law n) := by
  let A : Bool → Set ℝ := fun b => if b then region i else (region i)ᶜ
  let S : Bool → ℝ → Set ℝ := fun b t => if b then PoissonGrid.cell i t else (region i)ᶜ
  have hd : Pairwise (fun b c => Disjoint (A b) (A c)) := by
    intro b c h
    cases b <;> cases c <;> simp_all [A,Set.disjoint_left]
  have hm (b t) : MeasurableSet (S b t) := by
    cases b
    · exact measurableSet_Ioc.compl
    exact measurableSet_Ioc
  have hs (b t) : S b t ⊆ A b := by
    cases b
    · exact Subset.rfl
    exact fun _ hx => ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  have hi := (independent_regions linearLaw n hd hm hs).indepFun
    (show true ≠ false by decide)
  exact hi.comp measurable_id (measurable_pi_apply (0:ℝ))

theorem count_law {s : Set ℝ} (hs : MeasurableSet s) (F : Set ℕ) :
    (law n).real (countIn s ⁻¹' F) = (poissonMeasure (intensity n s)).real F := by
  rw [← map_measureReal_apply (measurable_countIn hs) (Set.to_countable F).measurableSet,
    law,countIn_law linearLaw n hs]
  rfl

variable {G : Set (ℝ → ℕ)} {i : Fin (j+1)}

def slice (i : Fin (j+1)) (G : Set (ℝ → ℕ)) (k : ℕ) :=
  record i ⁻¹' (G ∩ {z | z (stop i) = k})

theorem slice_le (hg : MeasurableSet G) {k : ℕ} (hk : k ≤ n) :
    (law n).real (slice i G k) * (poissonMeasure (intensity n (region i)ᶜ)).real {n-k} ≤
      atom n * (iid n).real ((record i ∘ draw n) ⁻¹' G) := by
  have h : MeasurableSet (G ∩ {z | z (stop i) = k}) :=
    hg.inter ((measurable_pi_apply _) (measurableSet_singleton _))
  have hind := (outside n i).measure_inter_preimage_eq_mul _ _ h (measurableSet_singleton (n-k))
  have eq : (law n).real (slice i G k ∩ countIn (region i)ᶜ ⁻¹' {n-k}) =
      (law n).real (slice i G k) * (poissonMeasure (intensity n (region i)ᶜ)).real {n-k} := by
    rw [← count_law (s:=(region i)ᶜ) measurableSet_Ioc.compl,measureReal_def,slice,hind,
      ENNReal.toReal_mul]
    rfl
  rw [← eq]
  have hh : (law n).real (record i ⁻¹' G ∩ {w | w.1 = n}) =
      atom n * (iid n).real ((record i ∘ draw n) ⁻¹' G) := by
    rw [law,poissonSample_event ((record_meas i) hg)]
    rfl
  rw [← hh]
  refine measureReal_mono ?_
  rintro w ⟨⟨hw,h₁⟩,h₂⟩
  change record i w (stop i) = k at h₁
  change countIn (region i)ᶜ w = n-k at h₂
  exact ⟨hw,show w.1 = n by rw [← split i w,h₁,h₂,Nat.add_sub_of_le hk]⟩


theorem means (n : ℕ) (i : Fin (j+1)) :
    (intensity n (region i)ᶜ:ℝ) = n - (intensity n (region i):ℝ) ∧
      (intensity n (region i):ℝ) ≤ n*(2*Pair.width j) := by
  have hp := (Search.Blocks.mass ((equal_blocks j).1.lo i)
    ((equal_blocks j).2 i).le ((equal_blocks j).1.hi i)).2
  rw [Pair.block_width] at hp
  have hc := measureReal_compl (μ:=linearLaw) (show MeasurableSet (region i) from measurableSet_Ioc)
  rw [probReal_univ] at hc
  simp only [intensity,NNReal.coe_mul,NNReal.coe_natCast,ENNReal.coe_toNNReal_eq_toReal,
    ← measureReal_def,hc]
  exact ⟨by ring,mul_le_mul_of_nonneg_left hp (by positivity)⟩

theorem slice_bound {C : ℝ} (hC : 1 ≤ C) (hc : ∀ m : ℕ, 0 < m → 1 ≤ C*√m*atom m)
    (hn : 16 ≤ (n:ℝ)) (hw : Pair.width j ≤ 1/4)
    (hg : MeasurableSet G) (hp : (iid n).real ((record i ∘ draw n) ⁻¹' G) ≤ 4/(n:ℝ)^4)
    {k : ℕ} (h : ((k:ℝ)-(intensity n (region i):ℝ))^2 ≤ n) :
    k < n ∧ (law n).real (slice i G k) ≤ C*√n*exp 2*(4/(n:ℝ)^4) := by
  let r := intensity n (region i)ᶜ
  obtain ⟨he,hu⟩ := means n i
  have hhalf : (intensity n (region i):ℝ) ≤ n/2 := by
    linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) n)]
  have hk : k < n := by
    by_contra! hh
    have hx : (n:ℝ) ≤ k := by exact_mod_cast hh
    nlinarith [sq_nonneg ((k:ℝ)-(intensity n (region i):ℝ)-n/2)]
  have hr : 0 < (r:ℝ) := by unfold r; linarith
  have hm : ((↑(n-k:ℕ):ℝ)-r)^2 ≤ 2*r := by
    rw [Nat.cast_sub hk.le]
    unfold r
    rw [he]
    nlinarith
  have low : 1 ≤ C*√n*exp 2*(poissonMeasure r).real {n-k} := by
    rw [mul_assoc]
    refine (hc (n-k) (by omega)).trans (mul_le_mul ?_ (near_atom hr hm)
      (by unfold atom; positivity) (by have : 0 < C := zero_lt_one.trans_le hC; positivity))
    have : 0 < C := by linarith
    gcongr
    omega
  refine ⟨hk,?_⟩
  have small := (slice_le hg hk.le).trans
    (mul_le_mul (show atom n ≤ 1 by unfold atom; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ) hp measureReal_nonneg zero_le_one)
  rw [one_mul] at small
  calc
    _ ≤ 1 * (law n).real (slice i G k) := by simp
    _ ≤ C*√n*exp 2*(poissonMeasure r).real {n-k} * (law n).real (slice i G k) :=
      mul_le_mul_of_nonneg_right low measureReal_nonneg
    _ ≤ _ := by
      rw [mul_assoc,mul_comm ((poissonMeasure r).real _)]
      exact mul_le_mul_of_nonneg_left small (by have : 0 < C := zero_lt_one.trans_le hC; positivity)


theorem total {C : ℝ} (hC : 1 ≤ C) (hc : ∀ m : ℕ, 0 < m → 1 ≤ C*√m*atom m)
    (hn : 16 ≤ (n:ℝ)) (hw : Pair.width j ≤ 1/4)
    (hg : MeasurableSet G) (hp : (iid n).real ((record i ∘ draw n) ⁻¹' G) ≤ 4/(n:ℝ)^4) :
    (law n).real (record i ⁻¹' G) ≤ 2*Pair.width j + n*(C*√n*exp 2*(4/(n:ℝ)^4)) := by
  let r := intensity n (region i)
  let S := {k : ℕ | (n:ℝ) < ((k:ℝ)-r)^2}
  let I := (Finset.range n).filter (· ∉ S)
  have hn' : 0 < (n:ℝ) := by linarith
  have htail : (law n).real (countIn (region i) ⁻¹' S) ≤ 2*Pair.width j := by
    rw [count_law (show MeasurableSet (region i) from measurableSet_Ioc)]
    exact (poisson_tail r hn').trans ((div_le_iff₀ hn').mpr
      ((means n i).2.trans_eq (mul_comm _ _)))
  have bd (k : ℕ) (hk : k ∉ S) := slice_bound hC hc hn hw hg hp
    (k:=k) (le_of_not_gt hk)
  have sub : record i ⁻¹' G ⊆ (countIn (region i) ⁻¹' S) ∪ ⋃ k ∈ I, slice i G k := by
    intro w hw'
    by_cases h : record i w (stop i) ∈ S
    · left
      simpa only [record,PoissonGrid.cell,min_self,mem_preimage,region] using h
    right
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bd _ h).1,h⟩,hw',rfl⟩
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add htail ((measureReal_biUnion_finset_le _ _).trans ?_)
  apply (Finset.sum_le_sum (s:=I) (fun k hk => (bd k (Finset.mem_filter.mp hk).2).2)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc' : I.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have := zero_lt_one.trans_le hC
  gcongr


theorem rate (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2*Broad.block n + n*(C*√n*exp 2*(4/(n:ℝ)^4)) ≤ failureLimit n := by
  have hi : Bound (fun n => 4/(n:ℝ)^4) (-4) 0 := by
    apply ((monoBound (-4) 0).scale 4).rewrite
    filter_upwards [Growth.pos] with n hn
    simp [mon,rpow_neg hn.1.le,div_eq_mul_inv]
  have ht : Bound (fun n => (n:ℝ)*(C*√n*exp 2*(4/(n:ℝ)^4))) (-(1/3)+2/25) (1/3) :=
    (Growth.sample.mul ((((Growth.sample.sqrt.scale C).mul (Growth.const (exp 2))).mul hi))).fit
      (by norm_num)
  have hf : Bound (fun n => (failureLimit n)⁻¹) (1/8) 0 := by
    apply (monoBound (1/8) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp [mon,failureLimit,rpow_neg hn.1.le]
  have lim := (((block_upper.scale 2).add ht).div hf).vanish (by norm_num)
  filter_upwards [lim.eventually (ge_mem_nhds zero_lt_one),Growth.pos] with n h hn
  have := hn.1
  have hp : 0 < failureLimit n := by unfold failureLimit; positivity
  exact ((div_le_iff₀ hp).mp h).trans_eq (one_mul _)

end Transfer

theorem record_transfer : RecordTransfer := by
  obtain ⟨C,hC,hc⟩ := atom_bound
  have small := block_upper.vanish (by norm_num)
  filter_upwards [Transfer.rate C,small.eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (16:ℝ)] with n hr hw hn
  intro i G hg hp
  exact (Transfer.total hC hc hn hw hg hp).trans hr

namespace Tuning
variable {c M : ℝ} (T : Tuning c M)

theorem poisson_increments (hm : 0 < M) : T.Rare := T.rare hm record_transfer

theorem of_changes (hc : 0 < c) (hcM : c ≤ M) (hs : T.Changes) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  T.of_transfer hc hcM record_transfer hs

end Tuning
end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

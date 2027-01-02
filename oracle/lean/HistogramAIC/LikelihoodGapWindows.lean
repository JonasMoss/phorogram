module
public import HistogramAIC.LikelihoodGapTrial
import Mathlib.Tactic

/-! Large spacings in every sufficiently long rank interval.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory ProbabilityTheory Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n m : ℕ} {t : ℝ} {X : Sample n}

def missed (s : Finset (Fin n)) (t : ℝ) : Set (Sample n) :=
  (s : Set (Fin n)).pi (fun _ => Iic t)

theorem missed_bound [NeZero n] (s : Finset (Fin n)) (ht : 0 ≤ t) :
    (iid n).real {X | spacing (sortedMass X) ∈ missed s t} ≤
      exp 1 * √(n:ℝ) * exp (-(s.card:ℝ)*exp (-t)) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have h : MeasurableSet (missed s t) :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Iic)
  refine (iid_transfer h).trans (mul_le_mul cost_bound ?_ measureReal_nonneg (by positivity))
  have he : (expMeasure 1).real (Iic t) = 1-exp (-t) := by
    rw [← pdf_integral _ measurableSet_Iic,← cdf_expMeasure_eq_integral zero_lt_one,
      cdf_expMeasure_eq zero_lt_one,ite_eq_left ht,one_mul]
  rw [Measure.real_def,missed,gaps,Measure.pi_pi_finset,ENNReal.toReal_prod,
    Finset.prod_const,neg_mul,← mul_neg,exp_natCast_mul]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg
  change (expMeasure 1).real (Iic t) ≤ _
  rw [he]
  linarith [add_one_le_exp (-exp (-t))]

def Windows (X : Sample n) (m : ℕ) (t : ℝ) : Prop :=
  ∀ a b : Fin n, a.val + m ≤ b.val →
    ∃ i ∈ Finset.Ioc a b, t < spacing (sortedMass X) i

theorem windows_bound [NeZero n] (m : ℕ) (ht : 0 ≤ t) :
    (iid n).real {X | ¬ Windows X m t} ≤
      n^2 * (exp 1 * √(n:ℝ) * exp (-(m:ℝ)*exp (-t))) := by
  let B (p : Fin n × Fin n) : Set (Sample n) :=
    {X | p.1.val + m ≤ p.2.val ∧ spacing (sortedMass X) ∈ missed (Finset.Ioc p.1 p.2) t}
  have hs : {X : Sample n | ¬ Windows X m t} ⊆ ⋃ p, B p := by
    intro X h
    simp only [mem_ofPred,Windows] at h
    push Not at h
    obtain ⟨a,b,h,h'⟩ := h
    exact mem_iUnion.mpr ⟨(a,b),h,h'⟩
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  have hb (p : Fin n × Fin n) : (iid n).real (B p) ≤
      exp 1 * √(n:ℝ) * exp (-(m:ℝ)*exp (-t)) := by
    by_cases h : p.1.val + m ≤ p.2.val
    · refine (measureReal_mono (show B p ⊆ {X | spacing (sortedMass X) ∈
        missed (Finset.Ioc p.1 p.2) t} from fun _ hx => hx.2)).trans
        ((missed_bound _ ht).trans ?_)
      rw [Fin.card_Ioc]
      gcongr
      omega
    have he : B p = ∅ := by ext; simp [B,h]
    rw [he,measureReal_empty]
    positivity
  simpa [sq] using Finset.sum_le_sum (s := Finset.univ) (fun p _ => hb p)

/-- In a rank window (a,b], both endpoints of the selected bin have
ranks in [a+1,b+1] in the one-based histogram convention. -/
theorem Windows.trial (hw : Windows X m t) (reg : Regular X) (ht : 2 ≤ t)
    (a b : Fin n) (hab : a.val + m ≤ b.val) :
    ∃ l r, obs X l ∧ obs X r ∧ a.val + 1 ≤ rank X l ∧ rank X r ≤ b.val + 1 ∧
      Bin X l r ∧ binCount X l r = 1 ∧ t - log t - 3 ≤ gain X l r := by
  obtain ⟨j,hj,hgap⟩ := hw a b hab
  rw [Finset.mem_Ioc] at hj
  let i : Fin n := ⟨j.val-1,by omega⟩
  have hi : i.val+1 = j.val := by simp only [i]; omega
  let σ := Tuple.sort (fun k => OracleCount.cdf (X k))
  have hs : StrictMono (X ∘ σ) := by
    intro u v huv
    have he := Tuple.monotone_sort (fun k => OracleCount.cdf (X k)) huv.le
    have hl : X (σ u) ≤ X (σ v) :=
      (strictMonoOn_cdf.le_iff_le (Ioo_subset_Icc_self (reg.inside _))
        (Ioo_subset_Icc_self (reg.inside _))).mp he
    exact hl.lt_of_ne (fun h => huv.ne (σ.injective (reg.inj h)))
  have hr (u : Fin n) : rank X (X (σ u)) = u.val+1 := by
    unfold rank binCount
    rw [← Equiv.sum_comp σ,Finset.sum_boole,Nat.cast_id]
    have e : Finset.univ.filter (fun k => X (σ k) ∈ Ioc 0 (X (σ u))) = Finset.Iic u := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_Ioc,Finset.mem_Iic,
        (reg.inside (σ k)).1]
      exact hs.le_iff_le
    rw [e,Fin.card_Iic]
  have hlt : X (σ i) < X (σ j) := hs (show i < j by omega)
  have hl := (reg.inside (σ i)).1.le
  have hc : binCount X (X (σ i)) (X (σ j)) = 1 := by
    have he : rank X (X (σ j)) = rank X (X (σ i)) + binCount X (X (σ i)) (X (σ j)) :=
      count_add X hl hlt.le
    rw [hr,hr] at he
    omega
  have hm : t ≤ mass n (X (σ i)) (X (σ j)) := by
    rw [spacing,dite_eq_right (show j.val ≠ 0 by omega),mul_comm] at hgap
    exact hgap.le
  obtain ⟨e,g⟩ := singleton_trial hl (reg.inside (σ j)).2.le hlt hc ht hm
  exact ⟨_,_,⟨σ i,rfl⟩,⟨σ j,rfl⟩,by rw [hr]; omega,by rw [hr]; omega,e,hc,g⟩

namespace Pair

theorem windows_event {α δ : ℝ} (ha : 0 < α) (hd : 0 < δ) (hu : δ < 1) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (1-δ)*center n ∧ ∀ m : ℕ, α*n ≤ m*scale n →
      (iid n).real {X | ¬ Windows X m ((1-δ)*center n)} ≤ 1/(n:ℝ)^4 := by
  have hp : 0 < δ*2/3 := by positivity
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := (isLittleO_log_rpow_atTop hp).bound (show 0 < α/8 by positivity)
  filter_upwards [hlog.eventually_ge_atTop (3/(1-δ)),scales.2.1.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hlim,eventually_ge_atTop 3] with n hl hf he hn
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have : NeZero n := ⟨by omega⟩
  have ht : 2 ≤ (1-δ)*center n := by
    rw [div_le_iff₀ (by linarith : 0 < 1-δ)] at hl
    unfold center
    linarith
  refine ⟨ht,fun m hm => ?_⟩
  have hbase : α ≤ m*exp (-center n) := by
    apply le_of_mul_le_mul_left _ hn0
    rw [mul_left_comm,root_exp (by omega),mul_comm _ α]
    exact hm.trans (mul_le_mul_of_nonneg_left
      (div_le_self (by unfold root; positivity) hf) (by positivity))
  have hpow : 8*log n ≤ α*exp (δ*center n) := by
    simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg (show 1 ≤ (n:ℝ) by linarith)),
      abs_of_pos (exp_pos _),rpow_def_of_pos hn0] at he
    rw [show δ*center n = log n*(δ*2/3) by unfold center; ring]
    linarith
  have hbig : 8*log n ≤ m*exp (-((1-δ)*center n)) := by
    rw [show -((1-δ)*center n) = -center n + δ*center n by ring,exp_add,← mul_assoc]
    exact hpow.trans (mul_le_mul_of_nonneg_right hbase (exp_pos _).le)
  have hb : exp (-(m:ℝ)*exp (-((1-δ)*center n))) ≤ 1/(n:ℝ)^8 := by
    rw [one_div,← exp_log (show 0 < (n:ℝ)^8 by positivity),← exp_neg,exp_le_exp,log_pow]
    push_cast
    linarith
  have hc : exp 1 * √(n:ℝ) ≤ (n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [exp_one_lt_d9]) (by nlinarith [sq_sqrt hn0.le])
      (by positivity) hn0.le
  refine (windows_bound m (by linarith : 0 ≤ (1-δ)*center n)).trans ?_
  calc
    _ ≤ (n:ℝ)^2 * ((n:ℝ)^2 * (1/(n:ℝ)^8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hc hb (by positivity) (by positivity)) (by positivity)
    _ = _ := by field_simp

end Pair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

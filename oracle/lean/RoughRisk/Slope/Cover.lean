module

public import RoughRisk.Slope.Unique

/-! # The set of steep points is small

`Flat f c e K x`: every interval I in [c,e] with x in I has b(I)² ≤ K² |I|³. If the sum of
b(I)^(2/3) is at most V for the families in [c,e], the other points have measure at most
5 V K^(-2/3), by Vitali's covering lemma. -/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f : ℝ → ℝ} {c e K V x : ℝ}

/-- The sum of b(I)^(2/3) is at most V for all families in [c,e]. -/
def RoughOn (f : ℝ → ℝ) (c e V : ℝ) : Prop :=
  ∀ S, Family S → (∀ I ∈ S, c ≤ I.1 ∧ I.2 ≤ e) → rough f S ≤ V

/-- Every interval of [c,e] around x has b(I)² ≤ K² |I|³. -/
def Flat (f : ℝ → ℝ) (c e K x : ℝ) : Prop :=
  ∀ l r, c ≤ l → l < r → r ≤ e → l ≤ x → x ≤ r → bias f l r ≤ K^2 * (r-l)^3

/-- A steep interval is short. -/
theorem steep_short {L b : ℝ} (hK : 0 < K) (hL : 0 ≤ L) (h : K^2 * L^3 ≤ b) :
    L ≤ K ^ (-(2/3):ℝ) * b ^ (1/3:ℝ) := by
  have h1 : (K^2 * L^3) ^ (1/3:ℝ) ≤ b ^ (1/3:ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul hK.le, ← Real.rpow_mul hL] at h1
  norm_num at h1
  calc L = K ^ (-(2/3):ℝ) * (K^(2/3:ℝ) * L) := by
        rw [← mul_assoc, ← Real.rpow_add hK]; norm_num
    _ ≤ _ := by gcongr

/-- **The steep points have small measure.** -/
theorem steep_measure (hc : 0 ≤ c) (he : e ≤ 1) (hV : RoughOn f c e V) (hK : 0 < K) :
    volume {x | x ∈ Ioo c e ∧ ¬ Flat f c e K x} ≤ ENNReal.ofReal (5 * K ^ (-(2/3):ℝ) * V) := by
  let t : Set (ℝ × ℝ) := {I | c ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ e ∧ K^2 * (I.2-I.1)^3 < bias f I.1 I.2}
  have hb (I : ℝ × ℝ) : closedBall ((I.1+I.2)/2) ((I.2-I.1)/2) = Icc I.1 I.2 := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
  obtain ⟨u, hut, hd, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t
    (fun I => (I.1+I.2)/2) (fun I => (I.2-I.1)/2) 1
    (fun I hI => by have := hI.1; have := hI.2.2.1; linarith) 5 (by norm_num)
  have hu : u.Countable := hd.countable_of_nonempty_interior fun I hI => by
    rw [hb, interior_Icc]; exact nonempty_Ioo.mpr (hut hI).2.1
  have hsub : {x | x ∈ Ioo c e ∧ ¬ Flat f c e K x} ⊆
      ⋃ I ∈ u, closedBall ((I.1+I.2)/2) (5*((I.2-I.1)/2)) := by
    rintro x ⟨_, hx⟩
    simp only [Flat, not_forall, not_le] at hx
    obtain ⟨l, r, h1, h2, h3, h4, h5, h6⟩ := hx
    obtain ⟨I, hI, hJ⟩ := hcov (l, r) ⟨h1, h2, h3, h6⟩
    rw [hb] at hJ
    exact mem_biUnion hI (hJ ⟨h4, h5⟩)
  refine (measure_mono hsub).trans ((measure_biUnion_le volume hu _).trans ?_)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hmem : ∀ I ∈ s.map (Function.Embedding.subtype _), I ∈ u := by
    intro I hI
    obtain ⟨J, _, rfl⟩ := Finset.mem_map.mp hI
    exact J.2
  have hF : Family (s.map (Function.Embedding.subtype _)) := by
    refine ⟨fun I hI => ?_, fun I hI J hJ hIJ => ?_⟩
    · have := hut (hmem I hI)
      exact ⟨hc.trans this.1, this.2.1, this.2.2.1.trans he⟩
    · have := hd (hmem I hI) (hmem J hJ) hIJ
      simp only [Function.onFun, hb] at this
      exact this.mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have h1 := hV _ hF fun I hI => ⟨(hut (hmem I hI)).1, (hut (hmem I hI)).2.2.1⟩
  rw [rough, Finset.sum_map] at h1
  simp only [Real.volume_closedBall]
  rw [← ENNReal.ofReal_sum_of_nonneg fun I _ => by
    have := (hut I.2).2.1; linarith]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ I ∈ s, 2 * (5 * ((I.1.2 - I.1.1)/2))
      ≤ ∑ I ∈ s, 5 * K ^ (-(2/3):ℝ) * bias f I.1.1 I.1.2 ^ (1/3:ℝ) := by
        refine Finset.sum_le_sum fun I _ => ?_
        have h2 := hut I.2
        have := steep_short hK (sub_pos.mpr h2.2.1).le h2.2.2.2.le
        linarith
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Almost every point is flat for some K. -/
theorem ae_flat (hc : 0 ≤ c) (he : e ≤ 1) (hV : RoughOn f c e V) :
    ∀ᵐ x, x ∈ Ioo c e → ∃ K : ℕ, Flat f c e K x := by
  have h1 : Tendsto (fun K : ℕ => ENNReal.ofReal (5 * (K:ℝ) ^ (-(2/3):ℝ) * V)) atTop (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp
      tendsto_natCast_atTop_atTop).const_mul 5).mul_const V
    simpa using ENNReal.tendsto_ofReal this
  refine measure_mono_null (t := {x | x ∈ Ioo c e ∧ ∀ K : ℕ, ¬ Flat f c e K x}) ?_ ?_
  · intro x hx
    simpa only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp, not_exists] using hx
  · refine le_antisymm (ge_of_tendsto h1 ?_) zero_le
    filter_upwards [eventually_gt_atTop 0] with K hK
    have h2 : {x | x ∈ Ioo c e ∧ ∀ K : ℕ, ¬ Flat f c e K x} ⊆
        {x | x ∈ Ioo c e ∧ ¬ Flat f c e K x} := fun x hx => ⟨hx.1, hx.2 K⟩
    exact (measure_mono h2).trans (steep_measure hc he hV (by exact_mod_cast hK))

end OracleCount.RoughRisk

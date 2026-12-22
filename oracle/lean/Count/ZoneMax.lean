module

public import Count.TubePath
public import Count.Oscillation

/-! A local measurable event controlling all increments from the left
endpoint of a fixed zone, including jumps at its right endpoint. -/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal ENNReal

noncomputable section
@[expose] public section
namespace OracleCount

private def zoneCount (a d : ℝ) (w : Batch) (u : ℝ) : ℝ :=
  countIn (Ioc a (a+u*d)) w

private lemma zone_path (a : ℝ) {d : ℝ} (hd : 0 < d) (w : Batch) :
    zoneCount a d w 0 = 0 ∧ MonotoneOn (zoneCount a d w) (Icc (0:ℝ) 1) ∧
    ∀ m i : ℕ, i < m → (countIn (windowCell a d m i) w : ℝ) =
      zoneCount a d w (((i+1:ℕ):ℝ)/m) - zoneCount a d w ((i:ℝ)/m) := by
  refine ⟨by simp [zoneCount, countIn], ?_, ?_⟩
  · intro s _ t _ h
    have hs : Ioc a (a+s*d) ⊆ Ioc a (a+t*d) :=
      Ioc_subset_Ioc le_rfl (add_le_add_right (mul_le_mul_of_nonneg_right h hd.le) a)
    unfold zoneCount countIn
    apply Nat.cast_le.mpr
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi hj <;> first | omega | exact (hj (hs hi)).elim
  · intro m i hi
    have hmi : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
    have h₁ : a ≤ a + (i:ℝ)/m*d := le_add_of_nonneg_right (by positivity)
    have h₂ : a + (i:ℝ)/m*d ≤ a + ((i:ℝ)+1)/m*d := by gcongr; linarith
    simp only [zoneCount, windowCell, countIn, Nat.cast_sum, Nat.cast_succ,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mem_Ioc]
    split_ifs <;> norm_num <;> grind

private lemma zone_local {a d ε b y : ℝ} (hd : 0 < d) (he : 0 < ε) (hb : 0 < b) (hy : 0 ≤ y) :
    MeasurableSet[regionField (Ioc a (a+d))]
      {w | ∀ t ∈ Icc (0:ℝ) 1, |ε * zoneCount a d w t - b*t/ε| ≤ y} := by
  let m := regionField (Ioc a (a+d))
  let F (t : ℝ) (w : Batch) := |ε * zoneCount a d w t - b*t/ε|
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : MeasurableSet[m] {w | F t w ≤ y} := by
    let _ : MeasurableSpace Batch := m
    have hc : Measurable (countIn (Ioc a (a+t*d))) :=
      region_count measurableSet_Ioc measurableSet_Ioc (Ioc_subset_Ioc le_rfl
        (add_le_add_right (mul_le_of_le_one_left hd.le ht.2) a))
    have hc' : Measurable (fun w => zoneCount a d w t) :=
      (measurable_of_countable (fun i : ℕ => (i:ℝ))).comp hc
    have hf : Measurable (fun w => ε * zoneCount a d w t - b*t/ε) :=
      (measurable_const.mul hc').sub measurable_const
    exact measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  have eq : {w | ∀ t ∈ Icc (0:ℝ) 1, F t w ≤ y} =
      ⋂ k : ℕ, ⋂ i : ℕ, ⋂ _ : i ≤ k, {w | F ((i:ℝ)/k) w ≤ y} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun h k i hi => h _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi)
        (by positivity)⟩
    · intro h t ht
      rcases ht.1.eq_or_lt with h0|h0
      · simpa [← h0, F, (zone_path a hd w).1] using hy
      by_contra! hlt
      let z := (y + F t w)/2
      have hz : y < z := by unfold z; linarith
      obtain ⟨k,i,hi,hk⟩ := (mesh_detects he hb (zone_path a hd w).2.1
        (t := t) ⟨h0, ht.2⟩ (z := z) (show z < F t w by unfold z; linarith)).exists
      exact hz.not_ge (hk.trans (h k i hi))
  rw [eq]
  let _ : MeasurableSpace Batch := m
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    hm _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)⟩

theorem zone_max {n : ℕ} {T a b x : ℝ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hx : 0 < x) :
    ∃ E : Set Batch, MeasurableSet[regionField (zone T a b)] E ∧
      (batchLaw n).real Eᶜ ≤ 2*exp (-x) ∧
      ∀ w ∈ E, ∀ t ∈ Icc a b,
        |batchZ n T w t - batchZ n T w a| ≤ √(2*(b-a)*x) + 2*(1/T)*x/3 := by
  let A := a/T
  let d := (b-a)/T
  have hd : 0 < d := div_pos (sub_pos.mpr hab) hT
  have ha' : 0 ≤ A := div_nonneg ha hT.le
  have heq : A+d = b/T := by unfold A d; ring
  have hb' : A+d ≤ 1 := heq.trans_le ((div_le_one hT).mpr hb)
  let X (m i : ℕ) := countIn (windowCell A d m i)
  have hs (m i : ℕ) : MeasurableSet (windowCell A d m i) := measurableSet_Ioc
  have hm (m i : ℕ) (_ : i < m) : Measurable (X m i) := measurable_countIn (hs m i)
  have hlaw (m i : ℕ) (hi : i < m) :
      (batchLaw n).map (X m i) = poissonMeasure (windowRate (1/T) (b-a) m i) := by
    rw [show X m i = countIn (windowCell A d m i) from rfl, countIn_law _ _ (hs m i)]
    congr 1
    have hsub := (windowCell_subset A hd hi).trans (Ioc_subset_Ioc ha' hb')
    rw [uniformTime, Measure.restrict_apply (hs m i), inter_eq_self_of_subset_left hsub,
      windowCell, volume_Ioc, show A+((i:ℝ)+1)/m*d - (A+(i:ℝ)/m*d) = d/m by ring]
    apply NNReal.eq
    have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
    have hba := sub_pos.mpr hab
    rw [NNReal.coe_mul, NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (by positivity), windowRate, Real.coe_toNNReal _ (by positivity), hn]
    unfold d
    field_simp
  have hi (m : ℕ) : iIndepFun (fun i : Fin m => X m i.val) (batchLaw n) :=
    countIn_independent uniformTime n (fun i : Fin m => hs m i) (windowCell_pairwise A hd m)
  let y := √(2*(b-a)*x) + 2*(1/T)*x/3
  let E := {w | ∀ t ∈ Icc (0:ℝ) 1, |1/T * zoneCount A d w t - (b-a)*t/(1/T)| ≤ y}
  have hba := sub_pos.mpr hab
  have hy : 0 ≤ y := by unfold y; positivity
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [show zone T a b = Ioc A (A+d) by rw [heq]]
    exact zone_local hd (by positivity) hba hy
  · have h := poisson_window_oscillation (N := zoneCount A d)
      (by positivity : 0 < 1/T) hba hx hm hlaw hi (ae_of_all _ (zone_path A hd))
    exact (measureReal_mono (show Eᶜ ⊆ _ from fun w hw => by
      by_contra hh
      exact hw fun t ht => le_of_not_gt fun hlt => hh ⟨t,ht,hlt⟩)).trans h
  · intro w hw t ht
    have hu : (t-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right ht.2 a)⟩
    have he : A + (t-a)/(b-a)*d = t/T := by unfold A d; field_simp; ring
    have h := hw _ hu
    rw [zoneCount, he] at h
    rw [batchZ_inc hT hn ht.1]
    exact le_trans (le_of_eq (congrArg abs (by
      change ((countIn (zone T a t) w:ℝ) - T^2*(t-a))/T =
        1/T * countIn (zone T a t) w - (b-a)*((t-a)/(b-a))/(1/T)
      field_simp))) h

end OracleCount

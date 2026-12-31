import MenuOrder.Weight
import Count.ZoneMax
import Count.TubeProb
import CountClt.PointsLaw
import CountClt.WindowMoments

/-! # A place is rarely almost the lowest point nearby

Z is the centred Poisson path in the units of the block, with jumps 1/T. The chance that Z stays
above Z(t) - h - B|s - t| to the right of t and above Z(t) - h' - B|s - t| to the left, for all s
within ω of t, is at most C h (h' + 1/T) (`near_batch`), if Z moves by at most M. The first factor comes from the right of t, where Z falls without jumps. The
second comes from the left, where Z falls by jumps of size 1/T.

`oracle/notes/many-knots-rate.md`, section 5. -/

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.MenuOrder
open CLT

/-- One side, in terms of independent counts in m cells. -/
theorem side_bound {m : ℕ} {a b : ℝ≥0} (ha : 0 < a) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Fin m → Ω → ℕ} (hN : ∀ i, Measurable (N i))
    (hlaw : ∀ i, P.map (N i) = poissonMeasure a) (hi : iIndepFun N P) (s x : ℝ) {C : ℝ}
    (hC : 0 ≤ C) :
    P.real {w | Stays (fun k => s*((k:ℝ)-b)) x (fun i => N i w) ∧
      1 ≤ ENNReal.ofReal C * ∏ i, weight a b (N i w)} ≤ C * stay (stepLaw s b) m x := by
  have h := tilt_stay (weight_law b ha) (step_int s b) m x hC
  have e := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hN i).aemeasurable).1 hi
  simp only [hlaw] at e
  rw [← e, map_measureReal_apply (measurable_pi_iff.2 hN) (.of_discrete)] at h
  exact h

variable {n : ℕ} {T ω : ℝ} {m : ℕ}

theorem cell_eq (hω : 0 < ω) (hm : 0 < m) : ω/m*m = ω := by
  have : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-- The path at the cell ends to the right. -/
theorem path_right (hT : 0 < T) (hn : (n:ℝ) = T^3) {η : ℝ} (hη : 0 ≤ η) (t : ℝ) (w : Batch) {k : ℕ}
    (hk : k ≤ m) : batchZ n T w (t+k*η) - batchZ n T w t = ∑ i : Fin m, if i.val < k then
      ((countIn (zone T (t+i*η) (t+(i+1)*η)) w:ℝ) - T^2*η)/T else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then
    ((countIn (zone T (t+i*η) (t+(i+1)*η)) w:ℝ) - T^2*η)/T else 0) m, ← Finset.sum_filter]
  have : (Finset.range m).filter (· < k) = Finset.range k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]
  clear this hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have := batchZ_inc (a := t+k*η) (b := t+(k+1)*η) hT hn (by linarith) w
    rw [show t+(k+1)*η-(t+k*η) = η by ring] at this
    push_cast; rw [← this]; ring

/-- The path at the cell ends to the left. -/
theorem path_left (hT : 0 < T) (hn : (n:ℝ) = T^3) {η : ℝ} (hη : 0 ≤ η) (t : ℝ) (w : Batch) {k : ℕ}
    (hk : k ≤ m) : batchZ n T w (t-k*η) - batchZ n T w t = ∑ i : Fin m, if i.val < k then
      -((countIn (zone T (t-(i+1)*η) (t-i*η)) w:ℝ) - T^2*η)/T else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then
    -((countIn (zone T (t-(i+1)*η) (t-i*η)) w:ℝ) - T^2*η)/T else 0) m, ← Finset.sum_filter]
  have : (Finset.range m).filter (· < k) = Finset.range k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]
  clear this hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have := batchZ_inc (a := t-(k+1)*η) (b := t-k*η) hT hn (by linarith) w
    rw [show t-k*η-(t-(k+1)*η) = η by ring] at this
    push_cast; rw [neg_div, ← this]; ring

/-- Z stays above a tent below its value at t. -/
structure NearLow (Z : ℝ → ℝ) (t h h' B ω M : ℝ) : Prop where
  right : ∀ s ∈ Icc 0 ω, Z t - h - B*s ≤ Z (t+s)
  left : ∀ s ∈ Icc 0 ω, Z t - h' - B*s ≤ Z (t-s)
  end_right : Z (t+ω) ≤ Z t + M
  end_left : Z (t-ω) ≤ Z t + M

set_option maxHeartbeats 1000000 in
/-- Few samples have a place that is nearly lowest on both sides. -/
theorem near_batch {ω B M : ℝ} (hω : 0 < ω) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧ ∀ (n : ℕ) (T t h h' : ℝ), T₀ ≤ T → (n:ℝ) = T^3 → ω ≤ t → t+ω ≤ T →
      0 < h → 0 < h' → ∃ E : Set Batch, MeasurableSet[countField (zone T (t-ω) (t+ω))] E ∧
        (batchLaw n).real E ≤ C*(h*(h'+1/T)) ∧ ∀ w, NearLow (batchZ n T w) t h h' B ω M → w ∈ E := by
  obtain ⟨C1, R1, hC1, h1⟩ := stay_right
  obtain ⟨C2, R2, hC2, h2⟩ := stay_left
  let K := Real.exp (2*M*B + 2*B^2*ω)
  have hK : 0 < K := Real.exp_pos _
  let R := max (max R1 R2) 1
  have hR : 1 ≤ R := le_max_right _ _
  refine ⟨(K*(C1*4/√ω))*(K*(C2*4/√ω)), max (max 1 (2*B)) (2*R/ω), by positivity,
    (le_max_left _ _).trans (le_max_left _ _), fun n T t h h' hT hn ht ht' hh hh' => ?_⟩
  have hT1 : 1 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTB : 2*B ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTR : 2*R/ω ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  -- fine cells
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (max (2*T*ω/h) (4*T^4*ω^2)))
  have hm1 : 1 ≤ (m:ℝ) := (le_max_left _ _).trans hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hmN : 0 < m := by exact_mod_cast hm0
  have hmh : 2*T*ω/h ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm4 : 4*T^4*ω^2 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  set η := ω/m with hη
  have hη0 : 0 < η := by positivity
  have hηm : (m:ℝ)*η = ω := by rw [mul_comm]; exact cell_eq hω hmN
  have hTη : 2*T*η ≤ h := by
    rw [div_le_iff₀ hh] at hmh
    rw [hη, ← mul_div_assoc, div_le_iff₀ hm0]; linarith
  have hx : B/T ≤ 1/2 := by rw [div_le_iff₀ hT0]; linarith
  have hx0 : 0 ≤ B/T := by positivity
  let a : ℝ≥0 := ⟨T^2*η, by positivity⟩
  have ha : (a:ℝ) = T^2*η := rfl
  have ha0 : 0 < a := by rw [← NNReal.coe_pos, ha]; positivity
  have hma : (m:ℝ)*a = T^2*ω := by rw [ha, ← hηm]; ring
  let b1 : ℝ≥0 := ⟨(1-B/T)*a, mul_nonneg (by linarith) a.2⟩
  let b2 : ℝ≥0 := ⟨(1+B/T)*a, mul_nonneg (by linarith) a.2⟩
  have hb1 : (b1:ℝ) = (1-B/T)*a := rfl
  have hb2 : (b2:ℝ) = (1+B/T)*a := rfl
  have hmb1 : T^2*ω/2 ≤ m*b1 := by
    rw [hb1, ← hma]
    have : 0 ≤ (m:ℝ)*a := by positivity
    nlinarith
  have hmb2 : T^2*ω/2 ≤ m*b2 := by
    rw [hb2, ← hma]
    have : 0 ≤ (m:ℝ)*a := by positivity
    nlinarith
  have hbig : R ≤ T^2*ω/2 := by
    rw [div_le_iff₀ hω] at hTR
    nlinarith [mul_pos hT0 hω]
  have hroot : T*√ω/2 ≤ √(T^2*ω/2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hω.le]
    have : 0 ≤ T^2*ω := by positivity
    linarith
  have hsω : 0 < √ω := Real.sqrt_pos.2 hω
  -- the counts
  let Ar (i : Fin m) := zone T (t+i*η) (t+(i+1)*η)
  let Al (i : Fin m) := zone T (t-(i+1)*η) (t-i*η)
  have hi1 (i : Fin m) : ((i.val:ℝ)+1)*η ≤ ω := by
    rw [← hηm]
    have : ((i.val:ℝ)+1) ≤ m := by exact_mod_cast i.isLt
    gcongr
  have hi0 (i : Fin m) : 0 ≤ (i.val:ℝ)*η := by positivity
  have lawr (i : Fin m) : (batchLaw n).map (countIn (Ar i)) = poissonMeasure a := by
    rw [countIn_law uniformTime n measurableSet_Ioc]
    congr 1
    rw [← NNReal.coe_inj, ha, ← zone_mean (a := t+i*η) hT0 hn (by linarith [hi0 i]) hη0
      (by have := hi1 i; linarith)]
    rw [show t+(i.val:ℝ)*η+η = t+((i.val:ℝ)+1)*η by ring]
  have lawl (i : Fin m) : (batchLaw n).map (countIn (Al i)) = poissonMeasure a := by
    rw [countIn_law uniformTime n measurableSet_Ioc]
    congr 1
    rw [← NNReal.coe_inj, ha, ← zone_mean (a := t-(i+1)*η) hT0 hn (by linarith [hi1 i]) hη0
      (by have := hi0 i; linarith)]
    rw [show t-((i.val:ℝ)+1)*η+η = t-(i.val:ℝ)*η by ring]
  have order {i j : Fin m} (hij : i < j) : ((i.val:ℝ)+1)*η ≤ j.val*η := by
    have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
    gcongr
  have disr : Pairwise (fun i j => Disjoint (Ar i) (Ar j)) := by
    have aux {i j : Fin m} (hij : i < j) : Disjoint (Ar i) (Ar j) := by
      apply Ioc_disjoint_Ioc_of_le
      exact div_le_div_of_nonneg_right (by linarith [order hij]) hT0.le
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun h => aux h) (fun h => (aux h).symm)
  have disl : Pairwise (fun i j => Disjoint (Al i) (Al j)) := by
    have aux {i j : Fin m} (hij : i < j) : Disjoint (Al j) (Al i) := by
      apply Ioc_disjoint_Ioc_of_le
      exact div_le_div_of_nonneg_right (by linarith [order hij]) hT0.le
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun h => (aux h).symm) (fun h => aux h)
  have mz (A : Fin m → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (i) : Measurable (countIn (A i)) :=
    measurable_countIn (hA i)
  let Er := {w : Batch | Stays (fun k => 1/T*((k:ℝ)-b1)) h (fun i => countIn (Ar i) w) ∧
      1 ≤ ENNReal.ofReal K * ∏ i, weight a b1 (countIn (Ar i) w)}
  let El := {w : Batch | Stays (fun k => -(1/T)*((k:ℝ)-b2)) h' (fun i => countIn (Al i) w) ∧
      1 ≤ ENNReal.ofReal K * ∏ i, weight a b2 (countIn (Al i) w)}
  have pr : (batchLaw n).real Er ≤ K*(C1*4/√ω)*h := by
    refine (side_bound ha0 (mz Ar fun _ => measurableSet_Ioc) lawr
      (countIn_independent uniformTime n (fun _ => measurableSet_Ioc) disr) _ _ hK.le).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    refine (h1 T b1 m h hT0 (((le_max_left _ _).trans (le_max_left _ _)).trans
      (hbig.trans hmb1)) hh.le).trans ?_
    have hb : (b1:ℝ) ≤ T*h := by
      rw [hb1, ha]
      have : 0 ≤ T^2*η := by positivity
      nlinarith
    calc C1*(T*h+b1)/√(m*b1) ≤ C1*(2*T*h)/(T*√ω/2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (hroot.trans (Real.sqrt_le_sqrt hmb1))
          exact mul_le_mul_of_nonneg_left (by linarith) hC1.le
      _ = C1*4/√ω*h := by field_simp; ring
  have pl : (batchLaw n).real El ≤ K*(C2*4/√ω)*(h'+1/T) := by
    refine (side_bound ha0 (mz Al fun _ => measurableSet_Ioc) lawl
      (countIn_independent uniformTime n (fun _ => measurableSet_Ioc) disl) _ _ hK.le).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    refine (h2 T b2 m h' hT0 (((le_max_right _ _).trans (le_max_left _ _)).trans
      (hbig.trans hmb2)) hh'.le).trans ?_
    have hb : (m:ℝ)*b2^2 ≤ 1 := by
      have h3 : (b2:ℝ) ≤ 2*a := by rw [hb2]; nlinarith [a.2]
      have h4 : (m:ℝ)*b2^2 ≤ m*(2*a)^2 := by gcongr
      have h5 : (m:ℝ)*(2*a)^2 = 4*T^4*ω^2/m := by rw [ha, hη]; field_simp; ring
      rw [h5] at h4
      exact h4.trans ((div_le_one hm0).2 hm4)
    calc C2*(T*h'+1+m*b2^2)/√(m*b2) ≤ C2*(2*(T*h'+1))/(T*√ω/2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (hroot.trans (Real.sqrt_le_sqrt hmb2))
          refine mul_le_mul_of_nonneg_left ?_ hC2.le
          have : 0 < T*h' := by positivity
          linarith
      _ = C2*4/√ω*(h'+1/T) := by field_simp; ring
  have cr : MeasurableSet[countField (zone T t (t+ω))] Er := by
    have hf : Measurable[countField (zone T t (t+ω))] (fun w => fun i => countIn (Ar i) w) :=
      @Measurable.of_eval _ _ _ (countField (zone T t (t+ω))) _ _ fun i =>
        countIn_field measurableSet_Ioc (Ioc_subset_Ioc
          (div_le_div_of_nonneg_right (by linarith [hi0 i]) hT0.le)
          (div_le_div_of_nonneg_right (by linarith [hi1 i]) hT0.le))
    exact hf (t := {k | Stays (fun k => 1/T*((k:ℝ)-b1)) h k ∧
      1 ≤ ENNReal.ofReal K * ∏ i, weight a b1 (k i)}) (.of_discrete)
  have cl : MeasurableSet[countField (zone T (t-ω) t)] El := by
    have hf : Measurable[countField (zone T (t-ω) t)] (fun w => fun i => countIn (Al i) w) :=
      @Measurable.of_eval _ _ _ (countField (zone T (t-ω) t)) _ _ fun i =>
        countIn_field measurableSet_Ioc (Ioc_subset_Ioc
          (div_le_div_of_nonneg_right (by linarith [hi1 i]) hT0.le)
          (div_le_div_of_nonneg_right (by linarith [hi0 i]) hT0.le))
    exact hf (t := {k | Stays (fun k => -(1/T)*((k:ℝ)-b2)) h' k ∧
      1 ≤ ENNReal.ofReal K * ∏ i, weight a b2 (k i)}) (.of_discrete)
  have hz : (t-ω)/T ≤ t/T := div_le_div_of_nonneg_right (by linarith) hT0.le
  have hz' : t/T ≤ (t+ω)/T := div_le_div_of_nonneg_right (by linarith) hT0.le
  refine ⟨El ∩ Er, ?_, ?_, fun w hw => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact ((countField_mono (Ioc_subset_Ioc_right hz')) _ cl).inter
      ((countField_mono (Ioc_subset_Ioc_left hz)) _ cr)
  · rw [batchLaw, region_pair n measurableSet_Ioc measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl)
      (countField_le_region measurableSet_Ioc _ cl) (countField_le_region measurableSet_Ioc _ cr)]
    calc _ ≤ (K*(C2*4/√ω)*(h'+1/T)) * (K*(C1*4/√ω)*h) :=
          mul_le_mul pl pr measureReal_nonneg (by positivity)
      _ = _ := by ring
  · intro k hk
    have h3 := hw.left (k*η) ⟨by positivity, by
      rw [← hηm]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hη0.le⟩
    have h4 := path_left (m := m) hT0 hn hη0.le t w hk
    have h5 : ∑ i : Fin m, (if i.val < k then -(1/T)*((countIn (Al i) w:ℝ)-b2) else 0) =
        (∑ i : Fin m, if i.val < k then
          -((countIn (zone T (t-(i+1)*η) (t-i*η)) w:ℝ) - T^2*η)/T else 0) + B*(k*η) := by
      have h6 : B*(k*η) = ∑ i : Fin m, if i.val < k then B*η else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then B*η else 0) m, ← Finset.sum_filter]
        have : (Finset.range m).filter (· < k) = Finset.range k := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [h6, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · change -(1/T)*((countIn (Al i) w:ℝ)-b2) =
          -((countIn (Al i) w:ℝ) - T^2*η)/T + B*η
        rw [hb2, ha]; field_simp; ring
      · simp
    rw [h5, ← h4]; linarith
  · refine weight_left hT1 hB hTB hM hω hma hb2 _ ?_
    have h4 := path_left (m := m) hT0 hn hη0.le t w le_rfl
    rw [hηm] at h4
    simp only [Fin.is_lt, ite_true] at h4
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show (m:ℝ)*(T^2*η) = T^2*(m*η) by ring, hηm]
      at h4
    have h5 := hw.end_left
    rw [← sub_le_iff_le_add', h4, div_le_iff₀ hT0] at h5
    push_cast; linarith
  · intro k hk
    have h3 := hw.right (k*η) ⟨by positivity, by
      rw [← hηm]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hη0.le⟩
    have h4 := path_right (m := m) hT0 hn hη0.le t w hk
    have h5 : ∑ i : Fin m, (if i.val < k then 1/T*((countIn (Ar i) w:ℝ)-b1) else 0) =
        (∑ i : Fin m, if i.val < k then
          ((countIn (zone T (t+i*η) (t+(i+1)*η)) w:ℝ) - T^2*η)/T else 0) + B*(k*η) := by
      have h6 : B*(k*η) = ∑ i : Fin m, if i.val < k then B*η else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then B*η else 0) m, ← Finset.sum_filter]
        have : (Finset.range m).filter (· < k) = Finset.range k := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [h6, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · change 1/T*((countIn (Ar i) w:ℝ)-b1) =
          ((countIn (Ar i) w:ℝ) - T^2*η)/T + B*η
        rw [hb1, ha]; field_simp; ring
      · simp
    rw [h5, ← h4]; linarith
  · refine weight_right hT1 hB hTB hM hω hma hb1 _ ?_
    have h4 := path_right (m := m) hT0 hn hη0.le t w le_rfl
    rw [hηm] at h4
    simp only [Fin.is_lt, ite_true] at h4
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show (m:ℝ)*(T^2*η) = T^2*(m*η) by ring, hηm]
      at h4
    have h5 := hw.end_right
    rw [← sub_le_iff_le_add', h4, div_le_iff₀ hT0] at h5
    push_cast; linarith

/-- The same for a sample of fixed size with density f. -/
theorem near_sample {ω B M : ℝ} (hω : 0 < ω) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T t h h' : ℝ), T₀ ≤ T →
      (n:ℝ) = T^3 → ω ≤ t → t+ω ≤ T → 0 < h → 0 < h' → ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
        (iidLaw (densLaw f) n).real E ≤ C*(h*(h'+1/T)) ∧
        ∀ X, NearLow (batchZ n T (times f X)) t h h' B ω M → X ∈ E := by
  obtain ⟨C, T₀, hC, hT₀, H⟩ := near_batch hω hB hM
  refine ⟨3*C, max T₀ (max 2 (4*ω)), by positivity, hT₀.trans (le_max_left _ _),
    fun f g hD n T t h h' hT hn ht ht' hh hh' => ?_⟩
  have hT2 : 2 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTω : 4*ω ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  obtain ⟨E, hE, hp, hw⟩ := H n T t h h' ((le_max_left _ _).trans hT) hn ht ht' hh hh'
  have hEm : MeasurableSet E := countField_le _ _ hE
  refine ⟨times f ⁻¹' E, hD.measurable_times n hEm, ?_, fun X hX => hw _ hX⟩
  have hn4 : 4 ≤ n := by
    have : (4:ℝ) ≤ n := by rw [hn]; nlinarith [sq_nonneg T]
    exact_mod_cast this
  have hmass : uniformTime.real (zone T (t-ω) (t+ω)) ≤ 1/2 := by
    have h1 := zone_mean (a := t-ω) (b := 2*ω) (by linarith : 0 < T) hn (by linarith)
      (by linarith) (by linarith)
    rw [show t-ω+2*ω = t+ω by ring] at h1
    have h2 : (n:ℝ) * uniformTime.real (zone T (t-ω) (t+ω)) = T^2*(2*ω) := by
      rw [← h1]; rfl
    have hn0 : (0:ℝ) < n := by rw [hn]; positivity
    have h3 : T^2*(2*ω) ≤ n*(1/2) := by rw [hn]; nlinarith [sq_nonneg T]
    exact le_of_mul_le_mul_left (h2.trans_le h3) hn0
  have tr := CLT.local_transfer (μ := uniformTime) (n := n) measurableSet_Ioc hmass hn4
    (X := E.indicator fun _ => (1:ℝ)) ((@measurable_const _ _ (_) (countField _) 1).indicator hE)
    (fun w => indicator_nonneg (fun _ _ => zero_le_one) w)
    ((integrable_const 1).indicator hEm)
  have e1 : ∫ x, E.indicator (fun _ => (1:ℝ)) (draw n x) ∂iidLaw uniformTime n =
      (iidLaw uniformTime n).real (draw n ⁻¹' E) := by
    rw [← integral_indicator_one (measurable_draw n hEm)]; rfl
  rw [e1, integral_indicator_const _ hEm, smul_eq_mul, mul_one] at tr
  have e2 : (iidLaw (densLaw f) n).real (times f ⁻¹' E) =
      (iidLaw uniformTime n).real (draw n ⁻¹' E) := by
    have hm : Measurable fun (X : Fin n → ℝ) i => prim f (X i) := Measurable.of_eval fun i =>
      (prim_cont hD.cont).measurable.comp (measurable_pi_apply i)
    rw [← hD.pi_map n, map_measureReal_apply hm (measurable_draw n hEm)]
    rfl
  rw [e2]
  refine tr.trans ?_
  change 3*(batchLaw n).real E ≤ _
  linarith

end OracleCount.MenuOrder

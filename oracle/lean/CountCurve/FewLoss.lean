import CountCurve.FewNoise

/-! # The mean loss of a fit with few bins, for the density 1/2 + x -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {k m n : ℕ} {w τ : ℝ} {c : Fin (k+1) → ℝ} {X : Fin n → ℝ}

theorem lin_avg (hc : BinNumber.Cuts c) (i : Fin k) :
    avg lin c i = 1/2 + (c i.castSucc + c i.succ)/2 := by
  have := (sub_pos.mpr (hc.lt i)).ne'
  unfold avg
  rw [lin_prim, lin_prim]
  field_simp
  ring

theorem lin_loss (hc : BinNumber.Cuts c) (X : Fin n → ℝ) : histLoss lin X (cutBins c) =
    ∑ i : Fin k, ((c i.succ - c i.castSucc)^3/12 +
      massErr lin X (c i.castSucc) (c i.succ)^2/(c i.succ - c i.castSucc)) := by
  rw [← fit_loss lin_h1 hc X, stepLoss]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 := (sub_pos.mpr (hc.lt i)).ne'
  have h := lin_avg hc i
  rw [lin_bin, ← h]
  unfold avg fit sampleHeight massErr
  field_simp

/-- Half of the gap without the common term, bin by bin. -/
theorem lin_gap (hn : 0 < n) (hX : ∀ a, X a ∈ Ico (0:ℝ) 1) (hc : BinNumber.Cuts c) :
    gapOf lin X (cutBins c)/2 - center lin X =
      ∑ i : Fin k, (massErr lin X (c i.castSucc) (c i.succ)^2/(c i.succ - c i.castSucc) -
        (c i.succ - c i.castSucc)/2*massErr lin X (c i.castSucc) (c i.succ) +
        ∫ t in c i.castSucc..c i.succ, massErr lin X (c i.castSucc) t) := by
  rw [half_gap' lin_h1 hc, crossErr, center_lin hn hX, sub_neg_eq_add]
  let E := fun t => massErr lin X 0 t
  have hE : ∀ a b, IntervalIntegrable E volume a b := fun a b => by
    have h1 : Monotone fun t => sampleMass X 0 t := fun s t hst => by
      unfold sampleMass
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.trans_le hst⟩ h2
      · exact zero_le_one
      · exact le_rfl
    have h2 : Continuous fun t => prim lin t - prim lin 0 := by
      simp only [lin_prim]; fun_prop
    exact h1.intervalIntegrable.sub (h2.intervalIntegrable _ _)
  have e1 : ∫ t in (0:ℝ)..1, E t = ∑ i : Fin k, ∫ t in c i.castSucc..c i.succ, E t := by
    have := sum_steps fun j => ∫ x in (0:ℝ)..c j, E x
    rw [hc.last, hc.first, intervalIntegral.integral_same, sub_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ =>
      intervalIntegral.integral_interval_sub_left (hE _ _) (hE _ _)
  have e2 : ∀ i : Fin k, ∫ t in c i.castSucc..c i.succ, massErr lin X (c i.castSucc) t =
      (∫ t in c i.castSucc..c i.succ, E t) - (c i.succ - c i.castSucc)*E (c i.castSucc) := fun i => by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub (hE _ _) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (hc.lt i).le] at ht
    have := massErr_add lin X (hc.mem i.castSucc).1 ht.1
    simp only [E]; linarith
  have E0 : E 0 = 0 := by simp [E, massErr, sampleMass]
  have E1 : E 1 = 0 := by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have : sampleMass X 0 1 = 1 := by
      unfold sampleMass
      simp only [fun a => (hX a).1, fun a => (hX a).2, and_self, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    simp only [E, massErr, this, lin_prim]; norm_num
  have tel : ∑ i : Fin k, ((1/2 + c i.succ)*E (c i.succ) - (1/2 + c i.castSucc)*E (c i.castSucc)) =
      0 := by
    rw [sum_steps fun j => (1/2 + c j)*E (c j), hc.last, hc.first, E0, E1]; ring
  change _ + ∫ t in (0:ℝ)..1, E t = _
  rw [e1, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← tel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e2]
  have h0 := (sub_pos.mpr (hc.lt i)).ne'
  have h := lin_avg hc i
  have h1 : fit X c i = avg lin c i +
      massErr lin X (c i.castSucc) (c i.succ)/(c i.succ - c i.castSucc) := by
    unfold fit avg sampleHeight massErr; field_simp; ring
  have h2 : massErr lin X (c i.castSucc) (c i.succ) = E (c i.succ) - E (c i.castSucc) := by
    have := massErr_add lin X (hc.mem i.castSucc).1 (hc.lt i).le
    simp only [E]; linarith
  rw [h1, h, h2]
  field_simp
  ring

/-- The gap of a fit against its loss, in terms of the reach of the bins. -/
theorem lin_gap_le (hn : 0 < n) (hX : ∀ a, X a ∈ Ico (0:ℝ) 1) (hc : BinNumber.Cuts c) (hm : 0 < m)
    {M : ℕ → ℝ} (hM : CellBound lin X m (1/m) M) :
    gapOf lin X (cutBins c) - 2*center lin X ≤ histLoss lin X (cutBins c)/2 +
      56*∑ i, reach c m M i^2/(c i.succ - c i.castSucc) := by
  have h := lin_gap hn hX hc
  have hh : gapOf lin X (cutBins c) - 2*center lin X = 2*(gapOf lin X (cutBins c)/2 - center lin X) := by
    ring
  rw [hh, h, lin_loss hc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl := sub_pos.mpr (hc.lt i)
  have b := fun t ht => reach_bound (t := t) hm hc hM i ht
  have b1 := b (c i.succ) ⟨(hc.lt i).le, le_rfl⟩
  have b2 : ∫ t in c i.castSucc..c i.succ, massErr lin X (c i.castSucc) t ≤
      reach c m M i*(c i.succ - c i.castSucc) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c i.castSucc) (b := c i.succ)
      (f := fun t => massErr lin X (c i.castSucc) t) (C := reach c m M i) fun t ht => by
        rw [uIoc_of_le (hc.lt i).le] at ht
        exact b t ⟨ht.1.le, ht.2⟩
    rw [abs_of_pos hl] at this
    exact (le_abs_self _).trans this
  set l := c i.succ - c i.castSucc
  set e := massErr lin X (c i.castSucc) (c i.succ)
  set O := reach c m M i
  have hO : 0 ≤ O := (abs_nonneg _).trans b1
  have h1 : e^2/l ≤ O^2/l := by
    rw [← sq_abs e]; gcongr
  have h2 : -(l/2*e) ≤ l/2*O := by
    have := (abs_le.mp b1).1
    nlinarith
  have h3 : 3*l*O ≤ l^3/24 + 54*(O^2/l) := by
    have e1 : l^3/24 + 54*(O^2/l) - 3*l*O = (l^2 - 36*O)^2/(24*l) := by field_simp; ring
    have : 0 ≤ (l^2 - 36*O)^2/(24*l) := by positivity
    linarith
  have h4 : 0 ≤ e^2/l := by positivity
  linarith

/-- The loss of a near-best fit, on every sample. -/
theorem lin_near (hn : 0 < n) (hX : ∀ a, X a ∈ Ico (0:ℝ) 1) (hw : 0 < w) (hk : 0 < k)
    (hkw : k*w ≤ 1) (hc : NearBest w τ X c) (hm : 0 < m) {M : ℕ → ℝ}
    (hM : CellBound lin X m (1/m) M) :
    histLoss lin X (cutBins c) ≤ 1/(6*(k:ℝ)^2) + 2*τ -
      4*(∑ i, avg lin (evenCuts k) i * massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ) -
        center lin X) + 112*∑ i, reach c m M i^2/(c i.succ - c i.castSucc) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 := hc.best _ (evenCuts_wide hk hkw)
  have h2 := lin_gap_le hn hX (hc.wide.cuts hw) hm hM
  have h3 := even_gap lin_h1 hk X
  have h4 := lin_loss (evenCuts_cuts hk) X
  simp only [evenCuts_len hk] at h4
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div] at h4
  have e : (∑ i : Fin k, massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ)^2)/(1/(k:ℝ)) =
      k*∑ i : Fin k, massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ)^2 := by field_simp
  have e' : (k:ℝ)*((1/k)^3/12) = 1/(12*(k:ℝ)^2) := by field_simp
  have e'' : 1/(6*(k:ℝ)^2) = 2*(1/(12*(k:ℝ)^2)) := by field_simp; norm_num
  rw [e, e'] at h4
  have h5 : 0 ≤ (k:ℝ)*∑ i : Fin k, massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ)^2 := by
    positivity
  unfold gapOf at h2 h3
  rw [e'']
  linarith

/-- The mean of a sample average. -/
theorem mean_stat {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ => (∑ a, g (X a))/n) (sampleLaw lin n) ∧
      ∫ X, (∑ a, g (X a))/n ∂sampleLaw lin n = ∫ x, g x ∂densLaw lin := by
  have := lin_h1.dens.prob
  rw [lin_h1.law_ext] at this
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have i0 : Integrable g (densLaw lin) :=
    (integrable_const B).mono' hg.aestronglyMeasurable (ae_of_all _ hB)
  have ev := fun a : Fin n => measurePreserving_eval (fun _ : Fin n => densLaw lin) a
  have i1 : ∀ a : Fin n, Integrable (fun X : Fin n → ℝ => g (X a)) (sampleLaw lin n) := fun a =>
    (ev a).integrable_comp_of_integrable i0
  refine ⟨(integrable_finsetSum _ fun a _ => i1 a).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun a _ => i1 a]
  have : ∀ a : Fin n, ∫ X, g (X a) ∂sampleLaw lin n = ∫ x, g x ∂densLaw lin := fun a => by
    rw [← (ev a).map_eq, integral_map (measurable_pi_apply a).aemeasurable hg.aestronglyMeasurable]
    rfl
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem lin_ext_le (x : ℝ) : |ext lin x| ≤ 2 := by
  obtain ⟨h1, h2⟩ := clip_mem x
  change |1/2 + max 0 (min x 1)| ≤ 2
  rw [abs_le]; constructor <;> linarith

/-- The part of the bound for the loss that has mean zero. -/
theorem slack_mean (hn : 0 < n) (hk : 0 < k) :
    let T := fun X : Fin n → ℝ => ∑ i, avg lin (evenCuts k) i *
      massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ) - center lin X
    Integrable T (sampleLaw lin n) ∧ ∫ X, T X ∂sampleLaw lin n = 0 := by
  intro T
  have := sampleLaw_prob lin_h1 n
  have P := lin_h1.dens.prob
  rw [lin_h1.law_ext] at P
  have c1 := mean_stat (g := ext lin) lin_h1.dens.cont.measurable lin_ext_le hn
  have c2 : ∫ x, ext lin x ∂densLaw lin = ∫ x in (0:ℝ)..1, ext lin x^2 := by
    have := law_integral lin_h1.dens (ext lin)
    rw [lin_h1.law_ext] at this
    rw [this]
    exact intervalIntegral.integral_congr fun x _ => (sq _).symm
  have iC : Integrable (center lin : (Fin n → ℝ) → ℝ) (sampleLaw lin n) := c1.1.sub (integrable_const _)
  have mC : ∫ X : Fin n → ℝ, center lin X ∂sampleLaw lin n = 0 := by
    unfold center
    rw [integral_sub c1.1 (integrable_const _), c1.2, c2]; simp
  have e : ∀ i : Fin k, Integrable (fun X : Fin n → ℝ =>
      massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ)) (sampleLaw lin n) ∧
      ∫ X : Fin n → ℝ, massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ)
        ∂sampleLaw lin n = 0 := fun i => by
    have h1 := mean_stat (n := n) (g := (evenSet k i).indicator fun _ => 1) (B := 1)
      (measurable_const.indicator measurableSet_Ico) (fun x => by
        by_cases hx : x ∈ evenSet k i <;> simp [hx]) hn
    have h2 : ∀ X : Fin n → ℝ, massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ) =
        (∑ a, (evenSet k i).indicator (fun _ => (1:ℝ)) (X a))/n -
          (prim lin (evenCuts k i.succ) - prim lin (evenCuts k i.castSucc)) := fun X => by
      unfold massErr sampleMass evenSet
      simp only [indicator, mem_Ico]
    have hs : MeasurableSet (evenSet k i) := measurableSet_Ico
    simp only [h2]
    refine ⟨h1.1.sub (integrable_const _), ?_⟩
    rw [integral_sub h1.1 (integrable_const _), h1.2, integral_indicator_const _ hs,
      evenSet_law lin_h1 hk]
    simp
  have iS := integrable_finsetSum Finset.univ fun (i : Fin k) _ => (e i).1.const_mul (avg lin (evenCuts k) i)
  refine ⟨iS.sub iC, ?_⟩
  simp only [T]
  rw [integral_sub iS iC, integral_finsetSum _ fun i _ => (e i).1.const_mul _, mC]
  simp [integral_const_mul, e]

theorem sample_inside (n : ℕ) : ∀ᵐ X ∂sampleLaw lin n, ∀ a, X a ∈ Ico (0:ℝ) 1 := by
  have P := lin_h1.dens.prob
  rw [lin_h1.law_ext] at P
  have hone : (densLaw lin).real (Ico 0 1) = 1 := by
    rw [← lin_h1.law_ext, densLaw_Ico lin_h1.dens le_rfl zero_le_one le_rfl, lin_h1.dens.prim_one]
    simp [prim]
  have hae : ∀ᵐ x ∂densLaw lin, x ∈ Ico (0:ℝ) 1 :=
    (prob_compl_eq_zero_iff measurableSet_Ico).mpr (by
      rw [measureReal_def] at hone
      rw [← ENNReal.ofReal_toReal (measure_ne_top (densLaw lin) (Ico 0 1)), hone, ENNReal.ofReal_one])
  refine ae_all_iff.mpr fun a => ?_
  exact (measurePreserving_eval (fun _ : Fin n => densLaw lin) a).quasiMeasurePreserving.ae hae

/-- **The mean loss of a near-best fit with k bins.** The numbers m and q are free. -/
theorem lin_mean : ∃ D : ℝ, 0 < D ∧ ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ (n : ℕ), 2 ≤ n → ∀ m : ℕ, 0 < m →
    1/(m:ℝ) ≤ w₀ → (m:ℝ) ≤ n → ∀ (w τ q : ℝ), 0 < w → w ≤ 1/m → 0 < q → ∀ k : ℕ, 0 < k → k*w ≤ 1 →
    ∀ c : (Fin n → ℝ) → Fin (k+1) → ℝ, (∀ X, NearBest w τ X (c X)) →
      ∫ X, histLoss lin X (cutBins (c X)) ∂sampleLaw lin n ≤ 1/(6*(k:ℝ)^2) + 2*τ +
        112*(9*m*((1 + D/4)/n) + 3/w*(3*k*q + (3*(1/m/w))/(4*q)*(D/(m*n^2)))) := by
  obtain ⟨D, hD, w₀, hw₀, H⟩ := cells_four lin_h1.dens
  refine ⟨D, hD, w₀, hw₀, ?_⟩
  intro n hn m hm hmw hmn w τ q hw hwm hq k hk hkw c hc
  obtain ⟨Q, iQ, eQ, aQ⟩ := H n hn m hm hmw hmn
  rw [lin_h1.law_ext] at iQ eQ aQ
  have := sampleLaw_prob lin_h1 n
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨iT, eT⟩ := slack_mean hn0 hk
  let N := fun X : Fin n → ℝ => 9*m*(1/n + n*m/4*Q X) + 3/w*(3*k*q + (3*(1/m/w))/(4*q)*Q X)
  have iN : Integrable N (sampleLaw lin n) :=
    (((integrable_const _).add (iQ.const_mul _)).const_mul _).add
      (((integrable_const _).add (iQ.const_mul _)).const_mul _)
  have eN : ∫ X, N X ∂sampleLaw lin n ≤
      9*m*((1 + D/4)/n) + 3/w*(3*k*q + (3*(1/m/w))/(4*q)*(D/(m*n^2))) := by
    have a1 : Integrable (fun X : Fin n → ℝ => 1/(n:ℝ) + n*m/4*Q X) (sampleLaw lin n) :=
      (integrable_const _).add (iQ.const_mul _)
    have a2 : Integrable (fun X : Fin n → ℝ => 3*k*q + (3*(1/m/w))/(4*q)*Q X) (sampleLaw lin n) :=
      (integrable_const _).add (iQ.const_mul _)
    have e1 : ∫ X, N X ∂sampleLaw lin n = 9*m*(1/n + n*m/4*∫ X, Q X ∂sampleLaw lin n) +
        3/w*(3*k*q + (3*(1/m/w))/(4*q)*∫ X, Q X ∂sampleLaw lin n) := by
      simp only [N]
      rw [integral_add (a1.const_mul _) (a2.const_mul _), integral_const_mul, integral_const_mul,
        integral_add (integrable_const _) (iQ.const_mul _),
        integral_add (integrable_const _) (iQ.const_mul _), integral_const, integral_const,
        probReal_univ, one_smul, one_smul]
      congr 3
      · exact integral_const_mul _ _
      · exact integral_const_mul _ _
    rw [e1]
    have e2 : (1 + D/4)/n = 1/n + n*m/4*(D/(m*n^2)) := by field_simp
    rw [e2]
    gcongr
  have key : ∀ᵐ X ∂sampleLaw lin n, histLoss lin X (cutBins (c X)) ≤
      1/(6*(k:ℝ)^2) + 2*τ - 4*(∑ i, avg lin (evenCuts k) i *
        massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ) - center lin X) + 112*N X := by
    filter_upwards [aQ, sample_inside n] with X hX hin
    obtain ⟨M, hM, hMQ⟩ := hX
    have hM' : CellBound lin X m (1/m) M := fun j hj a b h1 h2 h3 => by
      have := hM j hj a b h1 h2 h3
      have ha : 0 ≤ a := le_trans (by positivity) h1
      have hb : b ≤ 1 := by
        have : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
        refine h3.trans ?_
        rw [mul_one_div, div_le_one hm']; exact this
      rwa [massErr, prim_ext ⟨ha, h2.trans hb⟩, prim_ext ⟨ha.trans h2, hb⟩] at this
    refine (lin_near hn0 hin hw hk hkw (hc X) hm hM').trans ?_
    have h1 := reach_total hm hw hwm (hc X).wide (M := M) hq
    have h2 : ∑ j ∈ Finset.range m, M j^2 ≤ 1/n + n*m/4*Q X := by
      have : ∀ j ∈ Finset.range m, M j^2 ≤ 1/(m*n) + n*m/4*M j^4 := fun j _ => by
        have e : 1/((m:ℝ)*n) + n*m/4*M j^4 - M j^2 = (2 - n*m*M j^2)^2/(4*(n*m)) := by
          field_simp; ring
        have : 0 ≤ (2 - n*m*M j^2)^2/(4*(n*m)) := by positivity
        linarith
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMQ, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp
    rw [hMQ] at h1
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 9*(m:ℝ) by positivity)
    simp only [N]
    linarith
  have iR := (((integrable_const (μ := sampleLaw lin n) (1/(6*(k:ℝ)^2) + 2*τ)).sub (iT.const_mul 4)).add
    (iN.const_mul 112))
  refine (integral_mono_of_nonneg (ae_of_all _ fun X => histLoss_nonneg _ _ _) iR key).trans ?_
  have i5 : Integrable (fun X : Fin n → ℝ => 1/(6*(k:ℝ)^2) + 2*τ - 4*(∑ i, avg lin (evenCuts k) i *
        massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ) - center lin X)) (sampleLaw lin n) :=
    (integrable_const _).sub (iT.const_mul 4)
  have e3 : ∫ X, (1/(6*(k:ℝ)^2) + 2*τ - 4*(∑ i, avg lin (evenCuts k) i *
        massErr lin X (evenCuts k i.castSucc) (evenCuts k i.succ) - center lin X) + 112*N X)
        ∂sampleLaw lin n = 1/(6*(k:ℝ)^2) + 2*τ + 112*∫ X, N X ∂sampleLaw lin n := by
    rw [integral_add i5 (iN.const_mul 112), integral_sub (integrable_const _) (iT.const_mul 4),
      integral_const_mul, integral_const_mul, eT]
    simp
  refine (le_of_eq e3).trans ?_
  linarith

end OracleCount.CountCurve

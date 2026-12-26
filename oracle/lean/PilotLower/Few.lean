module

public import PilotLower.Block

/-! # Few windows are lost to the error of the pilot

The windows of the good blocks overlap a bounded number of times. So the windows with a large part of
a set O, or with a large integral of ψ², number at most a constant times T(|O| + ∫ψ²). Here O and ψ may
depend on the sample. If ψ is small in mean square this is a small part of the T windows. -/

open MeasureTheory Set Real
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridH1 PilotFine
variable {f g ψ F : ℝ → ℝ} 
  {T d lo hi A B L κ θ p : ℝ} {O : Set ℝ}

/-- A time lies in at most (8L+3d)/d of the windows of disjoint blocks. -/
theorem cores_count (hd : 0 < d) (hL : 0 ≤ L) (s : Finset ℝ)
    (hdis : (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d))) (t : ℝ) :
    ((s.filter fun p => t ∈ Ioc (p-4*L) (p+2*d+4*L)).card:ℝ) ≤ (8*L+3*d)/d := by
  let S := s.filter fun p => t ∈ Ioc (p-4*L) (p+2*d+4*L)
  have hS : (S : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d)) :=
    hdis.subset (by exact_mod_cast Finset.filter_subset _ _)
  have h1 : volume.real (⋃ p ∈ S, Ioc p (p+d)) = S.card*d := by
    rw [measureReal_biUnion_finset hS (fun _ _ => measurableSet_Ioc) fun _ _ => by simp,
      Finset.sum_congr rfl fun p _ => (by
        rw [Real.volume_real_Ioc_of_le (by linarith)]; ring : volume.real (Ioc p (p+d)) = d)]
    simp
  have h2 : volume.real (⋃ p ∈ S, Ioc p (p+d)) ≤ volume.real (Ioc (t-2*d-4*L) (t+4*L+d)) := by
    refine measureReal_mono (iUnion₂_subset fun p hp => ?_) (by simp)
    have h3 := (Finset.mem_filter.mp hp).2
    exact Ioc_subset_Ioc (by linarith [h3.2]) (by linarith [h3.1])
  rw [h1, Real.volume_real_Ioc_of_le (by linarith)] at h2
  rw [le_div_iff₀ hd]
  change (S.card:ℝ)*d ≤ _
  linarith

/-- Windows with a large integral of F are few. -/
theorem few_windows (hf : Continuous f) (hF : IntegrableOn F (Icc A B)) (hF0 : ∀ x, 0 ≤ F x)
    (hT : 0 ≤ T) (hd : 0 < d) (hL : 0 ≤ L) (s : Finset ℝ)
    (hdis : (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d)))
    (hbad : ∀ p ∈ s, 1 < T*∫ x in win f T A B L d p, F x) :
    (s.card:ℝ) ≤ T*((8*L+3*d)/d*∫ x in Icc A B, F x) := by
  let W := win f T A B L d
  have hW (p) : MeasurableSet (W p) := win_meas hf
  have hsub (p) : W p ⊆ Icc A B := inter_subset_left
  have hI (p) : IntegrableOn ((W p).indicator F) (Icc A B) := hF.indicator (hW p)
  have e (p) : ∫ x in W p, F x = ∫ x in Icc A B, (W p).indicator F x := by
    rw [setIntegral_indicator (hW p), inter_eq_right.mpr (hsub p)]
  have h1 : ∑ p ∈ s, ∫ x in W p, F x ≤ (8*L+3*d)/d*∫ x in Icc A B, F x := by
    simp only [e]
    rw [← integral_finsetSum _ fun p _ => hI p, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun p _ => hI p) (hF.const_mul _) fun x => ?_
    change ∑ p ∈ s, (W p).indicator F x ≤ (8*L+3*d)/d*F x
    have h2 : ∑ p ∈ s, (W p).indicator F x ≤
        ∑ p ∈ s, if T*prim f x ∈ Ioc (p-4*L) (p+2*d+4*L) then F x else 0 := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hx : x ∈ W p
      · rw [indicator_of_mem hx, ite_eq_left (show T*prim f x ∈ Ioc _ _ from hx.2)]
      · rw [indicator_of_notMem hx]; split; exacts [hF0 x, le_rfl]
    refine h2.trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cores_count hd hL s hdis _) (hF0 x)
  calc (s.card:ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ s, T*∫ x in W p, F x := Finset.sum_le_sum fun p hp => (hbad p hp).le
    _ = T*∑ p ∈ s, ∫ x in W p, F x := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hT

/-- **The weak type bound** for ψ ≥ 0: outside a small set all means of ψ inside [A,B] are at most θ. -/
theorem exists_flat (hψ : SqInt ψ) (h0 : ∀ x, 0 ≤ ψ x) (hθ : 0 < θ) (hAB : A ≤ B) :
    ∃ O, MeasurableSet O ∧
      (∀ y ∉ O, ∀ l r, A ≤ l → l ≤ y → y ≤ r → r ≤ B → ∫ x in l..r, ψ x ≤ θ*(r-l)) ∧
      volume O ≤ ENNReal.ofReal (4/θ * ∫ x in A..B, ψ x) := by
  let t : Set (ℝ × ℝ) := {p | A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B ∧ θ*(p.2-p.1) < ∫ x in p.1..p.2, ψ x}
  let c (p : ℝ × ℝ) := (p.1+p.2)/2
  let r (p : ℝ × ℝ) := (p.2-p.1)/2
  have hball (p : ℝ × ℝ) : Metric.closedBall (c p) (r p) = Icc p.1 p.2 := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> simp only [c, r] <;> ring
  obtain ⟨u, hut, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    t c r ((B-A)/2) (fun p hp => by have := hp.1; have := hp.2.2.1; simp only [r]; linarith)
    4 (by norm_num)
  simp only [hball] at hud hcov
  have hcount : u.Countable := hud.countable_of_nonempty_interior fun p hp => by
    rw [interior_Icc]; exact nonempty_Ioo.mpr (hut hp).2.1
  let U := ⋃ p ∈ t, Icc p.1 p.2
  let φ := fun x => ENNReal.ofReal (ψ x)
  have hint (p : ℝ × ℝ) (hp : p.1 ≤ p.2) :
      ∫⁻ x in Icc p.1 p.2, φ x = ENNReal.ofReal (∫ x in p.1..p.2, ψ x) := by
    rw [intervalIntegral.integral_of_le hp, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (integrableOn_congr_set_ae Ioc_ae_eq_Icc).mp (hψ.int p.1 p.2).1
    · exact Filter.Eventually.of_forall h0
  have hU : volume U ≤ ENNReal.ofReal (4/θ * ∫ x in A..B, ψ x) := by
    calc volume U ≤ volume (⋃ p ∈ u, Metric.closedBall (c p) (4*r p)) := by
          refine measure_mono (iUnion₂_subset fun p hp => ?_)
          obtain ⟨q, hq, hs⟩ := hcov p hp
          exact hs.trans
            (subset_biUnion_of_mem (u := fun p => Metric.closedBall (c p) (4*r p)) hq)
      _ ≤ ∑' p : u, volume (Metric.closedBall (c p) (4*r p)) := measure_biUnion_le _ hcount _
      _ ≤ ∑' p : u, ENNReal.ofReal (4/θ) * ∫⁻ x in Icc p.val.1 p.val.2, φ x := by
          refine tsum_le_tsum fun p => ?_
          obtain ⟨h1, h2, h3, h4⟩ := hut p.2
          rw [Real.volume_closedBall, hint _ h2.le, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 := mul_le_mul_of_nonneg_left h4.le (show 0 ≤ 4/θ by positivity)
          refine le_trans (le_of_eq ?_) h5
          simp only [r]; field_simp
      _ = ENNReal.ofReal (4/θ) * ∫⁻ x in ⋃ p ∈ u, Icc p.1 p.2, φ x := by
          rw [ENNReal.tsum_mul_left, lintegral_biUnion hcount (fun _ _ => measurableSet_Icc) hud]
      _ ≤ ENNReal.ofReal (4/θ) * ∫⁻ x in Icc A B, φ x := by
          gcongr
          exact iUnion₂_subset fun p hp => Icc_subset_Icc (hut hp).1 (hut hp).2.2.1
      _ = _ := by
          have := hint (A,B) hAB
          simp only at this
          rw [this, ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨toMeasurable volume U, measurableSet_toMeasurable _ _, ?_, by rwa [measure_toMeasurable]⟩
  intro y hy l r hl hly hyr hr
  rcases (hly.trans hyr).eq_or_lt with rfl | hlr
  · simp
  by_contra! hc
  exact hy (subset_toMeasurable _ _ (mem_iUnion₂.mpr ⟨(l,r), ⟨hl, hlr, hr, hc⟩, hly, hyr⟩))

/-- Windows that are kept for the pilot: a small part of O, and a small integral of ψ². -/
structure KeepErr (f ψ : ℝ → ℝ) (A B hi : ℝ) (O : Set ℝ) (T L d κ p : ℝ) : Prop where
  small : T*hi*volume.real (O ∩ win f T A B L d p) ≤ 1
  sq : T*(∫ x in win f T A B L d p, ψ x ^ 2) ≤ κ

theorem sq_on (hψ : SqInt ψ) (hAB : A ≤ B) : IntegrableOn (fun x => ψ x ^ 2) (Icc A B) :=
  (integrableOn_congr_set_ae Ioc_ae_eq_Icc).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).mp (hψ.sq A B))

/-- The number of windows that are lost. -/
theorem few_lost (hf : Continuous f) (hψ : SqInt ψ) (hAB : A ≤ B) (hT : 0 < T) (hhi : 0 < hi)
    (hd : 0 < d) (hL : 0 ≤ L) (hκ : 0 < κ) (hO : MeasurableSet O) (s : Finset ℝ)
    (hdis : (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d))) :
    ((s.filter fun p => ¬ KeepErr f ψ A B hi O T L d κ p).card:ℝ) ≤
      T*((8*L+3*d)/d*(hi*volume.real (O ∩ Icc A B) + 1/κ*∫ x in A..B, ψ x ^ 2)) := by
  let F (x : ℝ) := hi*O.indicator 1 x + 1/κ*ψ x ^ 2
  have h0 : IntegrableOn (O.indicator (1 : ℝ → ℝ)) (Icc A B) :=
    (show IntegrableOn (fun _ => (1:ℝ)) (Icc A B) from
      integrableOn_const (by simp)).indicator hO
  have h1 : IntegrableOn (fun x => hi*O.indicator (1 : ℝ → ℝ) x) (Icc A B) := h0.const_mul hi
  have h2 : IntegrableOn (fun x => 1/κ*ψ x ^ 2) (Icc A B) := (sq_on hψ hAB).const_mul (1/κ)
  have hF : IntegrableOn F (Icc A B) := h1.add h2
  have hint (W : Set ℝ) (hW : MeasurableSet W) (hWs : W ⊆ Icc A B) :
      ∫ x in W, F x = hi*volume.real (O ∩ W) + 1/κ*∫ x in W, ψ x ^ 2 := by
    rw [integral_add (h1.mono_set hWs) (h2.mono_set hWs), integral_const_mul, integral_const_mul,
      integral_indicator_one hO, measureReal_restrict_apply hO]
  have h3 := few_windows (L := L) hf hF (fun x => add_nonneg
    (mul_nonneg hhi.le (indicator_nonneg (fun _ _ => zero_le_one) x)) (by positivity)) hT.le hd hL
    (s.filter fun p => ¬ KeepErr f ψ A B hi O T L d κ p)
    (hdis.subset (by exact_mod_cast Finset.filter_subset _ _)) (fun p hp => ?_)
  · refine h3.trans_eq ?_
    rw [hint _ measurableSet_Icc subset_rfl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hAB]
  · rw [hint _ (win_meas hf) inter_subset_left]
    by_contra! hle
    have n1 : 0 ≤ volume.real (O ∩ win f T A B L d p) := measureReal_nonneg
    have n2 : 0 ≤ ∫ x in win f T A B L d p, ψ x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have m1 : 0 ≤ T*(hi*volume.real (O ∩ win f T A B L d p)) := by positivity
    have m2 : 0 ≤ T*(1/κ*∫ x in win f T A B L d p, ψ x ^ 2) := by positivity
    rw [mul_add] at hle
    refine (Finset.mem_filter.mp hp).2 ⟨by linarith, ?_⟩
    have h4 : T*(1/κ*∫ x in win f T A B L d p, ψ x ^ 2) ≤ 1 := by linarith
    have e : T*(1/κ*∫ x in win f T A B L d p, ψ x ^ 2) =
        T*(∫ x in win f T A B L d p, ψ x ^ 2)/κ := by ring
    rwa [e, div_le_one hκ] at h4

/-- An interval inside [A,B] with times in the window lies in the window. -/
theorem sub_win (hD : Dens f g) (s : Spot f lo hi A B) (hT : 0 < T) {p l r : ℝ} (hl : A ≤ l)
    (hr : r ≤ B) (h1 : p-4*L ≤ T*prim f l) (h2 : T*prim f r ≤ p+2*d+4*L) :
    Ioc l r ⊆ win f T A B L d p := by
  intro z hz
  refine ⟨⟨hl.trans hz.1.le, hz.2.trans hr⟩, ?_⟩
  have e1 := mul_lt_mul_of_pos_left (hD.prim_lt hz.1 (.inl (s.fpos
    ⟨hl, hz.1.le.trans (hz.2.trans hr)⟩))) hT
  have e2 := mul_le_mul_of_nonneg_left (hD.mono hz.2) hT.le
  exact ⟨by linarith, by linarith⟩

theorem KeepErr.energy (hk : KeepErr f ψ A B hi O T L d κ p) (hψ : SqInt ψ) (hD : Dens f g)
    (s : Spot f lo hi A B) (hT : 0 < T) {l r : ℝ} (hl : A ≤ l) (hlr : l ≤ r) (hr : r ≤ B)
    (h1 : p-4*L ≤ T*prim f l) (h2 : T*prim f r ≤ p+2*d+4*L) :
    T*(∫ x in l..r, ψ x ^ 2) ≤ κ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hT.le) hk.sq
  rw [intervalIntegral.integral_of_le hlr]
  exact setIntegral_mono_set ((sq_on hψ s.lt.le).mono_set inter_subset_left)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall (sub_win hD s hT hl hr h1 h2))

/-- A bin over a stretch of length 2L of a kept window has a small mean of ψ. -/
theorem KeepErr.near (hk : KeepErr f ψ A B hi O T L d κ p)
    (hO : ∀ y ∉ O, ∀ l r, A ≤ l → l ≤ y → y ≤ r → r ≤ B → ∫ x in l..r, ψ x ≤ θ*(r-l))
    (hD : Dens f g) (s : Spot f lo hi A B) (hT : 0 < T) {l r q H : ℝ} (hH : 1 ≤ H)
    (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B) (h1 : T*prim f l ≤ q) (h2 : q+2*H ≤ T*prim f r)
    (hq : p-4*L ≤ q) (hq' : q+2*H ≤ p+2*d+4*L) : ∫ x in l..r, ψ x ≤ θ*(r-l) := by
  have hhi := s.hi_pos
  obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := q) hD.cont hlr.le ⟨h1, by linarith⟩
  obtain ⟨y, hy, hyt⟩ := time_onto (T := T) (t := q+2*H) hD.cont hlr.le ⟨by linarith, h2⟩
  have hxy : x < y := lt_of_not_ge fun hle => by
    have := mul_le_mul_of_nonneg_left (hD.mono hle) hT.le; linarith
  have hw := (s.time hD.cont hT.le (hl.trans hx.1) hxy.le (hy.2.trans hr)).2
  obtain ⟨z, hz, hzO⟩ : ∃ z ∈ Ioc x y, z ∉ O := by
    by_contra! hall
    have hsub : Ioc x y ⊆ O ∩ win f T A B L d p := subset_inter hall
      (sub_win hD s hT (hl.trans hx.1) (hy.2.trans hr) (by linarith) (by linarith))
    have h3 : volume.real (Ioc x y) ≤ volume.real (O ∩ win f T A B L d p) :=
      measureReal_mono hsub (measure_ne_top_of_subset
        (inter_subset_right.trans inter_subset_left) (by simp : volume (Icc A B) ≠ ∞))
    rw [Real.volume_real_Ioc_of_le hxy.le] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ T*hi)
    linarith [hk.small]
  exact hO z hzO l r hl (hx.1.trans hz.1.le) (hz.2.trans hy.2) hr

end OracleCount.PilotLower

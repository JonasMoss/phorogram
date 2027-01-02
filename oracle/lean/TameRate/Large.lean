import TameRate.Tame

/-! # Densities that are not in L²

If ∫f² is infinite, every histogram has an infinite loss (`loss_top`). If f is definable, then Mₙ is infinite as well
(`low_top`). The reason is that f increases towards a pole p with |x-p| f(x) ≤ 1 there, and |x-p||f'| is at least f/5.
So the second term of the minimum is at least a multiple of f² near p. -/

open MeasureTheory Set Filter FirstOrder TameBins
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {f : ℝ → ℝ} {s : Bool} {p R : ℝ} {n : ℕ}

/-- If Mₙ is finite, f² is integrable on each side of each point. -/
theorem sq_side (hL : OMinimal L) (hf : DFun L f) (h0 : ∀ x, 0 ≤ f x) (hm : Measurable f)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hP : Pieces f) (hn : 0 < n) (hl : IntegrableOn (low f n) (Ioc 0 1))
    (hR : 0 < R) (hl0 : 0 ≤ lft s p 0 R) (hr1 : rgt s p 0 R ≤ 1) :
    ∃ r > 0, IntegrableOn (fun x => f x ^ 2) (Ioo (lft s p 0 r) (rgt s p 0 r)) := by
  obtain ⟨r, hr, -, hq⟩ := piece_near hP hR hl0 hr1
  have hside : Side (𝓝[>] (0:ℝ)) := Or.inr ⟨0, Or.inl rfl⟩
  have hp : DFun L (pt s p) := by
    cases s
    · change DFun L fun y : ℝ => p-y
      definable
    · change DFun L fun y : ℝ => p+y
      definable
  have hd := hf.deriv hL
  have hF : DFun L fun y => f (pt s p y) := hf.comp hp
  have hG : DFun L fun y => deriv f (pt s p y) := hd.comp hp
  have d2 : Def L fun y => y*|deriv f (pt s p y)| ≤ f (pt s p y)/5 := by definable
  -- it is enough to bound f² by an integrable function of the distance
  have key {t : ℝ} (ht : 0 < t) {H : ℝ → ℝ} (hi : IntervalIntegrable H volume 0 t)
      (hb : ∀ y ∈ Ioo 0 t, f (pt s p y) ^ 2 ≤ H y) : ∃ r > 0, IntegrableOn (fun x => f x ^ 2)
        (Ioo (lft s p 0 r) (rgt s p 0 r)) := by
    refine ⟨t, ht, (intervalIntegrable_iff_integrableOn_Ioo_of_le (lft_le ht.le)).mp (side_integrable ?_)⟩
    refine hi.mono_fun' (side_measurable (hm.pow_const 2)).aestronglyMeasurable ?_
    rw [uIoc_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb y hy
  rcases hq.mono_dist h0 with hmo | hmo
  · refine key (half_pos hr) (H := fun _ => f (pt s p (r/2)) ^ 2) intervalIntegrable_const fun y hy => ?_
    exact pow_le_pow_left₀ (h0 _) (hmo ⟨hy.1, by linarith [hy.2]⟩ ⟨by linarith, by linarith⟩ hy.2.le) 2
  rcases d2.side hL hside with c2 | c2
  · obtain ⟨t, ht, htr, h2⟩ := small c2 hr
    have hq := hq.shrink ht htr
    have hup := hq.slow_up h2
    set C := (t/2)^(1/5:ℝ) * f (pt s p (t/2))
    refine key (half_pos ht) (H := fun y => C^2 * y^(-(2/5):ℝ))
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _) fun y hy => ?_
    have hy0 := hy.1
    have h3 : y^(1/5:ℝ) * f (pt s p y) ≤ C := hup ⟨hy.1, by linarith [hy.2]⟩ ⟨by linarith, by linarith⟩ hy.2.le
    have h4 := pow_le_pow_left₀ (mul_nonneg (by positivity) (h0 _)) h3 2
    have e : (y^(1/5:ℝ))^2 = y^(2/5:ℝ) := by rw [← Real.rpow_mul_natCast hy0.le]; norm_num
    rw [mul_pow, e] at h4
    rw [Real.rpow_neg hy0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  · obtain ⟨t, ht, htr, h2⟩ := small c2 hr
    have hq := hq.shrink ht htr
    have hmo := hmo.mono (Ioo_subset_Ioo_right htr)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hfi : IntegrableOn f (Ioc 0 1) := by
      by_contra hc
      rw [intervalIntegral.integral_of_le zero_le_one, integral_undef hc] at h1
      exact zero_ne_one h1
    -- f is at most one over the distance
    have hb (y) (hy : y ∈ Ioo 0 t) : y * f (pt s p y) ≤ 1 := by
      have hj := side_in (s := s) (p := p) le_rfl hy.2.le
      have hlr := lft_le (s := s) (p := p) hy.1.le
      have hsub : Ioc (lft s p 0 y) (rgt s p 0 y) ⊆ Ioc 0 1 :=
        Ioc_subset_Ioc (hq.left.trans hj.1) (hj.2.trans hq.right)
      have h3 : ∫ x in (lft s p 0 y)..(rgt s p 0 y), f (pt s p y) ≤ ∫ x in (lft s p 0 y)..(rgt s p 0 y), f x := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hlr intervalIntegrable_const
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr (hfi.mono_set hsub)) fun x hx => ?_
        obtain ⟨z, hz, rfl⟩ := exists_pt hx
        exact hmo ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2.le
      rw [intervalIntegral.integral_const, rgt_sub_lft, sub_zero, smul_eq_mul] at h3
      refine h3.trans ?_
      rw [← h1, intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set hfi (ae_of_all _ h0) (ae_of_all _ hsub)
    set c : ℝ := 1/(5*n)
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hnc : (n:ℝ)*c = 1/5 := by simp only [c]; field_simp
    have hGi (a b : ℝ) : IntervalIntegrable ((Ioc (0:ℝ) 1).indicator (low f n)) volume a b :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr hl).intervalIntegrable
    refine key ht ((side_integrable' (s := s) (p := p) (R := t) hGi).const_mul (c^2)⁻¹) fun y hy => ?_
    have h3 : pt s p y ∈ Ioo (lft s p 0 t) (rgt s p 0 t) := pt_mem.mpr hy
    rw [indicator_of_mem (show pt s p y ∈ Ioc (0:ℝ) 1 from
      ⟨hq.left.trans_lt h3.1, h3.2.le.trans hq.right⟩), le_inv_mul_iff₀ (by positivity)]
    have hf0 := h0 (pt s p y)
    refine le_min (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc0.le hc1)) ?_
    rw [← mul_pow]
    refine le_root hn (by positivity) (le_of_mul_le_mul_left ?_ hy.1)
    have h4 : c^2 ≤ 1 := pow_le_one₀ hc0.le hc1
    have h5 := hb y hy
    have hyf : 0 ≤ y * f (pt s p y) := mul_nonneg hy.1.le hf0
    calc y*(n*(c*f (pt s p y))^3) = (n*c)*(c^2*(y*f (pt s p y)))*f (pt s p y)^2 := by ring
      _ ≤ (n*c)*(1*1)*f (pt s p y)^2 := by gcongr
      _ = f (pt s p y)*(f (pt s p y)/5) := by rw [hnc]; ring
      _ ≤ f (pt s p y)*(y*|deriv f (pt s p y)|) := mul_le_mul_of_nonneg_left (not_le.mp (h2 y hy)).le hf0
      _ = _ := by ring

/-- **Mₙ is infinite if f is not in L².** -/
theorem low_top (hL : OMinimal L) (hf : DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hn : 0 < n) (h2 : ¬ MemLp f 2 unitVol) : ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (low f n x) = ⊤ := by
  obtain ⟨hm, hP, -⟩ := tamePieces L hL f hf
  by_contra hc
  have hl : IntegrableOn (low f n) (Ioc 0 1) := by
    refine ⟨(low_meas hm n).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (low_nonneg h0 n))]
    exact Ne.lt_top hc
  refine h2 ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_)
  have h3 : IntegrableOn (fun x => f x ^ 2) (Icc 0 1) := by
    refine LocallyIntegrableOn.integrableOn_isCompact (fun p hp => ?_) isCompact_Icc
    have ha : ∃ r > 0, IntegrableOn (fun x => f x ^ 2) (Ioo (p-r) p ∩ Icc 0 1) := by
      rcases hp.1.eq_or_lt with h | h
      · refine ⟨1, one_pos, ?_⟩
        have e : Ioo (p-1) p ∩ Icc 0 1 = ∅ := by
          ext x; simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_empty_iff_false, iff_false]; intro hx; linarith
        rw [e]; exact integrableOn_empty
      · obtain ⟨r, hr, h4⟩ := sq_side (s := false) (p := p) (R := p) hL hf.dfun h0 hm h1 hP hn hl h (by simp [lft])
          (by simpa [rgt] using hp.2)
        exact ⟨r, hr, by simpa [lft, rgt] using h4.mono_set inter_subset_left⟩
    have hb : ∃ r > 0, IntegrableOn (fun x => f x ^ 2) (Ioo p (p+r) ∩ Icc 0 1) := by
      rcases hp.2.eq_or_lt with h | h
      · refine ⟨1, one_pos, ?_⟩
        have e : Ioo p (p+1) ∩ Icc 0 1 = ∅ := by
          ext x; simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_empty_iff_false, iff_false]; intro hx; linarith
        rw [e]; exact integrableOn_empty
      · obtain ⟨r, hr, h4⟩ := sq_side (s := true) (p := p) (R := 1-p) hL hf.dfun h0 hm h1 hP hn hl (by linarith)
          (by simpa [lft] using hp.1) (by simp [rgt])
        exact ⟨r, hr, by simpa [lft, rgt] using h4.mono_set inter_subset_left⟩
    obtain ⟨r, hr, ha⟩ := ha
    obtain ⟨t, ht, hb⟩ := hb
    refine ⟨Ioo (p-r) (p+t) ∩ Icc 0 1, inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
      self_mem_nhdsWithin, ((ha.union hb).union (integrableOn_singleton (by simp) (by simp) : IntegrableOn (fun x => f x ^ 2) {p})).mono_set ?_⟩
    rintro x ⟨hx, hx1⟩
    rcases lt_trichotomy x p with h | h | h
    · exact Or.inl (Or.inl ⟨⟨hx.1, h⟩, hx1⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨⟨h, hx.2⟩, hx1⟩)
  exact h3.mono_set Ioc_subset_Icc_self

/-- **Every histogram has an infinite loss if f is not in L².** -/
theorem loss_top {h : ℝ → ℝ} (hm : Measurable f) (hh : MemLp h 2 unitVol) (h2 : ¬ MemLp f 2 unitVol) :
    ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal ((h x - f x)^2) = ⊤ := by
  by_contra hc
  have h3 : MemLp (fun x => h x - f x) 2 unitVol := by
    have hme : AEStronglyMeasurable (fun x => h x - f x) unitVol := hh.aestronglyMeasurable.sub hm.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hme).2 ⟨hme.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact Ne.lt_top hc
  refine h2 ((hh.sub h3).ae_eq (ae_of_all _ fun x => ?_))
  simp

end OracleCount.TameRate

module

public import GridGeneral.PlacedSum

/-! # Grids placed by a density

`Placement r c`: r is integrable on [0,1] with integral 1, and r ≥ c almost everywhere. The points
`placed r G` are the x in [0,1] at which the integral of r up to x is i/G for some i ≤ G. If c > 0
they form a mesh of G cells, each with r-mass 1/G. No bound on r from above and no continuity is
needed. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {r s : ℝ → ℝ} {c x y : ℝ} {G m : ℕ} {p : ℕ → ℝ}

/-- A density of grid points on [0,1], at least c. -/
structure Placement (r : ℝ → ℝ) (c : ℝ) : Prop where
  int : IntervalIntegrable r volume 0 1
  low : ∀ᵐ x ∂unitVol, c ≤ r x
  mass : (∫ x in (0:ℝ)..1, r x) = 1

/-- Allowed knots: points where the integral of r is a multiple of 1/G. -/
def placed (r : ℝ → ℝ) (G : ℕ) : Set ℝ := {x | x ∈ Icc (0:ℝ) 1 ∧ ∃ i ≤ G, prim r x = i / G}

/-! ### The distribution function of the placement -/

theorem Placement.intOn (h : Placement r c) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable r volume x y :=
  h.int.mono_set (by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)

theorem Placement.sub (h : Placement r c) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    prim r y - prim r x = ∫ t in x..y, r t :=
  intervalIntegral.integral_interval_sub_left (h.intOn ⟨le_rfl, zero_le_one⟩ hy)
    (h.intOn ⟨le_rfl, zero_le_one⟩ hx)

theorem Placement.sub_ge (h : Placement r c) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    c * (y - x) ≤ prim r y - prim r x := by
  rw [h.sub ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩]
  have h1 : ∫ _ in x..y, c = c * (y - x) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← h1]
  refine intervalIntegral.integral_mono_ae_restrict hxy intervalIntegrable_const
    (h.intOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩) ?_
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hx hy) h.low

theorem Placement.le_iff (h : Placement r c) (hc : 0 < c) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : prim r x ≤ prim r y ↔ x ≤ y := by
  constructor
  · intro h1
    by_contra h2
    have h3 := h.sub_ge hy.1 (not_le.1 h2).le hx.2
    nlinarith [mul_pos hc (sub_pos.2 (not_le.1 h2))]
  · intro h1
    have h3 := h.sub_ge hx.1 h1 hy.2
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 h1)]

theorem Placement.lt_iff (h : Placement r c) (hc : 0 < c) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : prim r x < prim r y ↔ x < y := by
  simpa only [not_le] using (h.le_iff hc hy hx).not

theorem Placement.contOn (h : Placement r c) : ContinuousOn (prim r) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := r) (a := 0) (b := 1)
    (by rw [uIcc_of_le zero_le_one]
        exact (integrableOn_Icc_iff_integrableOn_Ioc).2
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h.int))
  rwa [uIcc_of_le zero_le_one] at this

/-- **The placed points form a mesh.** -/
theorem Placement.exists_mesh (h : Placement r c) (hc : 0 < c) (hG : 0 < G) :
    ∃ p, Mesh p G ∧ (∀ i ≤ G, prim r (p i) = i / G) ∧ placed r G = meshSet p G := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h0 : prim r 0 = 0 := prim_zero
  have h1 : prim r 1 = 1 := h.mass
  have hex (i : ℕ) : ∃ x, i ≤ G → x ∈ Icc (0:ℝ) 1 ∧ prim r x = i / G := by
    by_cases hi : i ≤ G
    · have h2 := intermediate_value_Icc zero_le_one h.contOn
      rw [h0, h1] at h2
      obtain ⟨x, hx, h3⟩ := h2 (show (i:ℝ) / G ∈ Icc (0:ℝ) 1 from
        ⟨by positivity, (div_le_one hG').2 (by exact_mod_cast hi)⟩)
      exact ⟨x, fun _ => ⟨hx, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose p hp using hex
  have hinj {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (e : prim r x = prim r y) :
      x = y := le_antisymm ((h.le_iff hc hx hy).1 e.le) ((h.le_iff hc hy hx).1 e.ge)
  refine ⟨p, ⟨fun i j hij hj => ?_, ?_, ?_⟩, fun i hi => (hp i hi).2, ?_⟩
  · refine (h.lt_iff hc (hp i (by omega)).1 (hp j hj).1).1 ?_
    rw [(hp i (by omega)).2, (hp j hj).2]
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) hG'
  · exact hinj (hp 0 (Nat.zero_le _)).1 ⟨le_rfl, zero_le_one⟩ (by
      rw [(hp 0 (Nat.zero_le _)).2, h0, Nat.cast_zero, zero_div])
  · exact hinj (hp G le_rfl).1 ⟨zero_le_one, le_rfl⟩ (by
      rw [(hp G le_rfl).2, h1, div_self hG'.ne'])
  · ext x
    constructor
    · rintro ⟨hx, i, hi, h2⟩
      exact ⟨i, hi, hinj hx (hp i hi).1 (h2.trans (hp i hi).2.symm)⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hp i hi).1, i, hi, (hp i hi).2⟩

/-! ### The L¹ distance of two placements -/

/-- The L¹ distance on [0,1]. -/
def l1 (r s : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, |r x - s x|

theorem l1_nonneg (r s : ℝ → ℝ) : 0 ≤ l1 r s :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _

theorem Placement.diff_int (h : Placement r c) (h' : Placement s c) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : IntervalIntegrable (fun t => |r t - s t|) volume x y :=
  ((h.intOn hx hy).sub (h'.intOn hx hy)).abs

/-- Masses of an interval differ by at most the integral of |r - s| there. -/
theorem Placement.mass_diff (h : Placement r c) (h' : Placement s c) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : |(prim r y - prim r x) - (prim s y - prim s x)| ≤ ∫ t in x..y, |r t - s t| := by
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx, hxy.trans hy⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hx.trans hxy, hy⟩
  rw [h.sub hx' hy', h'.sub hx' hy',
    ← intervalIntegral.integral_sub (h.intOn hx' hy') (h'.intOn hx' hy')]
  exact intervalIntegral.abs_integral_le_integral_abs hxy

theorem Placement.part_le (h : Placement r c) (h' : Placement s c) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : ∫ t in x..y, |r t - s t| ≤ l1 r s :=
  intervalIntegral.integral_mono_interval hx hxy hy (ae_of_all _ fun _ => abs_nonneg _)
    (h.diff_int h' ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)

theorem Placement.prim_diff (h : Placement r c) (h' : Placement s c) (hx : x ∈ Icc (0:ℝ) 1) :
    |prim r x - prim s x| ≤ l1 r s := by
  have h1 := (h.mass_diff h' le_rfl hx.1 hx.2).trans (h.part_le h' le_rfl hx.1 hx.2)
  simpa only [prim_zero, sub_zero] using h1

/-- The mean of |r - s| on the block that contains x. -/
def blockErr (r s : ℝ → ℝ) (p : ℕ → ℝ) (m N : ℕ) : ℝ → ℝ :=
  blockFn (fun J => p (J*m)) (Finset.range N) fun J =>
    (∫ t in p (J*m)..p ((J+1)*m), |r t - s t|) / (p ((J+1)*m) - p (J*m))

/-- Averaging over blocks does not increase the integral. -/
theorem blockErr_integral (h : Placement r c) (h' : Placement s c) (hp : Mesh p G) (hm : 0 < m) :
    (∀ x, 0 ≤ blockErr r s p m (G/m) x) ∧
      ∫ x, blockErr r s p m (G/m) x ∂unitVol ≤ l1 r s := by
  have hle (J : ℕ) (hJ : J ≤ G/m) : J*m ≤ G :=
    (Nat.mul_le_mul_right m hJ).trans (Nat.div_mul_le_self G m)
  have hlt (J : ℕ) (hJ : J < G/m) : p (J*m) < p ((J+1)*m) :=
    hp.lt _ _ (by rw [Nat.succ_mul]; omega) (hle (J+1) hJ)
  have hmem (J : ℕ) (hJ : J ≤ G/m) := hp.win_all.mem (hle J hJ)
  constructor
  · refine blockFn_nonneg fun J hJ => ?_
    have h1 := hlt J (Finset.mem_range.1 hJ)
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall h1.le fun _ => abs_nonneg _)
      (sub_pos.2 h1).le
  · rw [blockErr, blockFn_integral fun J hJ => by
      have := Finset.mem_range.1 hJ
      exact ⟨(hmem J this.le).1, (hlt J this).le, (hmem (J+1) this).2⟩]
    have e : ∀ J ∈ Finset.range (G/m), (p ((J+1)*m) - p (J*m)) *
        ((∫ t in p (J*m)..p ((J+1)*m), |r t - s t|) / (p ((J+1)*m) - p (J*m))) =
        ∫ t in p (J*m)..p ((J+1)*m), |r t - s t| := fun J hJ =>
      mul_div_cancel₀ _ (sub_pos.2 (hlt J (Finset.mem_range.1 hJ))).ne'
    have e3 := intervalIntegral.sum_integral_adjacent_intervals (n := G/m) (μ := volume)
      (a := fun J : ℕ => p (J*m)) (f := fun t => |r t - s t|)
      fun J hJ => h.diff_int h' (hmem J hJ.le) (hmem (J+1) hJ)
    rw [zero_mul, hp.first] at e3
    rw [Finset.sum_congr rfl e, e3]
    exact h.part_le h' le_rfl (hmem _ le_rfl).1 (hmem _ le_rfl).2

/-- Nonnegative functions with summable integrals tend to zero almost everywhere. -/
theorem ae_tendsto_of_summable {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} (h0 : ∀ n x, 0 ≤ φ n x)
    (hm : ∀ n, Measurable (φ n)) (hi : ∀ n, Integrable (φ n) unitVol)
    (hle : ∀ n, ∫ x, φ n x ∂unitVol ≤ ε n) (hs : Summable ε) :
    ∀ᵐ x ∂unitVol, Tendsto (fun n => φ n x) atTop (𝓝 0) := by
  have h1 : ∑' n, ∫⁻ x, ENNReal.ofReal (φ n x) ∂unitVol ≠ ⊤ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (h0 n))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  rw [← lintegral_tsum fun n => (hm n).ennreal_ofReal.aemeasurable] at h1
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n =>
    (hm n).ennreal_ofReal.aemeasurable) h1] with x hx
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rw [ENNReal.toReal_zero] at h3
  exact h3.congr fun n => ENNReal.toReal_ofReal (h0 n x)

end OracleCount.GridGeneral

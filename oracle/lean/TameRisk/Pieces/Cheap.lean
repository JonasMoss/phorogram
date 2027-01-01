module

public import TameRisk.Pieces.Hardy
public import TameRisk.Pieces.Cuts

/-! # Tame densities with a finite J

Written proof: `oracle/entries/roughness.md`, section 3, Theorem 4, the case J < ∞. Let g = f² and φ = |g'|^(2/3),
so φ = 2^(2/3) (f|f'|)^(2/3). An interval with no cut inside has b_I(g)^(2/3) ≤ ∫_I φ (`piece`). So g is square
integrable. At most one interval of a family crosses each cut, and there b_I(g)² ≤ ∫_I g². -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk SquareRisk SquareRisk.Facts
namespace Pieces

variable {f g : ℝ → ℝ} {E : Finset ℝ} {l r : ℝ} {S : Finset (ℝ × ℝ)}

/-- The bias of f² is at most the squared distance to any constant. -/
theorem bias_lint (h : QDens f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (c : ℝ) :
    ENNReal.ofReal (bias (sq f) l r) ≤ ∫⁻ x in Ioc l r, ‖sq f x - c‖ₑ ^ 2 := by
  have h1 := (nice_cut h).two
  rw [← bias_congr (sq_eqOn (cut_eqOn f)) hl hlr.le hr]
  refine (ENNReal.ofReal_le_ofReal (h1.bias_le hlr c)).trans_eq ?_
  rw [intervalIntegral.integral_of_le hlr.le, ofReal_integral_eq_lintegral_ofReal
    (h1.sq_int c l r).1 (ae_of_all _ fun x => sq_nonneg _)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [sq_eqOn (cut_eqOn f) ⟨hl.trans_lt hx.1, hx.2.trans hr⟩]
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]

theorem qdens_of (h : L2Dens f) (h4 : Integrable (fun x => sq f x ^ 2) unitVol) : QDens f where
  meas := h.meas
  nonneg := h.nonneg
  mass := h.mass
  four := by
    refine (integrable_norm_rpow_iff h.meas.aestronglyMeasurable (by norm_num) (by norm_num)).mp
      (h4.congr (ae_of_all _ fun x => ?_))
    have e : (4:ℝ≥0∞).toReal = ((4:ℕ):ℝ) := by norm_num
    simp only [SquareRisk.sq]
    rw [e, Real.rpow_natCast, Real.norm_of_nonneg (h.nonneg x)]
    ring

/-- |(f²)'|^(2/3) is integrable. -/
theorem rate_lint (hE : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → Free E a b → DifferentiableOn ℝ f (Ioo a b))
    (hf : ∀ x, 0 ≤ f x) (hJ : Integrable (rate f) unitVol) :
    ∫⁻ x, ‖deriv (sq f) x‖ₑ ^ (2/3:ℝ) ∂unitVol ≠ ∞ := by
  refine ne_of_eq_of_ne (lintegral_congr_ae ?_) ((hJ.const_mul ((2:ℝ)^(2/3:ℝ))).lintegral_lt_top).ne
  filter_upwards [cover_ae E] with x ⟨a, ha, b, hb, hx, hF⟩
  have hd := (hE a b (ends_mem ha).1 (hx.1.trans hx.2) (ends_mem hb).2 hF).differentiableAt
    (isOpen_Ioo.mem_nhds hx)
  have e : deriv (sq f) x = 2 * f x * deriv f x := by
    have : deriv (SquareRisk.sq f) x = _ := (hd.hasDerivAt.pow 2).deriv
    simpa using this
  rw [e, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), rate,
    ← Real.mul_rpow (by norm_num) (mul_nonneg (hf x) (abs_nonneg _)), abs_mul,
    abs_of_nonneg (mul_nonneg zero_le_two (hf x)), mul_assoc]

/-- If each interval without a cut is close to a constant, then g is square integrable. -/
theorem sq_integrable (hg : Measurable g) (h : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → Free E a b →
    ∃ c, ∫⁻ x in Ioo a b, ‖g x - c‖ₑ ^ 2 < ∞) : Integrable (fun x => g x ^ 2) unitVol := by
  classical
  let P := (ends E ×ˢ ends E).filter fun I => I.1 < I.2 ∧ Free E I.1 I.2
  have h1 : IntegrableOn (fun x => g x ^ 2) (⋃ I ∈ P, Ioo I.1 I.2) volume := by
    refine integrableOn_finset_iUnion.mpr fun I hI => ?_
    simp only [P, Finset.mem_filter, Finset.mem_product] at hI
    obtain ⟨c, hc⟩ := h I.1 I.2 (ends_mem hI.1.1).1 hI.2.1 (ends_mem hI.1.2).2 hI.2.2
    have h2 : MemLp (fun x => g x - c) 2 (volume.restrict (Ioo I.1 I.2)) := by
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
        eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
          (hg.sub_const c).aestronglyMeasurable]
      simpa using hc
    have h3 := (h2.add (memLp_const c)).integrable_sq
    refine h3.congr (ae_of_all _ fun x => ?_)
    simp
  refine Integrable.mono_measure h1 ?_
  rw [unitVol]
  refine Measure.restrict_mono_ae ?_
  have := (ae_restrict_iff' measurableSet_Ioc).mp (cover_ae E)
  filter_upwards [this] with x hx hx1
  obtain ⟨a, ha, b, hb, h2, h3⟩ := hx hx1
  exact mem_iUnion₂.mpr ⟨(a,b), by simp [P, ha, hb, h3, h2.1.trans h2.2], h2⟩

/-- Condition (A) from the two bounds: ∫_I φ without a cut, and ∫_I ψ with a cut. -/
theorem gather {φ ψ : ℝ → ℝ≥0∞} (hφm : Measurable φ) (hφ : ∫⁻ x, φ x ∂unitVol ≠ ∞)
    (hψ : ∫⁻ x, ψ x ∂unitVol ≠ ∞)
    (h1 : ∀ l r, 0 ≤ l → l < r → r ≤ 1 → Free E l r →
      ENNReal.ofReal (bias g l r ^ (1/3:ℝ)) ≤ ∫⁻ x in Ioc l r, φ x)
    (h2 : ∀ l r, 0 ≤ l → l < r → r ≤ 1 →
      ENNReal.ofReal (bias g l r ^ (1/3:ℝ)) ≤ (∫⁻ x in Ioc l r, ψ x) ^ (1/3:ℝ)) : NoGather g := by
  classical
  intro ε hε
  set k : ℝ := ε / 2 / (E.card + 1)
  have hk : 0 < k := by positivity
  have hm : min (ENNReal.ofReal (ε/2)) (ENNReal.ofReal k ^ 3) ≠ 0 := by
    simp only [ne_eq, min_eq_iff, not_or, not_and]
    constructor
    · intro h; exact absurd h (by simpa using hε)
    · intro h; exact absurd h (by simpa using hk)
  have hi : ∫⁻ x, (φ x + ψ x) ∂unitVol ≠ ∞ := by
    rw [lintegral_add_left hφm]; exact ENNReal.add_ne_top.mpr ⟨hφ, hψ⟩
  obtain ⟨δ, hδ, hs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hi hm
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < δ := by
    obtain ⟨q, -, hq0, hq⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    exact ⟨q, by simpa using hq0, hq⟩
  refine ⟨η, hη0, fun S hS hl => ?_⟩
  have hU := hs (⋃ I ∈ S, Ioc I.1 I.2) ((union_vol hS).trans_lt
    ((ENNReal.ofReal_le_ofReal hl).trans_lt hη))
  have hb (I) (hI : I ∈ S) : 0 ≤ bias g I.1 I.2 ^ (1/3:ℝ) :=
    Real.rpow_nonneg (bias_nonneg (hS.sub I hI).2.1.le) _
  have hF : ∑ I ∈ S with Free E I.1 I.2, ENNReal.ofReal (bias g I.1 I.2 ^ (1/3:ℝ)) ≤
      ENNReal.ofReal (ε/2) := by
    refine (Finset.sum_le_sum fun I hI => ?_).trans <|
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)).trans <|
      (sum_lint hS φ).trans_le <| (lintegral_mono fun x => le_self_add).trans <|
      hU.le.trans (min_le_left _ _)
    have := hS.sub I (Finset.mem_filter.mp hI).1
    exact h1 _ _ this.1 this.2.1 this.2.2 (Finset.mem_filter.mp hI).2
  have hC : ∑ I ∈ S with ¬ Free E I.1 I.2, ENNReal.ofReal (bias g I.1 I.2 ^ (1/3:ℝ)) ≤
      ENNReal.ofReal (ε/2) := by
    have h3 : ∀ I ∈ S.filter fun I => ¬ Free E I.1 I.2,
        ENNReal.ofReal (bias g I.1 I.2 ^ (1/3:ℝ)) ≤ ENNReal.ofReal k := fun I hI => by
      have hI := (Finset.mem_filter.mp hI).1
      have := hS.sub I hI
      refine (h2 _ _ this.1 this.2.1 this.2.2).trans ?_
      have h4 : ∫⁻ x in Ioc I.1 I.2, ψ x ≤ ENNReal.ofReal k ^ 3 := by
        refine (Finset.single_le_sum (f := fun I : ℝ × ℝ => ∫⁻ x in Ioc I.1 I.2, ψ x)
          (fun _ _ => zero_le) hI).trans <| (sum_lint hS ψ).trans_le <|
          (lintegral_mono fun x => le_add_self).trans <| hU.le.trans (min_le_right _ _)
      refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq ?_
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : ((S.filter fun I => ¬ Free E I.1 I.2).card : ℝ) ≤ E.card + 1 := by
      exact_mod_cast (cross_card hS E).trans (Nat.le_succ _)
    refine (mul_le_mul_of_nonneg_right h5 hk.le).trans_eq ?_
    simp only [k]; field_simp
  have := add_le_add hF hC
  rw [Finset.sum_filter_add_sum_filter_not, ← ENNReal.ofReal_sum_of_nonneg hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at this
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp this

end Pieces
open Pieces

/-- **Part 2.** With finitely many pieces, a finite J gives f⁴ integrable and condition (A) for f². -/
theorem piecesCheap : PiecesCheap := by
  rintro f h ⟨E, hE⟩ hJ
  have hφ := rate_lint (E := E) (fun a b ha hab hb hF => (hE a b ha hab hb hF).1) h.nonneg hJ
  have hp (l r) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hF : Free E l r) :
      ∃ c, ∫⁻ x in Ioc l r, ‖sq f x - c‖ₑ ^ 2 ≤
        (∫⁻ x in Ioc l r, ‖deriv (sq f) x‖ₑ ^ (2/3:ℝ)) ^ 3 := by
    obtain ⟨h1, h2, h3⟩ := hE l r hl hlr hr hF
    have := piece (g := sq f) hlr (h1.pow 2) h2 h3
    simpa only [restrict_Ioo_eq_restrict_Ioc] using this
  have hg : Measurable (sq f) := h.meas.pow_const 2
  have h4 : Integrable (fun x => sq f x ^ 2) unitVol :=
    sq_integrable (E := E) hg fun a b ha hab hb hF => by
      obtain ⟨c, hc⟩ := hp a b ha hab hb hF
      refine ⟨c, (lintegral_mono_set Ioo_subset_Ioc_self).trans_lt (hc.trans_lt ?_)⟩
      refine ENNReal.pow_lt_top (lt_of_le_of_lt ?_ hφ.lt_top)
      exact lintegral_mono' (Measure.restrict_mono_set _ (Ioc_subset_Ioc ha hb)) le_rfl
  have hq := qdens_of h h4
  refine ⟨hq, gather (E := E) ((measurable_deriv _).eNorm.pow_const _) hφ
    (ψ := fun x => ‖sq f x‖ₑ ^ 2) ?_ (fun l r hl hlr hr hF => ?_) fun l r hl hlr hr => ?_⟩
  · have := h4.2.ne
    simpa using this
  · obtain ⟨c, hc⟩ := hp l r hl hlr hr hF
    rw [← ENNReal.ofReal_rpow_of_nonneg (bias_nonneg hlr.le) (by norm_num)]
    refine (ENNReal.rpow_le_rpow ((bias_lint hq hl hlr hr c).trans hc) (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  · rw [← ENNReal.ofReal_rpow_of_nonneg (bias_nonneg hlr.le) (by norm_num)]
    exact ENNReal.rpow_le_rpow (by simpa using bias_lint hq hl hlr hr 0) (by norm_num)

end OracleCount.TameRisk

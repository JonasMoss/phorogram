module

public import SquareRisk.Facts.Slope
public import SquareRisk.Facts.Moment
public import SquareRisk.Facts.Vanish

/-! # Steps 2 and 3: `squareCheap`

Lemma 5 and the integrals over the shells bound the two sums. Lemma 6 follows by dominated
convergence. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

namespace Facts
variable {f g : ℝ → ℝ} {x p V : ℝ} {K m j : ℕ}

theorem log_four (k : ℕ) : 1 + Real.log (1 + 3*4^k) ≤ 3*(k+1) := by
  have h1 : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have h2 := Real.log_le_log (by positivity) (by rw [pow_succ]; linarith : 1 + 3*(4:ℝ)^k ≤ 4^(k+1))
  rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h2
  push_cast at h2
  have h3 := Real.log_two_lt_d9
  have h4 : ((k:ℝ)+1)*(2*Real.log 2) ≤ (k+1)*2 := by gcongr; linarith
  norm_num at h2 ⊢
  linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- One function with a finite integral that bounds both sums for all m. -/
theorem bound (h : Nice f) (hV : RoughLE (sq f) p V) (hp : 2/3 < p) (K : ℕ) :
    ∃ Φ : ℝ → ℝ≥0∞, Measurable Φ ∧ ∫⁻ x, Φ x ∂unitVol ≠ ⊤ ∧ ∀ᵐ x ∂unitVol, ∀ m : ℕ, 0 < m →
      (0 < K → stepSum f K m x ≤ Φ x) ∧ falseSum f m x ≤ Φ x := by
  have hq : 4*(8:ℝ)^(-p) < 1 := by
    rw [show (8:ℝ) = 2^(3:ℝ) by norm_num, show (4:ℝ) = 2^(2:ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨Φ, hm, hi, hb⟩ := shell hV (by linarith)
    (φ := fun k : ℕ => (72*(K:ℝ)*(3*(k+1)) + 48)*4^k) (fun k => by positivity) (by
      have h1 := summable_geometric_of_lt_one (by positivity) hq
      have h2 := summable_pow_mul_geometric_of_norm_lt_one 1
        (by rwa [Real.norm_of_nonneg (by positivity)] : ‖4*(8:ℝ)^(-p)‖ < 1)
      refine ((h2.mul_left (864*(K:ℝ))).add (h1.mul_left (1728*(K:ℝ)+192))).congr fun k => ?_
      rw [mul_pow, pow_succ (4:ℝ) k]; push_cast; ring)
  refine ⟨Φ, hm, hi, ?_⟩
  filter_upwards [hb, ae_Ioo, ae_restrict_of_ae (ae_leb h.two)] with x ⟨k, hk, hk'⟩ hx hL m hm
  have hk2 : Flat (sq f) 0 1 ((2^k)^3) x := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num; exact hk
  have e : ((2:ℝ)^k)^2 = 4^k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  constructor
  · intro hK
    refine (step_sum h hL (by positivity) hk2 hm hK fun j _ => ⟨lo_nonneg j hx.1,
      hi_le j hx.2.le⟩).trans (le_trans (ENNReal.ofReal_le_ofReal ?_) hk')
    rw [e]
    gcongr
    have := mul_le_mul_of_nonneg_left (log_four k) (by positivity : 0 ≤ 72*(K:ℝ))
    linarith
  · refine (false_sum h ⟨hx.1, hx.2.le⟩ hL (one_le_pow₀ (by norm_num)) hk2 hm).trans
      (le_trans (ENNReal.ofReal_le_ofReal ?_) hk')
    rw [e]
    gcongr
    have : 0 ≤ 72*(K:ℝ)*(3*(k+1)) := by positivity
    linarith

/-- A function of the left end of the dyadic interval is measurable. -/
theorem lo_meas (j : ℕ) (G : ℝ → ℝ≥0∞) : Measurable fun x => G (lo j x) :=
  (Measurable.of_discrete (f := fun z : ℤ => G (((z:ℝ) - 1)/2^j))).comp
    (Int.measurable_ceil.comp (measurable_const_mul (2^j)))

theorem stepSum_meas (f : ℝ → ℝ) (K m : ℕ) : Measurable (stepSum f K m) :=
  Measurable.tsum fun j => lo_meas j fun t => if start K m ≤ j then
    ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * 2^j * min (lineErr f t (t + (1/2)^j))
      (K * (1 + Real.log (1 + (m * ∫ y in t..(t + (1/2)^j), f y) /
        ((m:ℝ)^(4/3:ℝ) * ((1/2)^j)^2))) * (m * ∫ y in t..(t + (1/2)^j), f y) /
          ((m:ℝ)^2 * (1/2)^j))) else 0

/-- **Lemma 6.** -/
theorem steps_zero (h : Nice f) (hV : RoughLE (sq f) p V) (hp : 2/3 < p)
    (hs : ∀ᵐ x ∂unitVol, (0 < f x → ∃ d, SlopeAt f x d) ∧ (f x = 0 → SlopeAt (sq f) x 0))
    (hK : 0 < K) : Tendsto (fun m => ∫⁻ x, stepSum f K m x ∂unitVol) atTop (𝓝 0) := by
  obtain ⟨Φ, hm, hi, hb⟩ := bound h hV hp K
  have h1 := tendsto_lintegral_filter_of_dominated_convergence (μ := unitVol) (l := atTop)
    (F := fun m => stepSum f K m) (f := fun _ => 0) Φ
    (Eventually.of_forall fun m => stepSum_meas f K m)
    ((eventually_gt_atTop 0).mono fun m hm => hb.mono fun x hx => (hx m hm).1 hK) hi ?_
  · simpa using h1
  filter_upwards [hs, ae_restrict_of_ae (ae_leb h.two)] with x hx hL
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, stepSum f K m x ≤ ENNReal.ofReal η := by
    intro η hη
    rcases (h.nonneg x).eq_or_lt with h0 | h0
    · exact vanish_zero h hK hL h0.symm (hx.2 h0.symm) hη
    · obtain ⟨d, hd⟩ := hx.1 h0
      exact vanish_slope h hK hd hη
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨η, hη, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  refine (key η (by exact_mod_cast hη)).mono fun m hm => hm.trans ?_
  rw [ENNReal.ofReal_coe_nnreal]; exact h2.le

/-! ### From `cut f` to f -/

theorem cnt_congr (h : EqOn f g (Ioc 0 1)) (hx : x ∈ Ioc (0:ℝ) 1) : cnt f m j x = cnt g m j x := by
  rw [cnt, cnt, int_congr h (fun a _ => a) (lo_nonneg j hx.1)
    (le_add_of_nonneg_right (by positivity)) (hi_le j hx.2)]

theorem stepSum_congr (h : EqOn f g (Ioc 0 1)) (hx : x ∈ Ioc (0:ℝ) 1) :
    stepSum f K m x = stepSum g K m x := by
  refine tsum_congr fun j => ?_
  have h1 : lineErr f (lo j x) (lo j x + (1/2)^j) = lineErr g (lo j x) (lo j x + (1/2)^j) :=
    iInf_congr fun c => int_congr h (fun a y => (a - c.1 - c.2*y)^2) (lo_nonneg j hx.1)
      (le_add_of_nonneg_right (by positivity)) (hi_le j hx.2)
  rw [h1, toll, toll, rel, rel, cnt_congr h hx]

theorem falseSum_congr (h : EqOn f g (Ioc 0 1)) (hx : x ∈ Ioc (0:ℝ) 1) :
    falseSum f m x = falseSum g m x := by
  refine tsum_congr fun j => ?_
  rw [rel, rel, cnt_congr h hx]

end Facts
open Facts

/-- **Lemmas 5 and 6, and (F4).** -/
theorem squareCheap : SquareCheap := by
  intro f p V hf hp hV
  have hn := nice_cut hf
  have he := cut_eqOn f
  have hV' := roughLE_congr (sq_eqOn he) hV
  have hu : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  obtain ⟨h1, h2⟩ := squareSlope f hf (hV.graded hp).noGather
  have hs : ∀ᵐ x ∂unitVol, (0 < cut f x → ∃ d, SlopeAt (cut f) x d) ∧
      (cut f x = 0 → SlopeAt (sq (cut f)) x 0) := by
    filter_upwards [h1.at_pos, h2, ae_Ioo] with x a1 a2 hx
    rw [he ⟨hx.1, hx.2.le⟩]
    exact ⟨fun h => ⟨_, slopeAt_congr he hx (a1 h)⟩, fun h => slopeAt_congr (sq_eqOn he) hx (a2 h)⟩
  refine ⟨fun K hK => ?_, ?_, ?_⟩
  · refine (steps_zero hn hV' hp hs hK).congr fun m => lintegral_congr_ae ?_
    exact hu.mono fun x hx => stepSum_congr he hx
  · obtain ⟨Φ, -, hi, hb⟩ := bound hn hV' hp 1
    refine ⟨_, hi, fun m hm => lintegral_mono_ae ?_⟩
    filter_upwards [hb, hu] with x hx hx1
    rw [← falseSum_congr he hx1]
    exact (hx m hm).2
  · obtain ⟨δ, hδ, hi⟩ := moment hn hV' hp
    exact ⟨δ, hδ, hi.congr (hu.mono fun x hx => by simp only [he hx])⟩

end OracleCount.SquareRisk

module

public import RegularSecond.Spline.Main
public import RegularSecond.GapRate.Levels
public import RegularSecond.Select.Poly

/-! # Polynomial probability of finding the exact hindsight count

Both spline rules use the same separation result. The knot count need
only satisfy the two bounds in `Resolution`. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v : ℝ → ℝ} {C c q : ℝ} {n : ℕ}

private theorem of_div {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ P n X} ≤ ENNReal.ofReal (C / n)) :
    PolyLikely f P := by
  apply poly_of_power (L := C) one_pos
  simpa only [rpow_neg_one,div_eq_mul_inv] using h

theorem inside_rate (hf : UnitH1 f f') : PolyLikely f fun _ X => Inside X := by
  refine ⟨1,one_pos,.of_forall fun n => ?_⟩
  have h : ∀ᵐ X ∂sampleLaw f n, Inside X := hf.ae_mem n
  rw [ae_iff] at h
  exact h.le.trans bot_le

theorem fine_rate (hf : UnitDensity f f') (r : Resolution) :
    PolyLikely f fun _ X => Fine f r X := by
  obtain ⟨v,C,h,hp⟩ := hf.slopeData
  have p : PolyLikely f fun n X => dnorm f (r.count n) (gc (r.count n) X) ≤
      (n:ℝ) ^ (-(1/8)+1/200:ℝ) := by
    refine poly_of_power (L := 48*C*r.lo⁻¹+96*r.hi^3) (α := r.p-1/4+1/100)
      (by linarith [r.lower]) ?_
    rw [show -(r.p - 1/4 + 1/100) = 1/4 - 1/100 - r.p by ring]
    exact dnorm_rate hf.toUnitH1 h hp r
  obtain ⟨K,_,hK⟩ := rho_max_tail_of_resolution hf r
  have p' : PolyLikely f fun n X => Inside X → ∀ m ∈ menu n,
      |rho f m (err f (r.count n) X) X| ≤ (n:ℝ)^(-(5/6+1/100):ℝ) := by
    refine poly_of_power (L := K) (by norm_num : (0:ℝ) < 7/100) ?_
    filter_upwards [hK] with n hn
    simpa using hn 1 le_rfl
  exact (p.and (p'.and (inside_rate hf.toUnitH1))).mono
    (.of_forall fun _ _ hx => ⟨hx.1,hx.2.1 hx.2.2⟩)

open Noise in
private theorem menu_rate (hf : UnitH1 f f') :
    PolyLikely f fun n X =>
      (∀ m ∈ menu n, |quadPart 0 lossWeights f m X| ≤ 1/240 * smoothRisk f' n m) ∧
      ∀ m, CloseTo f' n m → |quadPart 0 lossWeights f m X| ≤
        bestCount f' n ^ (1/2+1/100:ℝ) / n := by
  obtain ⟨K,hK,h⟩ := menu_union hf lossWeights_zero 0
  refine of_div (C := K) ?_
  filter_upwards [h,menu_facts,log_pow_le 11 ((240*K)^2) (p := 1/3) (by norm_num),
    Noise.near_menu hf,log_le_best hf 5 (2*K) (by norm_num : (0:ℝ) < 1/100),
    (best_tendsto hf).eventually_gt_atTop 0,eventually_ge_atTop 1]
    with n ht ⟨hl,hm⟩ h1 h2 h3 hb hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < log (n:ℝ) := by linarith
  refine (measure_mono fun X hX => ?_).trans ht
  by_contra he
  simp only [mem_ofPred_eq,not_exists,not_and,not_lt,form,zero_mul,add_zero] at he
  apply hX
  constructor
  · intro m hme
    have hm0 : (0:ℝ) < m := by exact_mod_cast (hm m hme).1
    have h4 := hme.1
    rw [div_le_iff₀ hL] at h4
    have h5 : 240*K * log n ^ 5 ≤ √m := by
      refine le_sqrt_of_sq_le (le_of_mul_le_mul_right ?_ hL)
      calc _ = (240*K) ^ 2 * log n ^ 11 := by ring
           _ ≤ _ := h1.trans h4
    refine (he m (mem_menuF.mpr ⟨hm m hme,hme⟩)).trans ?_
    calc
      _ = 1/240 * (240*K * log n ^ 5) * √m / n := by ring
      _ ≤ 1/240 * √m * √m / n := by gcongr
      _ = 1/240 * (m / (n:ℝ)) := by rw [mul_assoc,mul_self_sqrt hm0.le]; ring
      _ ≤ _ := by
        unfold smoothRisk
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (div_nonneg hf.nonuniform.le (by positivity))) (by norm_num)
  · intro m hme
    refine (he m (h2 m hme)).trans ?_
    have h4 : √(m:ℝ) ≤ 2 * √(bestCount f' n) := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)],
        ← sqrt_mul (by norm_num)]
      exact sqrt_le_sqrt (by linarith [(abs_le.mp hme).2])
    calc _ ≤ K * log n ^ 5 * (2 * √(bestCount f' n) / n) := by gcongr
         _ = √(bestCount f' n) * (2 * K * log n ^ 5) / n := by ring
         _ ≤ √(bestCount f' n) * bestCount f' n ^ (1/100:ℝ) / n := by gcongr
         _ = _ := by rw [rpow_add hb,sqrt_eq_rpow]

private theorem gap_rate (hf : UnitH1 f f') (hq : 0 < q) (hq1 : q ≤ 1/200) :
    PolyLikely f fun n X => ¬ ∃ m k, Gap.Second f (4 * slack q n) X m k := by
  obtain ⟨C,hC,h⟩ := Gap.second_rate_of_lt hf (p := q/2) (by linarith)
  let a := (√((slopeEnergy f' / 6) ^ (1/3 : ℝ)))⁻¹
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have ha : 0 < a := by unfold a; positivity
  apply poly_of_power (L := 2*C) (half_pos hq)
  filter_upwards [h,Noise.log_pow_le 1 (4*a) (half_pos hq),Noise.log_ge 1,
    eventually_ge_atTop 1] with n hn he hl h1
  have hn' : (0:ℝ) < n := by exact_mod_cast h1
  have hl' : 0 < log (n:ℝ) := by linarith
  have hsq : √(log (n:ℝ)) ≤ log n :=
    Real.sqrt_le_iff.mpr ⟨hl'.le,by nlinarith⟩
  rw [pow_one] at he
  have hq' : 4*a * √(log (n:ℝ)) ≤ (n:ℝ)^(q/2) :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans he
  have small : 4 * slack q n ≤ (n:ℝ)^(-(q/2)) * Gap.gapScale f' n := by
    unfold slack Gap.gapScale
    rw [show -(5/6+q) = -(5/6) + (-(q/2) + -(q/2)) by ring,
      rpow_add hn',rpow_add hn',five_sixths hA h1]
    change 4 * (a * (_ / _) * _) ≤ _
    have he' : 4*a ≤ (n:ℝ)^(q/2) / √(log n) := (le_div_iff₀ (by positivity)).mpr hq'
    calc
      _ = 4*a * (√(bestCount f' n) / n * ((n:ℝ)^(-(q/2)) * (n:ℝ)^(-(q/2)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he' (by positivity)
      _ = _ := by rw [rpow_neg hn'.le]; field_simp
  simp only [not_not]
  refine (measure_mono ?_).trans ((hn ((n:ℝ)^(-(q/2))) (by positivity)).trans_eq ?_)
  · rintro X ⟨m,k,hm,hk,hne,hmn,hloss⟩
    exact ⟨m,k,hm,hk,hne,hmn,hloss.trans (add_le_add le_rfl small)⟩
  · congr 1; ring

theorem good_rate (hf : UnitDensity f f') (h : Slope v (slopeEnergy f') C)
    (r : Resolution) (hq : 0 < q) (hq1 : q ≤ 1/200)
    {c₁ B₁ C₁ : ℝ} (hT : ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | ¬ Tame f c₁ B₁ C₁ X} ≤ ENNReal.ofReal (C₁ / n)) :
    PolyLikely f fun _ X => Good f f' v C r q c₁ B₁ C₁ X := by
  obtain ⟨a,ha,hlist⟩ := Gap.list_rate hf
  have hbad : PolyLikely f fun n X => ∀ m ∈ bad f' v C r n,
      -quadPart 0 lossWeights f m X ≤ 96/100 * unitScale f f' n := by
    refine ⟨a,ha,?_⟩
    filter_upwards [hlist,bad_card hf.nonuniform h r] with n hn hc
    exact hn _ (fun _ hm => (mem_bad.mp hm).1) hc
  have hlow : PolyLikely f fun n X => ∃ m : ℕ, 0 < m ∧
      lossAt f m X ≤ floorRisk f' n - (1-1/100)*unitScale f f' n := Gap.low_rate hf
  have ht : PolyLikely f fun _ X => Tame f c₁ B₁ C₁ X := of_div hT
  have hu := hf.toUnitH1
  refine (((((((inside_rate hu).and ht).and (fine_rate hf r)).and hbad).and hlow).and
    (menu_rate hu)).and (gap_rate hu hq hq1)).mono (.of_forall fun _ _ hx => ?_)
  obtain ⟨⟨⟨⟨⟨⟨hi,ht⟩,hf⟩,hb⟩,hl⟩,hs,hn⟩,hg⟩ := hx
  exact ⟨hi,ht,hf,hb,hl,hs,hn,hg⟩

end OracleCount.RegularSecond.Spline

module

public import SharpCount.Regions
public import SharpCount.RegionLoss
public import SharpCount.WindowFlat
public import SharpCount.WindowLoss

/-! # Few up-crossings where the slope is small

Second half of Lemma 4. The intervals are cut into long cells. The constant term is small because
the cells are long, and the loss is small because the sharp risk of the region is small. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T : ℝ}

theorem ups_sub (X : Fin n → ℝ) (B : Bins) : SubCount fun S => (ups X B S : ℝ) where
  empty := by simp [ups]
  mono h := Nat.cast_le.mpr (ups_mono X B h)
  union S R := by exact_mod_cast ups_union X B S R

/-- Sharp risk of a region from the size of the slope there. -/
theorem flat_risk (h : H1Density f) {F : ℝ} (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F)
    {I : Finset (ℝ × ℝ)} (hI : Family I) {a : ℝ × ℝ → ℝ} {c ς δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (ha : ∀ p ∈ I, |a p| ≤ c) (hς : ∑ p ∈ I, ∫ x in p.1..p.2, |deriv f x - a p| ≤ ς) :
    ∫ x in cover I, (f x * |deriv f x|)^(2/3:ℝ) ≤ δ + F/√δ*(c+ς) := by
  have hr : 0 < √δ := Real.sqrt_pos.mpr hδ
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF0 : 0 ≤ F := (h.nonneg 0 h01).trans (hF 0 h01)
  -- a power below one is at most a constant plus a small multiple
  have key {y : ℝ} (hy : 0 ≤ y) : y^(2/3:ℝ) ≤ δ + y/√δ := by
    let z := y^(1/3:ℝ)
    have hz : 0 ≤ z := by positivity
    have e1 : y^(2/3:ℝ) = z^2 := by
      unfold z; rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
    have e2 : y = z^3 := by
      unfold z; rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
    rw [e1]
    by_cases h1 : z ≤ √δ
    · have h2 : z^2 ≤ δ := by
        rw [← Real.sq_sqrt hδ.le]; exact pow_le_pow_left₀ hz h1 2
      exact h2.trans (le_add_of_nonneg_right (by positivity))
    · have h2 : z^2 ≤ y/√δ := by
        rw [le_div_iff₀ hr, e2]
        calc z^2*√δ ≤ z^2*z := mul_le_mul_of_nonneg_left (not_le.mp h1).le (sq_nonneg z)
          _ = z^3 := by ring
      linarith
  have hd : IntegrableOn (fun x => (f x * |deriv f x|)^(2/3:ℝ)) (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    refine (rate_integrable h.dens).congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp only [ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]
  rw [← hI.sum_integral_eq hd]
  have hp (p) (hp : p ∈ I) : (∫ x in p.1..p.2, (f x * |deriv f x|)^(2/3:ℝ)) ≤
      (δ + F/√δ*c)*(p.2-p.1) + F/√δ*∫ x in p.1..p.2, |deriv f x - a p| := by
    obtain ⟨h0, h1, h2⟩ := hI.mem p hp
    have hsub : uIcc p.1 p.2 ⊆ Icc 0 1 := by
      rw [uIcc_of_le h1.le]; exact Icc_subset_Icc h0 h2
    have i1 : IntervalIntegrable (fun x => |deriv f x - a p|) volume p.1 p.2 := by
      have := h.dens.dev_int (a p) p.1 p.2
      refine this.congr fun x hx => ?_
      rw [uIoc_of_le h1.le] at hx
      simp only [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨h0.trans_lt hx.1, hx.2.trans h2⟩)]
    have h3 : (∫ x in p.1..p.2, (f x * |deriv f x|)^(2/3:ℝ)) ≤
        ∫ x in p.1..p.2, ((δ + F/√δ*c) + F/√δ*|deriv f x - a p|) := by
      refine intervalIntegral.integral_mono_on h1.le (hd.mono_set hsub).intervalIntegrable
        (intervalIntegrable_const.add (i1.const_mul _)) fun x hx => ?_
      have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨h0.trans hx.1, hx.2.trans h2⟩
      refine (key (mul_nonneg (h.nonneg x hx1) (abs_nonneg _))).trans ?_
      have h4 : |deriv f x| ≤ c + |deriv f x - a p| := by
        have := abs_add_le (a p) (deriv f x - a p)
        rw [add_sub_cancel] at this
        linarith [ha p hp]
      have h5 : f x * |deriv f x| ≤ F*(c + |deriv f x - a p|) :=
        mul_le_mul (hF x hx1) h4 (abs_nonneg _) hF0
      have h6 := div_le_div_of_nonneg_right h5 hr.le
      have h7 : F*(c + |deriv f x - a p|)/√δ = F/√δ*c + F/√δ*|deriv f x - a p| := by ring
      linarith
    rwa [intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      mul_comm (p.2-p.1)] at h3
  refine (Finset.sum_le_sum hp).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hI.sum_length (by positivity : 0 ≤ δ + F/√δ*c)
  have h2 := mul_le_mul_of_nonneg_left hς (by positivity : 0 ≤ F/√δ)
  linarith

/-- **Flat region.** The up-crossings and the tube mass are small on every finite union of intervals
where f is at least lo and the sharp risk is at most κ. The constants depend on lo and ε only. -/
theorem flat_region {lo ε : ℝ} (hlo : 0 < lo) (hε : 0 < ε) : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ f : ℝ → ℝ, H1Density f → ∀ s : Finset (ℝ × ℝ), Family s → (∀ x ∈ cover s, lo ≤ f x) →
    (∫ x in cover s, (f x * |deriv f x|)^(2/3:ℝ)) ≤ κ →
    ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (sampleLaw f n) ∧
      (∫ X, V X ∂sampleLaw f n) ≤ ε*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
        (ups X B (cover s):ℝ) ≤ V X + C*e*(n:ℝ)^(2/3:ℝ) ∧
        ∀ a, 1/(n:ℝ)^(1/3:ℝ) ≤ a → (n:ℝ)^(1/3:ℝ) * ∑ p ∈ s, histTube a f X B p.1 p.2 ≤
          V X + C*e*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨C₀, hC₀, hwin⟩ := flat_window
  let β := (2*C₀/ε)^2 + 1
  have hβ : 1 ≤ β := le_add_of_nonneg_left (sq_nonneg _)
  have hβ0 : 0 < β := by linarith
  have hr : 0 < √β := Real.sqrt_pos.mpr hβ0
  have hrβ : C₀/√β ≤ ε/2 := by
    have h1 : 2*C₀/ε ≤ √β := Real.le_sqrt_of_sq_le (by unfold β; linarith)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ hr]; linarith
  let L := C₀*√β/lo
  have hL : 0 < L := by positivity
  have hsC := sharpC_nonneg
  refine ⟨ε/(4*L*(sharpC+1)), L, by positivity, hL, fun f h s hs hf hκ => ?_⟩
  have hD := h.dens
  have hc1 : cover s ⊆ Icc 0 1 := hs.sub
  have hmem {p : ℝ × ℝ} (hp : p ∈ s) {x : ℝ} (hx : x ∈ Icc p.1 p.2) : x ∈ cover s :=
    mem_cover.mpr ⟨p, hp, hx⟩
  have hf' (p) (hp : p ∈ s) : ∀ x ∈ Icc p.1 p.2, lo ≤ ext f x := fun x hx => by
    rw [ext_eq (hc1 (hmem hp hx))]; exact hf x (hmem hp hx)
  let t₀ (p : ℝ × ℝ) := prim (ext f) p.1
  let t₁ (p : ℝ × ℝ) := prim (ext f) p.2
  have ht (p) (hp : p ∈ s) : 0 ≤ t₀ p ∧ t₀ p < t₁ p ∧ t₁ p ≤ 1 := by
    obtain ⟨h0, h1, h2⟩ := hs.mem p hp
    exact ⟨prim_zero.symm.trans_le (hD.mono h0),
      hD.prim_lt h1 (.inl (hlo.trans_le (hf' p hp _ (left_mem_Icc.mpr h1.le)))),
      (hD.mono h2).trans_eq hD.prim_one⟩
  have htsum : ∑ p ∈ s, (t₁ p - t₀ p) ≤ 1 := by
    have hi : IntegrableOn (ext f) (Icc 0 1) := hD.cont.integrableOn_Icc
    have h1 : ∑ p ∈ s, (t₁ p - t₀ p) = ∫ x in cover s, ext f x := by
      rw [← hs.sum_integral_eq hi]
      exact Finset.sum_congr rfl fun p _ => prim_sub hD.cont _ _
    have h2 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h2
    rw [h1, ← h2]
    exact setIntegral_mono_set hi (ae_of_all _ hD.nonneg) (ae_of_all _ fun x hx => hc1 hx)
  have hrisk : L*(sharpC*(∫ x in cover s, (f x * |deriv f x|)^(2/3:ℝ)) + ε/(4*L)) ≤ ε/2 := by
    have h1 : sharpC*(ε/(4*L*(sharpC+1))) ≤ ε/(4*L) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hε hL]
    calc _ ≤ L*(sharpC*(ε/(4*L*(sharpC+1))) + ε/(4*L)) := by gcongr
      _ ≤ L*(ε/(4*L) + ε/(4*L)) := by gcongr
      _ = _ := by field_simp; ring
  filter_upwards [region_loss_closed h (cover_closed s) hc1 (by positivity : 0 < ε/(4*L)),
    cbrt_tendsto.eventually_ge_atTop 2, cbrt_tendsto.eventually_ge_atTop (2*β),
    s.eventually_all.mpr fun p hp =>
      cbrt_tendsto.eventually_ge_atTop (β/(t₁ p - t₀ p)), eventually_gt_atTop 0]
    with n ⟨R, hR0, hRi, hRe, hRb⟩ hT2 hTβ hTp hn
  have hn3 : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  have hn2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  have htube (a : ℝ) (X : Fin n → ℝ) (B : Bins) (p) (hp : p ∈ s) :
      histTube a (ext f) X B p.1 p.2 = histTube a f X B p.1 p.2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (hs.mem p hp).2.1.le] at hx
    simp only [ext_eq (hc1 (hmem hp hx))]
  rw [hn2]
  generalize hTdef : (n:ℝ)^(1/3:ℝ) = T at *
  have hT : 0 < T := by linarith
  have hex (p) (hp : p ∈ s) := hwin _ _ hD n T hT2 hn3 (t₀ p) (t₁ p) β (ht p hp).1
    (ht p hp).2.2 hβ (by linarith) (by
      have := hTp p hp
      rwa [div_le_iff₀' (sub_pos.mpr (ht p hp).2.1)] at this)
  choose! V hV0 hVi hVe hVb using hex
  rw [h.law_ext] at hVi hVe hVb
  have hSi := integrable_finsetSum s fun p hp => hVi p hp
  refine ⟨fun X => ∑ p ∈ s, V p X + L*T*R X, fun X => add_nonneg
    (Finset.sum_nonneg fun p hp => hV0 p hp X) (mul_nonneg (by positivity) (hR0 X)),
    hSi.add (hRi.const_mul _), ?_, ?_⟩
  · rw [integral_add hSi (hRi.const_mul _), integral_const_mul,
      integral_finsetSum _ fun p hp => hVi p hp]
    have e1 : ∑ p ∈ s, ∫ X, V p X ∂sampleLaw f n ≤ ε/2*T^2 := by
      refine (Finset.sum_le_sum fun p hp => hVe p hp).trans ?_
      have e : ∀ p, C₀*T^2*(t₁ p - t₀ p)/√β = C₀/√β*T^2*(t₁ p - t₀ p) := fun p => by ring
      simp_rw [e, ← Finset.mul_sum]
      calc _ ≤ C₀/√β*T^2*1 := by gcongr
        _ ≤ ε/2*T^2*1 := by gcongr
        _ = _ := mul_one _
    have e2 : L*T*(∫ X, R X ∂sampleLaw f n) ≤ ε/2*T^2 := by
      calc _ ≤ L*T*(T*(sharpC*(∫ x in cover s, (f x * |deriv f x|)^(2/3:ℝ)) + ε/(4*L))) := by
            gcongr
        _ = L*(sharpC*(∫ x in cover s, (f x * |deriv f x|)^(2/3:ℝ)) + ε/(4*L))*T^2 := by ring
        _ ≤ _ := by gcongr
    linarith
  · have hne : ∀ᵐ X ∂sampleLaw f n, ∀ p ∈ s, ∀ i, prim (ext f) (X i) ≠ t₀ p := by
      have h1 := s.eventually_all.mpr fun p (_ : p ∈ s) => time_ne hD n (t₀ p)
      rwa [h.law_ext] at h1
    filter_upwards [s.eventually_all.mpr hVb, hRb, hne] with X h1 h2 h3 B e hB
    let E (p : ℝ × ℝ) := (n:ℝ)*(∫ z in p.1..p.2, (histogram X B z - ext f z)^2)/lo
    have hE (p) (hp : p ∈ s) : HasEnergyOn (timeCurve (ext f) X B T) (t₀ p) (t₁ p) (E p) :=
      loss_energy hD hB.1 hT hn3 (hs.mem p hp).1 (hs.mem p hp).2.1 (hs.mem p hp).2.2 hlo
        (hf' p hp)
    have hEs : ∑ p ∈ s, E p ≤ (R X + e*T)/lo := by
      have hi : IntegrableOn (fun x => (histogram X B x - ext f x)^2) (Icc 0 1) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact (hist_err_int hD.cont X hB.1 le_rfl zero_le_one le_rfl).1
      unfold E
      rw [← Finset.sum_div, ← Finset.mul_sum, hs.sum_integral_eq hi]
      refine div_le_div_of_nonneg_right ?_ hlo.le
      have h4 : (∫ x in cover s, (histogram X B x - ext f x)^2) =
          ∫ x in cover s, (histogram X B x - f x)^2 :=
        setIntegral_congr_fun (cover_closed s).measurableSet fun x hx => by
          simp only [ext_eq (hc1 hx)]
      rw [h4]
      exact h2 B e hB
    have hfin {u : ℝ × ℝ → ℝ} (hu : ∀ p ∈ s, u p ≤ V p X + C₀*T*√β*E p) :
        ∑ p ∈ s, u p ≤ ∑ p ∈ s, V p X + L*T*R X + L*e*T^2 := by
      refine (Finset.sum_le_sum hu).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hEs (by positivity)).trans_eq ?_)
      unfold L; ring
    constructor
    · refine ((ups_sub X B).biUnion s fun p => Icc p.1 p.2).trans (hfin fun p hp => ?_)
      refine le_trans ?_ (h1 p hp B hB.1 _ (hE p hp)).1
      refine Nat.cast_le.mpr (ups_le_of_imp fun i hi => ?_)
      exact ⟨(hD.mono hi.1).lt_of_ne (h3 p hp i).symm, hD.mono hi.2⟩
    · intro a ha
      have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
      rw [Finset.mul_sum]
      refine hfin fun p hp => ?_
      obtain ⟨p0, p1, p2⟩ := hs.mem p hp
      refine le_trans ?_ ((h1 p hp B hB.1 _ (hE p hp)).2 a ha)
      rw [← htube a X B p hp, histTube_eq hT hn3]
      exact tube_integral_le hD ha0 T X B p0 p1.le p2 le_rfl le_rfl

end OracleCount.SharpCount

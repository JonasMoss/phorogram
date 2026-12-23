module

public import SharpCount.ThinFlat

/-! # Small moving sets have few up-crossings

`few_moving`: let Z be a union of at most ς n^{1/3} intervals with total measure at most ς. Then,
with large probability, every partition with loss at most Λ n^{1/3}/n has at most ε n^{2/3}
up-crossings in Z. The set Z may depend on n, and ς does not depend on Z. `few_moving_seq` is the
case of sets Z n with o(n^{1/3}) intervals and measure tending to zero. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {T lo r : ℝ}

theorem prim_lower (hf : Continuous f) {u v m : ℝ} (huv : u ≤ v) (hm : ∀ t ∈ Icc u v, m ≤ f t) :
    m*(v-u) ≤ prim f v - prim f u := by
  rw [prim_sub hf]
  have h2 := intervalIntegral.integral_mono_on (μ := volume) huv
    (intervalIntegrable_const (c := m)) (hf.intervalIntegrable u v) hm
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2

/-- A small distance in time is a small distance in space, next to a point where f is large. -/
theorem time_dist (hD : Dens f g) (hlo : 0 < lo) (hr : 0 < r) (hT : 0 < T)
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| ≤ r → f y - lo/2 ≤ f x)
    (hTr : 1/T < lo/2*r) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hfy : lo ≤ f y)
    (hxy : |prim f x - prim f y| ≤ 1/T) : |x-y| ≤ 2/(lo*T) := by
  let d := min |x-y| r
  have hd0 : 0 ≤ d := le_min (abs_nonneg _) hr.le
  have key : lo/2*d ≤ |prim f x - prim f y| := by
    rcases le_total x y with h | h
    · have e : |x-y| = y-x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      have h1 : d ≤ y-x := (min_le_left _ _).trans_eq e
      have h2 := prim_lower hD.cont (m := lo/2) (show y-d ≤ y by linarith) fun t ht => by
        have h3 := hc t ⟨by linarith [ht.1, hx.1], ht.2.trans hy.2⟩ y hy (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          linarith [ht.1, min_le_right |x-y| r])
        linarith
      have h3 := hD.mono (show x ≤ y-d by linarith)
      rw [sub_sub_cancel] at h2
      rw [abs_sub_comm]
      exact h2.trans (le_trans (by linarith) (le_abs_self _))
    · have e : |x-y| = x-y := abs_of_nonneg (sub_nonneg.mpr h)
      have h1 : d ≤ x-y := (min_le_left _ _).trans_eq e
      have h2 := prim_lower hD.cont (m := lo/2) (show y ≤ y+d by linarith) fun t ht => by
        have h3 := hc t ⟨hy.1.trans ht.1, by linarith [ht.2, hx.2]⟩ y hy (by
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, min_le_right |x-y| r])
        linarith
      have h3 := hD.mono (show y+d ≤ x by linarith)
      rw [add_sub_cancel_left] at h2
      exact h2.trans (le_trans (by linarith) (le_abs_self _))
  have h1 := key.trans hxy
  rcases le_total |x-y| r with h | h
  · have e : d = |x-y| := min_eq_left h
    rw [e] at h1
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hT] at h1
    linarith
  · have e : d = r := min_eq_right h
    rw [e] at h1
    linarith

/-- The neighbourhood in time of a union of intervals: its part where f is positive has little
more than the measure of the union. -/
theorem moving_near (hD : Dens f g) (hlo : 0 < lo) (hr : 0 < r) (hT : 0 < T)
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| ≤ r → f y - lo/2 ≤ f x)
    (hTr : 1/T < lo/2*r) {N : Set ℝ} (hN : volume N ≠ ⊤)
    (hlow : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x → x ∉ N → lo ≤ f x) (Z : Finset (ℝ × ℝ)) :
    volume.real (Ioc 0 1 ∩ Pos f (nearSet f (cover Z)ᶜ (1/T))) ≤
      volume.real N + volume.real (cover Z ∩ Icc 0 1) + Z.card*(4/(lo*T)) := by
  classical
  let t := 2/(lo*T)
  have ht : 0 < t := by positivity
  let E := ⋃ q ∈ Z, (Icc (q.1-t) q.1 ∪ Icc q.2 (q.2+t))
  have hE : volume.real E ≤ Z.card*(4/(lo*T)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 4/(lo*T))
      fun q _ => ?_).trans_eq (by simp))
    refine (measureReal_union_le _ _).trans (le_of_eq ?_)
    rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
    simp only [t]; ring
  have hEf : volume E ≠ ⊤ := (measure_biUnion_lt_top (Finset.finite_toSet _) fun q _ =>
    (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top)).ne
  have hZf : volume (cover Z ∩ Icc 0 1) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right (by simp)
  have hsub : Ioc 0 1 ∩ Pos f (nearSet f (cover Z)ᶜ (1/T)) ⊆ (N ∪ (cover Z ∩ Icc 0 1)) ∪ E := by
    rintro y ⟨-, ⟨hy1, hy2⟩, hy0⟩
    by_cases hyN : y ∈ N
    · exact .inl (.inl hyN)
    rw [compl_compl] at hy2
    have hcl : closure (cover Z ∩ Ioo 0 1) ⊆ cover Z ∩ Icc 0 1 := closure_minimal
      (inter_subset_inter_right _ Ioo_subset_Icc_self) ((cover_closed Z).inter isClosed_Icc)
    have hC : IsCompact (prim f '' closure (cover Z ∩ Ioo 0 1)) :=
      (isCompact_Icc.of_isClosed_subset isClosed_closure
        (hcl.trans inter_subset_right)).image (prim_cont hD.cont)
    rw [mem_preimage, hC.cthickening_eq_biUnion_closedBall (by positivity)] at hy2
    obtain ⟨_, ⟨x, hx, rfl⟩, h1⟩ := mem_iUnion₂.mp hy2
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] at h1
    obtain ⟨hxZ, hx1⟩ := hcl hx
    have h2 := time_dist hD hlo hr hT hc hTr hx1 hy1 (hlow y hy1 hy0 hyN) h1
    obtain ⟨q, hq, hxq⟩ := mem_cover.mp hxZ
    rw [abs_le] at h2
    by_cases h3 : y ∈ Icc q.1 q.2
    · exact .inl (.inr ⟨mem_cover.mpr ⟨q, hq, h3⟩, hy1⟩)
    · refine .inr (mem_iUnion₂.mpr ⟨q, hq, ?_⟩)
      rcases lt_or_ge y q.1 with h4 | h4
      · exact .inl ⟨by linarith [hxq.1, h2.2], h4.le⟩
      · have h5 : q.2 < y := not_le.mp fun h5 => h3 ⟨h4, h5⟩
        exact .inr ⟨h5.le, by linarith [hxq.2, h2.1]⟩
  refine (measureReal_mono hsub (measure_union_ne_top (measure_union_ne_top hN hZf) hEf)).trans ?_
  refine (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) hE)

/-- **Small moving sets** (Lemma 10, part 1). The fraction ς does not depend on the set Z, and n is
large depending on f, Λ, ε and δ only. -/
theorem few_moving (h : H1Density f) {Λ ε δ : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ ς : ℝ, 0 < ς ∧ ∀ᶠ n : ℕ in atTop, ∀ Z : Finset (ℝ × ℝ), (Z.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
      volume.real (cover Z ∩ Icc 0 1) ≤ ς →
      ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (sampleLaw f n).real Eᶜ ≤ δ ∧
        ∀ X ∈ E, ∀ B, FreePartition B → n*histLoss f X B ≤ Λ*(n:ℝ)^(1/3:ℝ) →
          (ups X B (cover Z) : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  have hD := h.dens
  obtain ⟨C, hC, hmaj⟩ := thin_majorant
  obtain ⟨F, hF⟩ := density_bound h
  have hF0 : 0 ≤ F := (hD.nonneg 0).trans (hF 0)
  let A := min 1 (ε/(48*(Λ+1)))
  have hA : 0 < A := lt_min one_pos (by positivity)
  have hA1 : A ≤ 1 := min_le_left _ _
  have hAε : 24*A*Λ ≤ ε/2 := by
    have h1 : A ≤ ε/(48*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  let TV := ∫ x in (0:ℝ)..1, |(Ioc (0:ℝ) 1).indicator (deriv f) x|
  have hTV : 0 ≤ TV := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
  let D := C/A^3
  have hD0 : 0 < D := by positivity
  let κ := ε*δ
  have hκ : 0 < κ := mul_pos hε hδ
  let θ := κ/(4*D*(F+1))
  have hθ : 0 < θ := by positivity
  have hθD : D*((F+1)*θ) = κ/4 := by simp only [θ]; field_simp
  -- the points where f is positive and small
  obtain ⟨s, lo, hlo, -, -, hs, hsθ⟩ := exists_thin_cover h (half_pos hθ)
  let N := posSet f \ cover s
  have hN : volume N ≠ ⊤ :=
    measure_ne_top_of_subset (sdiff_subset.trans (sep_subset _ _)) (by simp)
  have hlow : ∀ x ∈ Icc (0:ℝ) 1, 0 < ext f x → x ∉ N → lo ≤ ext f x := by
    intro x hx h0 hxN
    rw [ext_eq hx] at h0 ⊢
    by_contra h1
    exact hxN ⟨⟨hx, h0⟩, fun h2 => h1 (hs x h2)⟩
  -- f does not change much at a small distance
  obtain ⟨r, hr, hrc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hD.cont.continuousOn (s := Icc (0:ℝ) 1)))
    (lo/2) (by positivity)
  have hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| ≤ r → ext f y - lo/2 ≤ ext f x := by
    intro x hx y hy hxy
    have := hrc x hx y hy (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_le] at this
    linarith [this.1]
  let ς := θ/(2*(1+4/lo))
  have hς : 0 < ς := by positivity
  have hςθ : ς*(1+4/lo) = θ/2 := by simp only [ς]; field_simp
  refine ⟨ς, hς, ?_⟩
  filter_upwards [cbrt_tendsto.eventually_ge_atTop 2,
    cbrt_tendsto.eventually_gt_atTop (1/(lo/2*r)),
    cbrt_tendsto.eventually_ge_atTop ((4*D*(TV+1)/κ)^4)] with n hT2 hTr hTe Z hZ hZv
  obtain ⟨hn3, hn2⟩ := cbrt_facts n
  rw [hn2]
  generalize (n:ℝ)^(1/3:ℝ) = T at *
  have hT : 0 < T := by linarith
  have hTr' : 1/T < lo/2*r := (one_div_lt hT (by positivity)).mpr hTr
  have := h.prob
  let W := nearSet (ext f) (cover Z)ᶜ (1/T)
  have hW : IsClosed W := nearSet_closed hD _ _
  let v := volume.real (Ioc 0 1 ∩ Pos (ext f) W)
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hv : v ≤ θ := by
    refine (moving_near hD hlo hr hT hc hTr' hN hlow Z).trans ?_
    have h1 : Z.card*(4/(lo*T)) ≤ ς*(4/lo) := by
      calc _ ≤ ς*T*(4/(lo*T)) := by gcongr
        _ = _ := by field_simp
    linarith
  have hmass : (∫ x in Ioc 0 1 ∩ W, ext f x) ≤ F*v := by
    rw [integral_pos_part hD.nonneg hW.measurableSet fun x hx => hx]
    have h1 : (∫ x in Ioc 0 1 ∩ Pos (ext f) W, ext f x) ≤
        ∫ _ in Ioc 0 1 ∩ Pos (ext f) W, F := by
      refine setIntegral_mono (((hD.cont.intervalIntegrable 0 1).1).mono_set inter_subset_left)
        (integrableOn_const (measure_ne_top_of_subset inter_subset_left (by simp))) fun x => hF x
    refine h1.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hnear : SharpCount.Near (ext f) T (cover Z) W := by
    have := nearSet_near (f := ext f) (K := (cover Z)ᶜ) (T := T) le_rfl
    rwa [compl_compl] at this
  obtain ⟨V, hV0, hVi, hVe, hVb⟩ := hmaj _ _ hD n T hT2 hn3 A hA hA1 (cover Z) W hW.measurableSet
    hnear
  rw [h.law_ext] at hVi hVe hVb
  refine event_of_mean (M := ε/2*T^2) hV0 hVi hVe (by positivity) ?_ ?_
  · -- the fourth root of T beats the constant
    let q := √(√T)
    have hq0 : 0 < q := by positivity
    have hq2 : q^2 = √T := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hq4 : q^4 = T := by
      rw [show q^4 = (q^2)^2 by ring, hq2, Real.sq_sqrt hT.le]
    have hq : 4*D*(TV+1) ≤ κ*q := by
      have h1 : 4*D*(TV+1)/κ ≤ q := by
        rw [← hq4] at hTe
        exact le_of_pow_le_pow_left₀ (by norm_num) hq0.le hTe
      rwa [div_le_iff₀' hκ] at h1
    have e1 : D*(T*√T*q*(TV+1)) ≤ κ/4*T^2 := by
      have h1 : T^2 = T*√T*q*q := by
        rw [← hq2]; nth_rw 1 [show T^2 = T*T by ring]; nth_rw 2 [← hq4]; ring
      calc _ = T*√T*q*(4*D*(TV+1))/4 := by ring
        _ ≤ T*√T*q*(κ*q)/4 := by gcongr
        _ = _ := by rw [h1]; ring
    have e2 : D*(T^2*((∫ x in Ioc 0 1 ∩ W, ext f x) + v)) ≤ κ/4*T^2 := by
      calc _ ≤ D*(T^2*(F*v + v)) := by gcongr
        _ = D*((F+1)*v)*T^2 := by ring
        _ ≤ D*((F+1)*θ)*T^2 := by gcongr
        _ = _ := by rw [hθD]
    change D*(T^2*((∫ x in Ioc 0 1 ∩ W, ext f x) + v) + T*√T*q*(TV+1)) ≤ δ*(ε/2*T^2)
    have e3 : δ*(ε/2*T^2) = κ/4*T^2 + κ/4*T^2 := by simp only [κ]; ring
    rw [e3, mul_add]
    linarith
  · filter_upwards [hVb] with X hX hXV B hB hL
    have h1 := hX B hB
    have h2 : (∫ x in Ioc 0 1 ∩ W, (histogram X B x - ext f x)^2) ≤ histLoss f X B := by
      rw [← histLoss_ext, histLoss, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl).1
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hx => hx.1)
    have h3 : n*(∫ x in Ioc 0 1 ∩ W, (histogram X B x - ext f x)^2) ≤ Λ*T :=
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)).trans hL
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 24*A*T)
    have h5 : 24*A*T*(Λ*T) ≤ ε/2*T^2 := by
      calc _ = 24*A*Λ*T^2 := by ring
        _ ≤ _ := by gcongr
    linarith

/-- **Small moving sets**, for a sequence of sets with o(n^{1/3}) intervals. -/
theorem few_moving_seq (h : H1Density f) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε)
    {Z : ℕ → Finset (ℝ × ℝ)}
    (hZ : Tendsto (fun n => ((Z n).card:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hZv : Tendsto (fun n => volume.real (cover (Z n) ∩ Icc 0 1)) atTop (𝓝 0)) :
    WHP f fun n X => ∀ B, FreePartition B → n*histLoss f X B ≤ Λ*(n:ℝ)^(1/3:ℝ) →
      (ups X B (cover (Z n)) : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  intro δ hδ
  obtain ⟨ς, hς, h1⟩ := few_moving h hΛ hε hδ
  filter_upwards [h1, hZ.eventually_le_const hς, hZv.eventually_le_const hς,
    eventually_gt_atTop 0] with n h2 h3 h4 hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  exact h2 (Z n) ((div_le_iff₀ hT).mp h3) h4

end OracleCount.AlmostSure

module

public import CountClt.LimitTube
public import SharpCount.SampleSmall
import Mathlib.Tactic

/-! # Up-crossings of a window in a small set

`window_small`: few up-crossings of a window with L local units lie in a finite union of intervals
that fills a small part of the window. This holds for all histograms with bounded loss at once. The
union is chosen after n. It is the version for a window of `sample_small`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open GeneralPilot SharpRisk SharpCount OracleCount.AlmostSure OracleCount.CLT

/-- `window_cells` with a property of its own for each cell. -/
theorem window_cells_each : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Good : ℕ → ℝ → Finset ℝ → Prop) (ε₀ ν : ℝ),
    0 ≤ ν → ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 →
    ∀ (t₀ h : ℝ) (M : ℕ), 0 ≤ t₀ → 0 < h → h ≤ 1/2 → t₀+M*h ≤ 1 → 1 ≤ (n:ℝ)*h →
    1/√((n:ℝ)*h) < ε₀ → (∀ j < M, Likely (Good j) ε₀ ν) → ∀ A s : ℝ, 1 ≤ A → 0 < s →
    ∃ Bad : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Bad ≤ C*M*(ν + 1/(A^2*s)) ∧
      ∀ X ∉ Bad, Reg f X ∧ (∀ i, 0 < f (X i)) ∧ ∀ B, FreePartition B → ∀ E : ℝ,
        HasEnergyOn (timeCurve f X B T) t₀ (t₀+M*h) E → ∀ a, 1/T ≤ a → ∀ Z : Set ℝ → ℝ,
        (∀ p q r, p ≤ q → q ≤ r → Z (Ioc p r) ≤ Z (Ioc p q) + Z (Ioc q r)) →
        (∀ S, Z S ≤ max (upsTime f X B S) (tubeTime a T f X B S)) → ∀ δ : ℝ, 0 ≤ δ →
        (∀ j < M, HasEnergyOn (timeCurve f X B T) (t₀+j*h) (t₀+j*h+h) 1 →
          Good j (1/√((n:ℝ)*h)) (windowJumps (t₀+j*h) h (times f X)) →
          Z (Ioc (t₀+j*h) (t₀+j*h+h)) ≤ √((n:ℝ)*h)*δ) →
        Z (Ioc t₀ (t₀+M*h)) ≤ √((n:ℝ)*h)*(M*δ + C*A*E + s) := by
  obtain ⟨C₁, hC₁, hfail⟩ := cell_failure
  obtain ⟨C₂, hC₂, H⟩ := cell_bounds
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro Good ε₀ ν hν f g hD n T hT hn t₀ h M ht0 hh hh2 ht1 hnh hε hG A s hA hs
  have := hD.prob
  let μ := iidLaw (densLaw f) n
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  have hcell (j : ℕ) (hj : j < M) : 0 ≤ t₀+j*h ∧ t₀+j*h+h ≤ 1 := by
    have h1 : ((j:ℕ):ℝ)+1 ≤ M := by exact_mod_cast hj
    exact ⟨by positivity, by nlinarith⟩
  choose Q V h0 _ _ hV hb using H f g hD n T hT hn h hh hh2 hnh
  have hF (j : ℕ) : ∃ F : Set (Fin n → ℝ), μ.real F ≤ C₁*ν ∧ (j < M → ∀ X ∉ F,
      Good j (1/√((n:ℝ)*h)) (windowJumps (t₀+j*h) h (times f X))) := by
    by_cases hj : j < M
    · obtain ⟨F, -, h2, h3⟩ := hfail (Good j) ε₀ ν (hG j hj) f g hD n (t₀+j*h) h hn0 (hcell j hj).1 hh
        (hcell j hj).2 hh2 hnh hε
      exact ⟨F, h2, fun _ => h3⟩
    · exact ⟨∅, by rw [measureReal_empty]; positivity, fun h => (hj h).elim⟩
  choose F hFp hFg using hF
  let W (X : Fin n → ℝ) := ∑ j ∈ Finset.range M, V (t₀+j*h) X
  have hW0 (X) : 0 ≤ W X := Finset.sum_nonneg fun j _ => (h0 _ X).2
  have hWi : Integrable W μ := integrable_finsetSum _ fun j _ => (hV _).1
  have hWm : (∫ X, W X ∂μ) ≤ M*C₂ := by
    rw [integral_finsetSum _ fun j _ => (hV _).1]
    refine (Finset.sum_le_sum fun j _ => (hV _).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hAs : 0 < A^2*s := by positivity
  let S := {X | A^2*s ≤ W X}
  have hS : μ.real S ≤ M*C₂/(A^2*s) := by
    rw [le_div_iff₀' hAs]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hW0) hWi _).trans hWm
  let Null := {X | ¬(Reg f X ∧ (∀ i, 0 < f (X i)) ∧ ∀ j : ℕ, 0 ≤ t₀+j*h → t₀+j*h+h ≤ 1 →
    ∀ B, FreePartition B → ∀ A E : ℝ, 1 ≤ A →
      HasEnergyOn (timeCurve f X B T) (t₀+j*h) (t₀+j*h+h) E → ∀ a, 1/T ≤ a →
      max (upsTime f X B (Ioc (t₀+j*h) (t₀+j*h+h)))
          (tubeTime a T f X B (Ioc (t₀+j*h) (t₀+j*h+h))) ≤
        √((n:ℝ)*h)*((if E ≤ 1 then Q (t₀+j*h) X else C₂*A*E) + V (t₀+j*h) X/A^2))}
  have hN : μ.real Null = 0 := by
    have h1 : ∀ᵐ X ∂μ, X ∉ Null := by
      filter_upwards [hD.reg n, hD.positive n, ae_all_iff.mpr fun j : ℕ => hb (t₀+j*h)]
        with X h1 h2 h3
      exact not_not.mpr ⟨h1, h2, h3⟩
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr h1, ENNReal.toReal_zero]
  refine ⟨Null ∪ ((⋃ j ∈ Finset.range M, F j) ∪ S), ?_, ?_⟩
  · have h1 := measureReal_union_le (μ := μ) Null ((⋃ j ∈ Finset.range M, F j) ∪ S)
    have h2 := measureReal_union_le (μ := μ) (⋃ j ∈ Finset.range M, F j) S
    have h3 := measureReal_biUnion_finset_le (μ := μ) (Finset.range M) F
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range M) => hFp j
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
    have h5 : (M:ℝ)*(C₁*ν) ≤ M*(max C₁ C₂*ν) := by gcongr; exact le_max_left _ _
    have h6 : (M:ℝ)*C₂/(A^2*s) ≤ M*max C₁ C₂/(A^2*s) := by gcongr; exact le_max_right _ _
    calc _ ≤ (M:ℝ)*(max C₁ C₂*ν) + M*max C₁ C₂/(A^2*s) := by linarith
      _ = _ := by ring
  · intro X hX
    simp only [mem_union, not_or, mem_iUnion, not_exists] at hX
    obtain ⟨x1, x2, x3⟩ := hX
    obtain ⟨hr, hpos, hbd⟩ := not_not.mp x1
    refine ⟨hr, hpos, fun B hB E hE a ha Z hZ hZm δ hδ hZc => ?_⟩
    obtain ⟨e, he1, he2⟩ := energy_cells hh hE
    have hTa : 0 < a := lt_of_lt_of_le (by positivity) ha
    have hC0 : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hC1 : 0 ≤ max C₁ C₂ := by linarith
    have hstep (j) (hj : j ∈ Finset.range M) : Z (Ioc (t₀+j*h) (t₀+j*h+h)) ≤
        √((n:ℝ)*h)*(δ + max C₁ C₂*A*e j + V (t₀+j*h) X/A^2) := by
      have hj' := Finset.mem_range.mp hj
      obtain ⟨c1, c2⟩ := hcell j hj'
      have h1 := he1 j hj'
      have h2 := h1.nonneg
      have h3 := (h0 (t₀+j*h) X).2
      have h4 : 0 ≤ V (t₀+j*h) X/A^2 := by positivity
      have h5 : 0 ≤ max C₁ C₂*A*e j := by positivity
      by_cases h6 : e j ≤ 1
      · refine (hZc j hj' (h1.mono le_rfl le_rfl h6) (hFg j hj' X (x2 j hj))).trans ?_
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      · have h7 := hbd j c1 c2 B hB A (e j) hA h1 a ha
        rw [ite_eq_right h6] at h7
        refine (hZm _).trans (h7.trans ?_)
        have h8 : C₂*A*e j ≤ max C₁ C₂*A*e j := by gcongr
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have hZ0 : Z ∅ ≤ 0 := by
      have h1 := hZm ∅
      rwa [(upsTime_sub f X B).empty, (tubeTime_sub hD hTa T X B).empty, max_self] at h1
    refine (sum_equal_cells hZ0 hh.le hZ t₀ M).trans ((Finset.sum_le_sum hstep).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : W X/A^2 ≤ s := by
      rw [div_le_iff₀ (by positivity)]
      have : ¬ A^2*s ≤ W X := x3
      linarith
    have h2 : max C₁ C₂*A*∑ j ∈ Finset.range M, e j ≤ max C₁ C₂*A*E := by gcongr
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    change _ + _ + W X/A^2 ≤ _
    linarith

/-- **Few up-crossings of a window lie in a small set.** -/
theorem window_small {L Λ ϑ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hϑ : 0 < ϑ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ, WinSeq f g L u v → ∀ᶠ n : ℕ in atTop,
      ∀ s : Finset (ℝ × ℝ), volume.real (pieces s ∩ Icc (u n) (v n)) ≤ δ₀*(v n - u n) →
      ∃ S : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real S ≤ ϑ ∧
        ∀ X ∉ S, ∀ B, FreePartition B → n*sqErr f X B (u n) (v n) ≤ Λ*f (u n) →
          (ups X B (pieces s ∩ Ico (u n) (v n)) : ℝ) ≤ ϑ*√(unitMass f g n (u n)) := by
  obtain ⟨C, hC, H⟩ := window_cells_each
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (max (4*C/ϑ) (√(2*L)*(2+2*C*Λ)/(ϑ/3))))
  simp only [max_le_iff] at hm
  obtain ⟨m1, m2, m3⟩ := hm
  have hm0 : (0:ℝ) < m := by linarith
  rw [div_le_comm₀ (by positivity) hm0] at m2
  replace m3 : √(2*L)*(2+2*C*Λ)/m ≤ ϑ/3 := by
    rwa [div_le_comm₀ (by positivity) hm0] at m3
  obtain ⟨κ, ε₀, hκ, hε₀, hunit⟩ := unit_small.{0} (show 0 < 1/(m:ℝ)^5 by positivity)
    (show 0 < 1/(m:ℝ)^9 by positivity)
  refine ⟨κ/(3*(m:ℝ)^8), by positivity, fun f g h u v hs => ?_⟩
  let N (n : ℕ) := unitMass f g n (u n)
  let I (n : ℕ) := ∫ x in (u n)..(v n), f x
  let K := 1 + 1/ε₀
  have i0 : 0 < 1/ε₀ := by positivity
  have hK1 : 1 ≤ K := by unfold K; linarith
  filter_upwards [hs.large h hL (K^2*m^8) (show (0:ℝ) < 1/2 by norm_num)] with n hn s hsv
  obtain ⟨hn, n1, n2, n3, n4, n5⟩ := hn
  have hD := h.dens.1
  have hlaw := h.dens.2
  have := h.prob
  have hu := hs.mem_left n
  have hv := hs.mem_right n
  have huv := hs.lt n
  have hI : 0 < I n := hs.mass_pos h n
  have hN : 0 < N n := h.unitMass_pos hn hu
  have hfu := h.pos hu
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := root_pos hn
  have hnT : (n:ℝ) = T^3 := root_cube n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let t := I n/m^8
  have ht : 0 < t := by positivity
  have hnt : K^2 ≤ n*t := by
    unfold t; rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; exact n2
  have hKs : K ≤ √(n*t) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ K)]; exact Real.sqrt_le_sqrt hnt
  have hsq : 0 < √(n*t) := by linarith
  have hnt1 : 1 ≤ n*t := (one_le_pow₀ hK1).trans hnt
  have hs0 : 1/√(n*t) < ε₀ := by
    have h1 : 1/ε₀ < K := by unfold K; linarith
    rw [div_lt_iff₀ hε₀] at h1
    rw [div_lt_iff₀ hsq]; nlinarith
  have ht2 : t ≤ 1/2 := (div_le_self hI.le (one_le_pow₀ m1)).trans n3
  have hend : prim (ext f) (u n) + ((m^8:ℕ):ℝ)*t = prim (ext f) (v n) := by
    have h1 : prim (ext f) (v n) - prim (ext f) (u n) = I n :=
      prim_ext_sub h.cont (hs.low n) huv.le (hs.high n)
    have h2 : ((m^8:ℕ):ℝ)*t = I n := by unfold t; push_cast; field_simp
    rw [h2, ← h1]; ring
  have h01 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : prim (ext f) x ∈ Icc (0:ℝ) 1 := by
    rw [← hD.image]; exact mem_image_of_mem _ hx
  have hA : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ m1
  -- the set in time
  have sp : Spot (ext f) (f (u n)/2) (3/2*f (u n)) (u n) (v n) :=
    spot_ext (by positivity) (hs.low n) huv (hs.high n)
      (fun x hx => by linarith [(abs_le.mp (n5 x hx)).1])
      (fun x hx => by linarith [(abs_le.mp (n5 x hx)).2])
  let D := prim (ext f) '' (pieces s ∩ Icc (u n) (v n))
  obtain ⟨hDc, hDf⟩ := image_pieces hD s (u n) (v n)
  have hEm : MeasurableSet (pieces s ∩ Icc (u n) (v n)) :=
    (s.measurableSet_biUnion fun _ _ => measurableSet_Icc).inter measurableSet_Icc
  obtain ⟨hfin, hvol⟩ := image_volume hD sp hEm inter_subset_right
  have hIlow : f (u n)/2*(v n - u n) ≤ I n := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) huv.le
      (f := fun _ => f (u n)/2) (by simp) (h.cont.intervalIntegrable _ _)
      fun x hx => by linarith [(abs_le.mp (n5 x hx)).1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hDt : volume.real D ≤ κ*t := by
    calc volume.real D ≤ 3/2*f (u n)*(κ/(3*(m:ℝ)^8)*(v n - u n)) := hvol.trans (by gcongr)
      _ = κ/(m:ℝ)^8*(f (u n)/2*(v n - u n)) := by field_simp
      _ ≤ κ/(m:ℝ)^8*I n := by gcongr
      _ = _ := by unfold t; ring
  have hcellv (p : ℝ) : volume.real (cellPart D p t ∩ Ico 0 1) ≤ κ := by
    refine le_of_mul_le_mul_right ?_ ht
    rw [cellPart_volume D ht]
    exact (measureReal_mono inter_subset_left hfin).trans hDt
  obtain ⟨S₁, p1, q1⟩ := H
    (fun j => SmallGood (cellPart D (prim (ext f) (u n)+j*t) t) (1/(m:ℝ)^5)) ε₀ (1/(m:ℝ)^9)
    (by positivity) (ext f) _ hD n T hT hnT (prim (ext f) (u n)) t
    (m^8) (h01 hu).1 ht ht2 (by rw [hend]; exact (h01 hv).2) hnt1 hs0
    (fun j _ => fun {Ω} _ {P} _ {ε τ} hm he => hunit hm he _
      (hDc.measurableSet.preimage (by fun_prop)) (cellPart_weight hDf ht _) (hcellv _))
    (m^3) (m^3) hA (by positivity)
  rw [hlaw] at p1
  have hp : C*((m^8:ℕ):ℝ)*(1/(m:ℝ)^9 + 1/(((m:ℝ)^3)^2*(m:ℝ)^3)) ≤ ϑ := by
    calc _ = 4*C/m/2 := by push_cast; field_simp; ring
      _ ≤ _ := by linarith
  let S₀ := {X : Fin n → ℝ | ¬ ∀ i, X i ≠ u n}
  have p0 : (iidLaw (densLaw f) n).real S₀ = 0 := by
    have h1 : ∀ᵐ X ∂iidLaw (densLaw f) n, X ∉ S₀ := by
      rw [← hlaw]
      filter_upwards [ae_ne hD n (u n)] with X h1
      exact not_not.mpr h1
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr h1, ENNReal.toReal_zero]
  refine ⟨S₀ ∪ S₁, ?_, fun X hX B hB hcost => ?_⟩
  · have h1 := measureReal_union_le (μ := iidLaw (densLaw f) n) S₀ S₁
    linarith
  simp only [mem_union, not_or] at hX
  obtain ⟨x0, x1⟩ := hX
  have xu := not_not.mp x0
  obtain ⟨hr, hpos, y1⟩ := q1 X x1
  have hen := window_energy h (hs.low n) huv (hs.high n) hT hnT hB n5 hcost
  rw [← hend] at hen
  have hFu : 0 < ext f (u n) := by rw [ext_eq hu]; exact hfu
  have hFv : 0 < ext f (v n) := by rw [ext_eq hv]; exact h.pos hv
  have hsize := cells_size (N := N n) (by linarith : 0 ≤ C) hΛ hL.le hm0 n1
  have hsize' : √(n*t)*(((m^8:ℕ):ℝ)*(1/(m:ℝ)^5) + C*(m:ℝ)^3*(2*Λ) + (m:ℝ)^3) ≤ ϑ/3*√(N n) := by
    have e : (n:ℝ)*t = n*I n/m^8 := by unfold t; ring
    rw [e]; push_cast
    exact hsize.trans (by gcongr)
  have h1 := y1 B hB _ hen (1/T) le_rfl
    (fun S => ups X B {x | prim (ext f) x ∈ S ∧ prim (ext f) x ∈ D})
    (fun p q r h1 h2 => by
      have h3 : {x | prim (ext f) x ∈ Ioc p r ∧ prim (ext f) x ∈ D} =
          {x | prim (ext f) x ∈ Ioc p q ∧ prim (ext f) x ∈ D} ∪
          {x | prim (ext f) x ∈ Ioc q r ∧ prim (ext f) x ∈ D} := by
        rw [← Ioc_union_Ioc_eq_Ioc h1 h2]
        ext x; simp only [mem_ofPred_eq, mem_union, or_and_right]
      rw [h3]; exact_mod_cast ups_union X B _ _)
    (fun S => (Nat.cast_le.mpr (ups_mono X B (show {x | prim (ext f) x ∈ S ∧ prim (ext f) x ∈ D} ⊆
      prim (ext f) ⁻¹' S from fun x hx => hx.1))).trans (le_max_left _ _))
    (1/(m:ℝ)^5) (by positivity)
    (fun j _ he hG => by
      have h1 := cell_small hD hr hpos hT hnT hB ht hnt1 he hG
      refine le_trans (Nat.cast_le.mpr (ups_mono X B ?_)) h1
      rintro x ⟨h2, h3⟩
      refine ⟨h2, ?_⟩
      change _ + t*((prim (ext f) x-_)/t) ∈ D
      rwa [mul_div_cancel₀ _ ht.ne', add_sub_cancel])
  rw [hend] at h1
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Set.toFinite _)))
    (h1.trans (hsize'.trans ?_))
  · rintro i ⟨h2, h3⟩
    exact ⟨⟨(prim_mem_Ioc hD hFu hFv _).mpr ⟨h2.2.1.lt_of_ne (xu i).symm, h2.2.2.le⟩,
      mem_image_of_mem _ ⟨h2.1, h2.2.1, h2.2.2.le⟩⟩, h3⟩
  · have := Real.sqrt_nonneg (N n)
    change ϑ/3*√(N n) ≤ ϑ*√(N n)
    gcongr; linarith

end OracleCount.VarRough

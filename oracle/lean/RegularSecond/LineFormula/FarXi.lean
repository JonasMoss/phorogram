module

public import RegularSecond.LineFormula.Bill

/-! # The far pieces do not matter

If the bounds for the pieces are summable, then the pieces outside a finite set lower the noise by a
random amount of small mean, for all grids at once. -/

open MeasureTheory Set Real Filter
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula
open Upper

variable {f : ℝ → ℝ} {z : ℤ → ℝ}

/-- **The far pieces**, with small constants δ for the sums of z and of the masses. -/
theorem exists_far (hw : WeakDensity f) {F : ℝ} (hF : ∀ x, f x ≤ F) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (z : ℤ → ℝ), (∀ i, 0 ≤ z i) → Summable z → ∀ N : Finset ℤ, (∀ i ∉ N, Cheap f z i) →
    ∀ δ : ℝ, (∀ N' : Finset ℤ, Disjoint N' N → ∑ i ∈ N', z i ≤ δ ∧ ∑ i ∈ N', pm f i ≤ δ) →
    ∀ τ κ : ℝ, 0 < τ → τ ≤ 1 → 0 < κ → κ ≤ 1 → δ ≤ τ ^ 2 → ∀ {n : ℕ} {u L : ℝ},
    0 < n → 1 ≤ u → (n:ℝ) = u ^ 6 → L = log n → 1 ≤ L → F ≤ n → 1 ≤ κ * u ^ 4 →
    (6 + F) * L ≤ τ * u →
    ∃ ξ : (Fin n → ℝ) → ℝ, Integrable ξ (sampleLaw f n) ∧ (∀ X, 0 ≤ ξ X) ∧
      ∫ X, ξ X ∂sampleLaw f n ≤ C * τ / κ * (√L / u ^ 5) ∧
      ∀ X h a, κ / u ^ 2 ≤ h → h ≤ 1 →
        1 / (n * h) - noise f h a X ≤ (∑ i ∈ N, ∫ x in piece i, dens f h a X x) + ξ X := by
  obtain ⟨C, hC, hreg⟩ := region_bound_weak hw hF
  have hF0 : 0 ≤ F := (hw.nonneg 0).trans (hF 0)
  refine ⟨C * (38 + √F) + 1, by nlinarith [sqrt_nonneg F], ?_⟩
  intro z hz0 sz N hN δ hδ τ κ hτ hτ1 hκ hκ1 hδτ n u L hn hu hnu hLn hL hFn hκu hτL
  have hP0 := pm_nonneg_weak hw
  have hpeak (i : ℤ) : peak f i ≤ F :=
    csSup_le ⟨_, mem_image_of_mem f (left_mem_Icc.mpr (by linarith))⟩ (by rintro _ ⟨y, _, rfl⟩; exact hF y)
  have hδ0 : 0 ≤ δ := by have := (hδ ∅ (Finset.disjoint_empty_left _)).1; simpa using this
  have hδ1 : δ ≤ τ := hδτ.trans (by nlinarith)
  have hprob := hw.isProbability_sample n
  have hu0 : 0 < u := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hexp : exp L = n := by rw [hLn, exp_log hn']
  have hLu : L ≤ u ^ 2 := by nlinarith
  set H := κ / u ^ 2 with hH
  have hH0 : 0 < H := by positivity
  have hnH : 1 / (n:ℝ) ≤ H := by
    rw [hnu, hH, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * u ^ 2 ≤ κ * u ^ 4 * u ^ 2 := by gcongr
      _ = _ := by ring
  have hSn : u ^ 4 ≤ exp L := by rw [hexp, hnu]; exact pow_le_pow_right₀ hu (by norm_num)
  have hsL : 1 ≤ √L := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hL
  classical
  let 𝓕 : Finset ℤ := (finite_near (u ^ 4)).toFinset \ N
  have h𝓕 {i : ℤ} : i ∈ 𝓕 ↔ lg i ≤ u ^ 4 ∧ i ∉ N := by simp [𝓕]
  let Big (i : ℤ) : Prop :=
    √(peak f i * pm f i) ≤ 2 * z i ∧ 1 ≤ 2 * lg i * z i ∧ peak f i ≤ 3 * root i * z i
  let T := 𝓕.filter Big
  let U := 𝓕.filter fun i => ¬ Big i
  have hd (N' : Finset ℤ) (h : N' ⊆ 𝓕) : Disjoint N' N :=
    Finset.disjoint_left.mpr fun i hi => (h𝓕.mp (h hi)).2
  -- large pieces
  have large : ∀ i ∈ T, ∃ ζ : (Fin n → ℝ) → ℝ, Integrable ζ (sampleLaw f n) ∧ (∀ X, 0 ≤ ζ X) ∧
      ∫ X, ζ X ∂sampleLaw f n ≤ C * (√L / (κ * u ^ 5) * (9 * z i + 2 * pm f i)) ∧
      ∀ X h a, H ≤ h → h ≤ 1 → ∫ x in piece i, dens f h a X x ≤ ζ X := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨ζ, h1, h2, h3, h4⟩ := hreg (I := {i}) (c := i) (R := 1) (s := L) (Φ := peak f i)
      (H := H) hn hL hexp.ge zero_le_one (one_le_exp hL0.le) (hFn.trans hexp.ge)
      (by simp) (by simp) (peak_nonneg_weak hw i) hnH
    refine ⟨ζ, h1, h2, h3.trans (mul_le_mul_of_nonneg_left
      (bill_large_weak hw (hz0 i) hu hnu hκ hκ1 hL (h𝓕.mp hi1).1 hi2) (by linarith)), fun X h a hh hh1 => ?_⟩
    simpa using h4 X h a hh hh1
  choose! ζ₁ a1 a2 a3 a4 using large
  -- shells
  have hsh : ∀ i ∈ U, ∃ k < ⌈2 * L⌉₊ + 1, lg i ≤ 2 ^ k * L ∧ (k = 0 ∨ 2 ^ k * L ≤ 2 * lg i) :=
    fun i hi => exists_shell hL hSn (h𝓕.mp (Finset.mem_filter.mp hi).1).1
  choose! k k1 k2 k3 using hsh
  let 𝒦 := U.image k
  let J (m : ℕ) := U.filter fun i => k i = m
  let e (m : ℕ) : ℝ := if m = 0 then F * δ else 0
  have small : ∀ m ∈ 𝒦, ∃ ζ : (Fin n → ℝ) → ℝ, Integrable ζ (sampleLaw f n) ∧ (∀ X, 0 ≤ ζ X) ∧
      ∫ X, ζ X ∂sampleLaw f n ≤ C * (√L / (κ * u ^ 5) * (5 * τ / L +
        (4 * ∑ i ∈ J m, z i + 3 * ∑ i ∈ J m, pm f i) / τ + √(e m))) ∧
      ∀ X h a, H ≤ h → h ≤ 1 → ∑ i ∈ J m, ∫ x in piece i, dens f h a X x ≤ ζ X := by
    intro m hm
    have hJ {i : ℤ} (hi : i ∈ J m) : lg i ≤ u ^ 4 ∧ lg i * (peak f i * pm f i) ≤ 2 * z i ∧
        lg i ≤ 2 ^ m * L ∧ (m = 0 ∨ 2 ^ m * L ≤ 2 * lg i) := by
      obtain ⟨hi1, rfl⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi2, hi3⟩ := Finset.mem_filter.mp hi1
      exact ⟨(h𝓕.mp hi2).1, (hN i (h𝓕.mp hi2).2).alt.resolve_left hi3, k2 i hi1, k3 i hi1⟩
    have hJ𝓕 : J m ⊆ 𝓕 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    obtain ⟨i₀, hi₀, hi₀m⟩ := Finset.mem_image.mp hm
    have hi₀J : i₀ ∈ J m := Finset.mem_filter.mpr ⟨hi₀, hi₀m⟩
    set s := 2 ^ m * L with hs
    have hsL' : L ≤ s := le_mul_of_one_le_left hL0.le (one_le_pow₀ (by norm_num))
    have hsu : s ≤ 3 * u ^ 4 := by
      have : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu (show 2 ≤ 4 by norm_num)
      obtain ⟨b1, _, _, b4⟩ := hJ hi₀J
      rcases b4 with rfl | b4
      · rw [hs, pow_zero, one_mul]; linarith [pow_pos hu0 4]
      · linarith [pow_pos hu0 4]
    have hns : (n:ℝ) ≤ exp s := hexp ▸ exp_le_exp.mpr hsL'
    obtain ⟨ζ, h1, h2, h3, h4⟩ := hreg (I := J m) (c := 0) (R := exp s) (s := s) (Φ := F)
      (H := H) hn (hL.trans hsL') hns (exp_pos _).le le_rfl (hFn.trans hns)
      (fun i hi => by
        have b1 : |(i:ℝ)| + 2 ≤ exp s := (log_le_iff_le_exp (by positivity)).mp (hJ hi).2.2.1
        have b2 := abs_le.mp (show |(i:ℝ)| ≤ exp s - 2 by linarith)
        exact ⟨by linarith [b2.1], by linarith [b2.2]⟩) (fun i _ => hpeak i) hF0 hnH
    refine ⟨ζ, h1, h2, h3.trans (mul_le_mul_of_nonneg_left (bill_small_weak hw hu hnu hκ hκ1 hL hsu
      (hL0.le.trans hsL') hF0 (Finset.sum_nonneg fun i _ => hz0 i)
      (by simp only [e]; split_ifs; exacts [by positivity, le_rfl]) hτ hτ1 hτL ?_) (by linarith)), h4⟩
    by_cases hm0 : m = 0
    · subst hm0
      simp only [e, ite_true]
      rw [hs, pow_zero, one_mul]
      have b1 : ∑ i ∈ J 0, peak f i * pm f i ≤ F * δ := by
        calc _ ≤ ∑ i ∈ J 0, F * pm f i := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hpeak i) (hP0 i)
          _ = F * ∑ i ∈ J 0, pm f i := by rw [Finset.mul_sum]
          _ ≤ _ := by gcongr; exact (hδ _ (hd _ hJ𝓕)).2
      have b2 : 0 ≤ ∑ i ∈ J 0, z i := Finset.sum_nonneg fun i _ => hz0 i
      have b3 := mul_le_mul_of_nonneg_left b1 hL0.le
      linarith
    · simp only [e, hm0, ite_false, mul_zero, add_zero]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨_, b2, _, b4⟩ := hJ hi
      have b6 := mul_le_mul_of_nonneg_right (b4.resolve_left hm0)
        (mul_nonneg (peak_nonneg_weak hw i) (hP0 i))
      linarith
  choose! ζ₂ b1 b2 b3 b4 using small
  have hfar : 0 ≤ δ / u / (n * H) := by positivity
  have int1 : Integrable (fun X => ∑ i ∈ T, ζ₁ i X) (sampleLaw f n) := integrable_finsetSum _ a1
  have int2 : Integrable (fun X => ∑ m ∈ 𝒦, ζ₂ m X) (sampleLaw f n) := integrable_finsetSum _ b1
  have hcard : (𝒦.card : ℝ) ≤ 4 * L := by
    have h1 : 𝒦 ⊆ Finset.range (⌈2 * L⌉₊ + 1) := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (k1 i hi)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    have h3 : (𝒦.card : ℝ) ≤ ⌈2 * L⌉₊ + 1 := by exact_mod_cast h2
    have h4 := Nat.ceil_lt_add_one (show 0 ≤ 2 * L by positivity)
    linarith
  refine ⟨fun X => (∑ i ∈ T, ζ₁ i X) + (∑ m ∈ 𝒦, ζ₂ m X) + δ / u / (n * H),
    (int1.add int2).add (integrable_const _), fun X => ?_, ?_, ?_⟩
  · exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i hi => a2 i hi X)
      (Finset.sum_nonneg fun m hm => b2 m hm X)) hfar
  · have e1 : ∫ X, ((∑ i ∈ T, ζ₁ i X) + (∑ m ∈ 𝒦, ζ₂ m X) + δ / u / (n * H)) ∂sampleLaw f n =
        (∑ i ∈ T, ∫ X, ζ₁ i X ∂sampleLaw f n) + (∑ m ∈ 𝒦, ∫ X, ζ₂ m X ∂sampleLaw f n) +
          δ / u / (n * H) := by
      have i3 : Integrable (fun X => (∑ i ∈ T, ζ₁ i X) + ∑ m ∈ 𝒦, ζ₂ m X) (sampleLaw f n) :=
        int1.add int2
      rw [integral_add i3 (integrable_const _), integral_add int1 int2,
        integral_finsetSum _ a1, integral_finsetSum _ b1]
      simp
    rw [e1]
    have hv : 0 ≤ √L / (κ * u ^ 5) := by positivity
    have c1 : ∑ i ∈ T, ∫ X, ζ₁ i X ∂sampleLaw f n ≤ C * (√L / (κ * u ^ 5) * (11 * τ)) := by
      refine (Finset.sum_le_sum a3).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have := hδ T (hd _ (Finset.filter_subset _ _))
      gcongr
      linarith
    have c2 : ∑ m ∈ 𝒦, ∫ X, ζ₂ m X ∂sampleLaw f n ≤
        C * (√L / (κ * u ^ 5) * (27 * τ + √F * τ)) := by
      refine (Finset.sum_le_sum b3).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_div (f := fun m => 4 * ∑ i ∈ J m, z i + 3 * ∑ i ∈ J m, pm f i),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hfib (g : ℤ → ℝ) : ∑ m ∈ 𝒦, ∑ i ∈ J m, g i = ∑ i ∈ U, g i :=
        Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem k hi) g
      rw [hfib, hfib]
      have d1 : ∑ _m ∈ 𝒦, 5 * τ / L ≤ 20 * τ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        calc _ ≤ 4 * L * (5 * τ / L) := by gcongr
          _ = _ := by field_simp; norm_num
      have d2 : ∑ m ∈ 𝒦, √(e m) ≤ √F * τ := by
        have : ∀ m ∈ 𝒦, √(e m) = if m = 0 then √(F * δ) else 0 := fun m _ => by
          simp only [e]; split_ifs <;> simp
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        split_ifs
        · rw [sqrt_mul hF0]; gcongr; exact sqrt_le_iff.mpr ⟨hτ.le, hδτ⟩
        · positivity
      have d3 := hδ U (hd _ (Finset.filter_subset _ _))
      have d4 : (4 * ∑ i ∈ U, z i + 3 * ∑ i ∈ U, pm f i) / τ ≤ 7 * τ := by
        rw [div_le_iff₀ hτ]; nlinarith
      gcongr
      linarith
    have c3 : δ / u / (n * H) ≤ √L / (κ * u ^ 5) * τ := by
      calc _ = 1 / (κ * u ^ 5) * δ := by rw [hnu, hH]; field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ C * (√L / (κ * u ^ 5) * (11 * τ)) + C * (√L / (κ * u ^ 5) * (27 * τ + √F * τ)) +
          √L / (κ * u ^ 5) * τ := by gcongr
      _ = _ := by field_simp; ring
  · intro X h a hh hh1
    have hh0 : 0 < h := hH0.trans_le hh
    rw [← integral_dens_weak hw hh0 X]
    have s1 := hasSum_pieces (dens_integrable_weak (a := a) hw hh0 X)
    let D (i : ℤ) := ∫ x in piece i, dens f h a X x
    have s2 (𝓕 : Finset ℤ) (D : ℤ → ℝ) : HasSum (fun i => if i ∈ 𝓕 then D i else 0) (∑ i ∈ 𝓕, D i) := by
      have : HasSum (fun i => if i ∈ 𝓕 then D i else 0) (∑ i ∈ 𝓕, if i ∈ 𝓕 then D i else 0) :=
        hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
      rwa [Finset.sum_congr rfl fun i hi => ite_eq_left hi] at this
    have hZ : (∑' i, z i) - ∑ i ∈ N, z i ≤ δ := by
      refine le_of_tendsto (sz.hasSum.sub_const (∑ i ∈ N, z i)) ?_
      filter_upwards [eventually_ge_atTop N] with N' hN'
      rw [← Finset.sum_sdiff hN', add_sub_cancel_right]
      exact (hδ _ Finset.sdiff_disjoint).1
    have s3 := (sz.hasSum.sub (s2 N z)).div_const (u * (n * H))
    have s4 := hasSum_le (fun i => ?_) s1 (((s2 N D).add (s2 𝓕 D)).add s3)
    · refine s4.trans ?_
      rw [add_assoc]
      refine add_le_add le_rfl (add_le_add ?_ ?_)
      · rw [← Finset.sum_filter_add_sum_filter_not 𝓕 Big]
        refine add_le_add (Finset.sum_le_sum fun i hi => a4 i hi X h a hh hh1) ?_
        have hfib : ∑ m ∈ 𝒦, ∑ i ∈ J m, D i = ∑ i ∈ U, D i :=
          Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem k hi) D
        change ∑ i ∈ U, D i ≤ _
        rw [← hfib]
        exact Finset.sum_le_sum fun m hm => b4 m hm X h a hh hh1
      · rw [div_div]; gcongr
    · change D i ≤ _
      have hzi := hz0 i
      by_cases hiN : i ∈ N
      · have : i ∉ 𝓕 := fun h => (h𝓕.mp h).2 hiN
        simp [hiN, this]
      by_cases hi : i ∈ 𝓕
      · simp only [hi, hiN, ite_true, ite_false, zero_add, sub_zero]
        exact le_add_of_nonneg_right (by positivity)
      · simp only [hi, hiN, ite_false, zero_add, sub_zero, add_zero]
        refine (dens_piece_le_weak hw hh0 hh1 X i).trans ?_
        have hr : u ≤ root i := by
          refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (root_nonneg i) ?_
          rw [root_pow]
          exact (not_le.mp fun h' => hi (h𝓕.mpr ⟨h', hiN⟩)).le
        have hc : u * pm f i ≤ z i :=
          (mul_le_mul_of_nonneg_right hr (hP0 i)).trans (hN i hiN).lead
        have hPi := hP0 i
        calc pm f i / (n * h) ≤ pm f i / (n * H) := by gcongr
          _ = u * pm f i / (u * (n * H)) := by field_simp
          _ ≤ _ := by gcongr

end OracleCount.RegularSecond.LineFormula

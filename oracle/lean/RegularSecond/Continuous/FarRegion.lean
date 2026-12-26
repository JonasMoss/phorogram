module

public import RegularSecond.Continuous.FarBill

/-! # The far-region comparison, uniformly over all grids

Sum individual bounds on the large pieces, and one bound per
dyadic shell of small pieces. Beyond the last shell the population
mass alone suffices. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Far
open Upper

variable {f : ℝ → ℝ} {n : ℕ} {L u κ r τ F H h : ℝ} {z : ℤ → ℝ}

/-- Beyond log distance u² a mass bound is enough. -/
theorem outside_sum (hw : WeakDensity f) (hu : 0 < u) (hr : 0 < r)
    (hn : 0 < n) (hH : 0 < H) (hh : H ≤ h) (hh1 : h ≤ 1) (X : Fin n → ℝ) (a : ℝ)
    (N B : Finset ℤ) (hB : ∀ i, i ∈ B ↔ lg i ≤ u^2 ∧ i ∉ N)
    (hz0 : ∀ i, 0 ≤ z i) (sz : Summable z)
    (hτ : ∀ J : Finset ℤ, Disjoint J N → ∑ i ∈ J, z i ≤ τ^2)
    (hout : ∀ i, u^2 ≤ lg i → u * r * pm f i ≤ z i) :
    1 / (n*h) - noise f h a X ≤
      (∑ i ∈ N, ∫ x in piece i, dens f h a X x) +
      (∑ i ∈ B, ∫ x in piece i, dens f h a X x) + τ^2 / (u*r*(n*H)) := by
  have hh0 : 0 < h := hH.trans_le hh
  rw [← integral_dens_weak hw hh0 X]
  have s1 := hasSum_pieces (dens_integrable_weak (a := a) hw hh0 X)
  let D (i : ℤ) := ∫ x in piece i, dens f h a X x
  have s2 (B : Finset ℤ) (D : ℤ → ℝ) : HasSum (fun i => if i ∈ B then D i else 0) (∑ i ∈ B, D i) := by
    have : HasSum (fun i => if i ∈ B then D i else 0) (∑ i ∈ B, if i ∈ B then D i else 0) :=
      hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
    rwa [Finset.sum_congr rfl fun i hi => ite_eq_left hi] at this
  have hZ : (∑' i, z i) - ∑ i ∈ N, z i ≤ τ^2 := by
    refine le_of_tendsto (sz.hasSum.sub_const (∑ i ∈ N, z i)) ?_
    filter_upwards [eventually_ge_atTop N] with N' hN'
    rw [← Finset.sum_sdiff hN', add_sub_cancel_right]
    exact hτ _ Finset.sdiff_disjoint
  have s3 := (sz.hasSum.sub (s2 N z)).div_const (u*r*(n*H))
  have s4 := hasSum_le (fun i => ?_) s1 (((s2 N D).add (s2 B D)).add s3)
  · exact s4.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hZ (by positivity)))
  · change D i ≤ _
    have hzi := hz0 i
    by_cases hiN : i ∈ N
    · have : i ∉ B := fun h => ((hB i).mp h).2 hiN
      simp [hiN, this]
    by_cases hi : i ∈ B
    · simp only [hi, hiN, ite_true, ite_false, zero_add, sub_zero]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [hi, hiN, ite_false, zero_add, sub_zero, add_zero]
      refine (dens_piece_le_weak hw hh0 hh1 X i).trans ?_
      have hc := hout i (not_le.mp fun h' => hi ((hB i).mpr ⟨h',hiN⟩)).le
      have hPi := pm_nonneg_weak hw i
      calc pm f i / (n * h) ≤ pm f i / (n * H) := by gcongr
        _ = u*r * pm f i / (u*r * (n * H)) := by field_simp
        _ ≤ _ := by gcongr

/-- Uniform integrable bound at scale 1/(u⁵r), with a vanishing coefficient τ. -/
theorem exists_region (hw : WeakDensity f) (hF : ∀ x, f x ≤ F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {u L κ r τ : ℝ} {z : ℤ → ℝ} {N : Finset ℤ},
    0 < n → 1 ≤ u → (n:ℝ) = u^6 → L = log n → 1 ≤ L → L ≤ u → F ≤ n →
    0 < κ → κ ≤ 1 → 1 ≤ κ * u^4 → 0 < r → r^2 ≤ L → 0 < τ → τ ≤ 1 →
    2 * L * (5+F)^2 ≤ u * τ^2 → (∀ i, 0 ≤ z i) → Summable z →
    (∀ J : Finset ℤ, Disjoint J N → ∑ i ∈ J, z i ≤ τ^2) →
    (∀ i, pm f i ≤ z i) → (∀ i, u^2 ≤ lg i → u * r * pm f i ≤ z i) →
    (∀ i ∉ N, L ≤ 300 * lg i) →
    (∀ i ∉ N, ∀ s, L ≤ s → s ≤ 300 * lg i →
      (s * (peak f i * pm f i) * r^2)^3 ≤ 8 * z i ^ 5) →
    ∃ ξ : (Fin n → ℝ) → ℝ, Integrable ξ (sampleLaw f n) ∧ (∀ X, 0 ≤ ξ X) ∧
      ∫ X, ξ X ∂sampleLaw f n ≤ C * τ / (κ * u ^ 5 * r) ∧
      ∀ X h a, κ / u ^ 2 ≤ h → h ≤ 1 →
        1 / (n*h) - noise f h a X ≤ (∑ i ∈ N, ∫ x in piece i, dens f h a X x) + ξ X := by
  classical
  obtain ⟨C,hC,hreg⟩ := region_bound_weak hw hF
  let W := ∑' m, 1 / d m
  have hW : 0 ≤ W := tsum_nonneg fun m => one_div_nonneg.mpr (d_pos _).le
  refine ⟨4*C*(1+W)+1,by nlinarith,?_⟩
  intro n u L κ r τ z N hn hu hnu hLn hL hLu hFn hκ hκ1 hκu hr hrL hτ hτ1 he hz0 sz
    hδ hpm hout hl ha
  have hC0 : 0 < C := by linarith
  have hF0 : 0 ≤ F := (hw.nonneg 0).trans (hF 0)
  have hpeak (i : ℤ) : peak f i ≤ F :=
    csSup_le ⟨_, mem_image_of_mem f (left_mem_Icc.mpr (by linarith))⟩ (by rintro _ ⟨y, _, rfl⟩; exact hF y)
  have hprob := hw.isProbability_sample n
  have hu0 : 0 < u := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hexp : exp L = n := by rw [hLn,exp_log hn']
  have hLu' : L ≤ 2*u^2 := by nlinarith
  set H := κ / u ^ 2 with hH
  have hH0 : 0 < H := by positivity
  have hnH : 1 / (n:ℝ) ≤ H := by
    rw [hnu,hH,div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * u^2 ≤ κ * u^4 * u^2 := by gcongr
      _ = _ := by ring
  have hSn : u^2 ≤ exp L := by rw [hexp,hnu];exact pow_le_pow_right₀ hu (by norm_num)
  let B : Finset ℤ := (finite_near (u^2)).toFinset \ N
  have hB (i : ℤ) : i ∈ B ↔ lg i ≤ u^2 ∧ i ∉ N := by simp [B]
  have hd (J : Finset ℤ) (h : J ⊆ B) : ∑ i ∈ J, z i ≤ τ^2 :=
    hδ J (Finset.disjoint_left.mpr fun i hi => ((hB i).mp (h hi)).2)
  have hb (J : Finset ℤ) (h : J ⊆ B) : ∑ i ∈ J, pm f i ≤ 1 :=
    (Finset.sum_le_sum fun i _ => hpm i).trans ((hd _ h).trans (by nlinarith))
  have hsh : ∀ i ∈ B, ∃ m : ℕ, lg i ≤ 2^m * L ∧ 2^m * L ≤ 300 * lg i ∧ 2^m * L ≤ 2*u^2 := by
    intro i hi
    obtain ⟨h1,h2⟩ := (hB i).mp hi
    obtain ⟨m,_,h3,h4⟩ := exists_shell hL hSn h1
    refine ⟨m,h3,?_⟩
    rcases h4 with rfl | h4
    · simpa using And.intro (hl i h2) hLu'
    · exact ⟨by linarith [lg_pos i],by linarith⟩
  choose! k k1 k2 k3 using hsh
  have hLk (m : ℕ) : L ≤ 2^m * L := le_mul_of_one_le_left hL0.le (one_le_pow₀ (by norm_num))
  have main (i : ℤ) (hi : i ∈ B) : (2^k i * L * (peak f i * pm f i) * r^2)^3 ≤ 8 * z i ^ 5 :=
    ha i ((hB i).mp hi).2 _ (hLk _) (k2 i hi)
  let Big (i : ℤ) : Prop := 1 ≤ d (k i)^3 * z i
  let T := B.filter Big
  let U := B.filter fun i => ¬ Big i
  let K := U.image k
  let J (m : ℕ) := U.filter fun i => k i = m
  let G := 4*C/(κ*u^5*r)
  have hG : 0 < G := by unfold G; positivity
  have large : ∀ i ∈ T, ∃ ξ : (Fin n → ℝ) → ℝ, Integrable ξ (sampleLaw f n) ∧
      (∀ X, 0 ≤ ξ X) ∧ ∫ X, ξ X ∂sampleLaw f n ≤ G * z i ∧
      ∀ X h a, H ≤ h → h ≤ 1 → ∫ x in piece i, dens f h a X x ≤ ξ X := by
    intro i hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨ξ,h1,h2,h3,h4⟩ := hreg (I := {i}) (c := i) (R := 1) (s := L) (Φ := F)
      (H := H) hn hL hexp.ge zero_le_one (one_le_exp hL0.le) (hFn.trans hexp.ge)
      (by simp) (fun j _ => hpeak j) hF0 hnH
    refine ⟨ξ,h1,h2,h3.trans ?_,fun X h a hh hh1 => by simpa using h4 X h a hh hh1⟩
    have h5 := large_piece (hz0 i) hi2 (main i hi1)
    have h6 := minor_terms hF0 hL hrL hu hτ he (k3 i hi1)
    have h7 := large_error hF0 hr hu0 hτ1 h6 (hz0 i) hi2
    have h8 := region_bill hu hnu hκ hκ1 hL0.le hLu' hF0 hr
      (show 0 ≤ 2 * z i by have := hz0 i;positivity)
      (hb {i} (by simpa only [Finset.singleton_subset_iff])) (by simpa using h5) h7
    exact (mul_le_mul_of_nonneg_left h8 hC0.le).trans_eq (by unfold G; ring)
  choose! ξ₁ a1 a2 a3 a4 using large
  have small : ∀ m ∈ K, ∃ ξ : (Fin n → ℝ) → ℝ, Integrable ξ (sampleLaw f n) ∧
      (∀ X, 0 ≤ ξ X) ∧ ∫ X, ξ X ∂sampleLaw f n ≤ G * τ * (1/d m) ∧
      ∀ X h a, H ≤ h → h ≤ 1 → ∑ i ∈ J m, ∫ x in piece i, dens f h a X x ≤ ξ X := by
    intro m hm
    have hJ : J m ⊆ B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    have hsu := k3 j (Finset.mem_filter.mp hj).1
    set s := 2^k j * L with hs
    have hsL : L ≤ s := hLk _
    have hns : (n:ℝ) ≤ exp s := hexp ▸ exp_le_exp.mpr hsL
    obtain ⟨ξ,h1,h2,h3,h4⟩ := hreg (I := J (k j)) (c := 0) (R := exp s) (s := s) (Φ := F)
      (H := H) hn (hL.trans hsL) hns (exp_pos _).le le_rfl (hFn.trans hns)
      (fun i hi => by
        have h0 := k1 i (hJ hi)
        rw [(Finset.mem_filter.mp hi).2] at h0
        have b1 : |(i:ℝ)| + 2 ≤ exp s := (log_le_iff_le_exp (by positivity)).mp h0
        have b2 := abs_le.mp (show |(i:ℝ)| ≤ exp s - 2 by linarith)
        exact ⟨by linarith [b2.1],by linarith [b2.2]⟩) (fun i _ => hpeak i) hF0 hnH
    refine ⟨ξ,h1,h2,h3.trans ?_,h4⟩
    have h5 : s * (∑ i ∈ J (k j), peak f i * pm f i) * r^2 ≤ (2 * τ / d (k j))^2 := by
      refine small_shell (fun i hi => ?_) (hd _ hJ)
      obtain ⟨hi1,hi2⟩ := Finset.mem_filter.mp hi
      rw [hs,← hi2]
      exact small_piece (hz0 i) (not_le.mp (Finset.mem_filter.mp hi1).2).le (main _ (hJ hi))
    have h6 := minor_terms hF0 hL hrL hu hτ he hsu
    have h7 := small_error hF0 hr hu0 hτ h6
    have h8 := region_bill hu hnu hκ hκ1 (hL0.le.trans hsL) hsu hF0 hr
      (show 0 ≤ 2*τ/d (k j) by have := d_pos (k j);positivity) (hb _ hJ) h5 h7
    exact (mul_le_mul_of_nonneg_left h8 hC0.le).trans_eq (by unfold G; ring)
  choose! ξ₂ b1 b2 b3 b4 using small
  have int1 : Integrable (fun X => ∑ i ∈ T, ξ₁ i X) (sampleLaw f n) := integrable_finsetSum _ a1
  have int2 : Integrable (fun X => ∑ m ∈ K, ξ₂ m X) (sampleLaw f n) := integrable_finsetSum _ b1
  refine ⟨fun X => (∑ i ∈ T, ξ₁ i X) + (∑ m ∈ K, ξ₂ m X) + τ^2 / (u*r*(n*H)),
    (int1.add int2).add (integrable_const _),fun X => ?_,?_,?_⟩
  · exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i hi => a2 i hi X)
      (Finset.sum_nonneg fun m hm => b2 m hm X)) (by positivity)
  · have int3 : Integrable (fun X => (∑ i ∈ T, ξ₁ i X) + ∑ m ∈ K, ξ₂ m X) (sampleLaw f n) :=
      int1.add int2
    rw [integral_add int3 (integrable_const _),integral_add int1 int2,
      integral_finsetSum _ a1,integral_finsetSum _ b1]
    simp only [integral_const,probReal_univ,one_smul]
    have c1 : ∑ i ∈ T, ∫ X, ξ₁ i X ∂sampleLaw f n ≤ G * τ := by
      refine (Finset.sum_le_sum a3).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hd T (Finset.filter_subset _ _)).trans (by nlinarith)) hG.le
    have c2 : ∑ m ∈ K, ∫ X, ξ₂ m X ∂sampleLaw f n ≤ G * τ * W := by
      refine (Finset.sum_le_sum b3).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric.sum_le_tsum _
        fun m _ => one_div_nonneg.mpr (d_pos _).le) (by positivity)
    have c3 : τ^2 / (u*r*(n*H)) ≤ τ / (κ*u^5*r) := by
      calc _ = τ^2 / (κ*u^5*r) := by rw [hH,hnu];field_simp
        _ ≤ _ := by gcongr;nlinarith
    exact (add_le_add (add_le_add c1 c2) c3).trans_eq (by unfold G;ring)
  · intro X h a hh hh1
    refine (outside_sum hw hu0 hr hn hH0 hh hh1 X a N B hB hz0 sz hδ hout).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl (add_le_add ?_ le_rfl)
    rw [← Finset.sum_filter_add_sum_filter_not B Big]
    refine add_le_add (Finset.sum_le_sum fun i hi => a4 i hi X h a hh hh1) ?_
    let D (i : ℤ) := ∫ x in piece i, dens f h a X x
    have hfib : ∑ m ∈ K, ∑ i ∈ J m, D i = ∑ i ∈ U, D i :=
      Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem k hi) D
    change ∑ i ∈ U, D i ≤ _
    rw [← hfib]
    exact Finset.sum_le_sum fun m hm => b4 m hm X h a hh hh1

end OracleCount.RegularSecond.Continuous.Far

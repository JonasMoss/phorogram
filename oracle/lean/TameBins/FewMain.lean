module

public import TameBins.FewPiece
import Mathlib.Tactic

/-!
# Few bins where f is monotone and small

`few_goal`: at most `C (n (b-a) M)^(2/3)` bins in mean on an interval where f is positive, smooth,
monotone and at most M. The interval is cut at the points where f is M/2, M/4, and so on. The
bounds for these pieces form a geometric series. For fixed n finitely many pieces are enough, since
few observations have a very small density.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Few
open OracleCount (tailLaw)
open OracleCount.LineCount (Win FlatOn)
variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {α β m u w : ℝ}

/-- A compact part of an open interval where f is positive and smooth. -/
theorem win_of_smooth (hf : Density f) (hs : ContDiffOn ℝ 1 f (Ioo α β))
    (hp : ∀ x ∈ Ioo α β, 0 < f x) (hw : 0 < w) (hu : α < u) (hv : u + w < β) :
    Win f u w (∫ x in u..u+w, f x) := by
  have hle : u ≤ u + w := by linarith
  have hsub : Icc u (u+w) ⊆ Ioo α β := fun x hx => ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩
  refine ⟨hw, ?_, fun x _ => hf.nonneg x, ?_, ?_, rfl⟩
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
      (fun x hx => hp x (hsub (Ioo_subset_Icc_self hx))) (by linarith)
  · refine ContDiffOn.absolutelyContinuousOnInterval (hs.mono ?_)
    rwa [uIcc_of_le hle]
  · have h1 := hs.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    refine ((h1.mono ?_).pow 2).intervalIntegrable
    rwa [uIcc_of_le hle]

/-- The mass of a set on which f is at most m. -/
theorem law_le (hf : Density f) {A : Set ℝ} (hA : MeasurableSet A) (hAs : A ⊆ Icc α β)
    (hm : ∀ x ∈ A, f x ≤ m) : (tailLaw f).real A ≤ m * volume.real A := by
  have hfin : volume A ≠ ⊤ := (measure_mono hAs).trans_lt measure_Icc_lt_top |>.ne
  rw [hf.real_eq hA]
  refine (setIntegral_mono_on hf.integrable.integrableOn (integrableOn_const hfin) hA hm).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- An interval on which f changes by a factor of at most two. -/
theorem piece_open : ∃ C : ℝ, 0 < C ∧ ∀ {D : Set ℝ} {f : ℝ → ℝ}, Density f → D.OrdConnected →
    ∀ α β m : ℝ, α ≤ β → MonoPiece f α β → (∀ x ∈ Ioo α β, f x ≤ m) →
      (∀ x ∈ Ioo α β, ∀ y ∈ Ioo α β, f x ≤ 2 * f y) → ∀ n : ℕ,
        MeetD D f n (Ioo α β) (C * (n * ((β - α) * m)) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC, hpiece⟩ := flat_piece
  refine ⟨C + 1, by positivity, fun {D f} hf hO α β m hab hp hm hr n => ?_⟩
  rcases hab.eq_or_lt with rfl | hab
  · refine MeetD.mono (meetD_tally hf measurableSet_Ioo) le_rfl ?_
    simp
  have hm0 : 0 < m := by
    have h : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    exact (hp.pos _ h).trans_le (hm _ h)
  have hd : 0 < β - α := sub_pos.mpr hab
  set P := (n : ℝ) * ((β - α) * m) with hP
  have hP0 : 0 ≤ P := by positivity
  have hR0 : 0 ≤ P ^ (2 / 3 : ℝ) := by positivity
  rcases le_or_gt P 1 with h1 | h1
  · refine MeetD.mono (meetD_tally hf measurableSet_Ioo) le_rfl ?_
    have h2 := law_le hf measurableSet_Ioo Ioo_subset_Icc_self hm
    rw [Real.volume_real_Ioo_of_le hab.le] at h2
    have h3 : P ≤ P ^ (2 / 3 : ℝ) := by
      rcases hP0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by norm_num)]
      · calc P = P ^ (1 : ℝ) := (Real.rpow_one P).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
    calc _ ≤ (n : ℝ) * (m * (β - α)) := by gcongr
      _ = P := by rw [hP]; ring
      _ ≤ _ := by nlinarith
  -- cut off short pieces at both ends
  have hP1 : 0 < P := by linarith
  set θ := min (1 / 4) (P ^ (2 / 3 : ℝ) / (2 * P))
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 4 := min_le_left _ _
  have hθ2 : 2 * θ * P ≤ P ^ (2 / 3 : ℝ) := by
    have : θ ≤ P ^ (2 / 3 : ℝ) / (2 * P) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set η := (β - α) * θ
  have hη : 0 < η := by positivity
  have hη2 : η ≤ (β - α) / 4 := by simp only [η]; nlinarith
  let u := α + η
  let w := (β - α) - 2 * η
  have huw : u + w = β - η := by simp only [u, w]; ring
  have hw : 0 < w := by simp only [w]; linarith
  have hsub : Icc u (u + w) ⊆ Ioo α β := fun x hx => by
    rw [huw] at hx
    exact ⟨by have : α + η ≤ x := hx.1; linarith, by linarith [hx.2]⟩
  have hW := win_of_smooth hf hp.smooth hp.pos hw (show α < u by simp only [u]; linarith)
    (show u + w < β by rw [huw]; linarith)
  have hF : FlatOn f u (u + w) := ⟨hp.mono.imp (·.mono hsub) (·.mono hsub),
    fun x hx y hy => hr x (hsub hx) y (hsub hy)⟩
  have hq : ∫ x in u..u+w, f x ≤ (β - α) * m := by
    have h2 := intervalIntegral.integral_mono_on (g := fun _ => m) (by linarith : u ≤ u + w)
      hf.integrable.intervalIntegrable intervalIntegrable_const fun x hx => hm x (hsub hx)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hm0.le)
    simp only [w]; linarith
  have hA : Ioo α u ∪ Ico (u + w) β ⊆ Ioo α β := by
    rintro x (hx | hx)
    · exact ⟨hx.1, by have : x < α + η := hx.2; linarith⟩
    · exact ⟨by have := hx.1; rw [huw] at this; linarith, hx.2⟩
  have hAm : MeasurableSet (Ioo α u ∪ Ico (u + w) β) := measurableSet_Ioo.union measurableSet_Ico
  have hAl : (tailLaw f).real (Ioo α u ∪ Ico (u + w) β) ≤ m * (2 * η) := by
    refine (law_le hf hAm (hA.trans Ioo_subset_Icc_self) fun x hx => hm x (hA hx)).trans ?_
    refine mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans ?_) hm0.le
    rw [Real.volume_real_Ioo_of_le (by simp only [u]; linarith),
      Real.volume_real_Ico_of_le (by rw [huw]; linarith), huw]
    simp only [u]; linarith
  refine MeetD.mono (MeetD.union (hpiece hf hO u w _ hW hF n) (meetD_tally hf hAm))
    (fun x hx => ?_) ?_
  · rcases lt_or_ge x u with h2 | h2
    · exact .inr (.inl ⟨hx.1, h2⟩)
    · rcases lt_or_ge x (u + w) with h3 | h3
      · exact .inl ⟨h2, h3⟩
      · exact .inr (.inr ⟨h3, hx.2⟩)
  · have h2 : (n * ∫ x in u..u+w, f x) ^ (2 / 3 : ℝ) ≤ P ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg n) hW.hq.le) (by rw [hP]; gcongr)
        (by norm_num)
    have h3 : (n : ℝ) * (tailLaw f).real (Ioo α u ∪ Ico (u + w) β) ≤ P ^ (2 / 3 : ℝ) := by
      calc _ ≤ (n : ℝ) * (m * (2 * η)) := by gcongr
        _ = 2 * θ * P := by rw [hP]; simp only [η]; ring
        _ ≤ _ := hθ2
    have h4 := mul_le_mul_of_nonneg_left h2 hC.le
    linarith

theorem monoPiece_mono {a b : ℝ} (h : MonoPiece f a b) (hs : Ioo α β ⊆ Ioo a b) :
    MonoPiece f α β :=
  ⟨fun x hx => h.pos x (hs hx), h.smooth.mono hs, h.mono.imp (·.mono hs) (·.mono hs)⟩

/-- **Part B.** -/
theorem _root_.TameBins.few_goal : FewGoal := by
  obtain ⟨C, hC, hpiece⟩ := piece_open
  let ρ : ℝ := (1 / 2) ^ (2 / 3 : ℝ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨C * (1 / (1 - ρ)) + 1, by positivity, fun f D hf hD a b M hab hp hM n => ?_⟩
  rcases hab.eq_or_lt with rfl | hab
  · refine MeetD.mono (meetD_tally hf measurableSet_Ioo) le_rfl ?_
    simp
  have hM0 : 0 < M := by
    have h : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    exact (hp.pos _ h).trans_le (hM _ h)
  have hd : 0 < b - a := sub_pos.mpr hab
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine MeetD.mono (meetD_tally hf measurableSet_Ioo) le_rfl ?_
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set P := (n : ℝ) * ((b - a) * M) with hP
  have hP0 : 0 < P := by positivity
  have hR0 : 0 < P ^ (2 / 3 : ℝ) := by positivity
  -- the levels
  let S (k : ℕ) : Set ℝ := {x | x ∈ Ioo a b ∧ M * (1 / 2) ^ (k + 1) < f x ∧ f x ≤ M * (1 / 2) ^ k}
  have hSm (k) : MeasurableSet (S k) := measurableSet_Ioo.inter
    ((measurableSet_lt measurable_const hf.meas).inter (measurableSet_le hf.meas measurable_const))
  have hSo (k) : (S k).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    have hz' : z ∈ Ioo a b := ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩
    rcases hp.mono with h | h
    · exact ⟨hz', hx.2.1.trans_le (h hx.1 hz' hz.1), (h hz' hy.1 hz.2).trans hy.2.2⟩
    · exact ⟨hz', hy.2.1.trans_le (h hz' hy.1 hz.2), (h hx.1 hz' hz.1).trans hx.2.2⟩
  have hlevel (k : ℕ) : MeetD D f n (S k) (C * P ^ (2 / 3 : ℝ) * ρ ^ k) := by
    have e1 : C * P ^ (2 / 3 : ℝ) * ρ ^ k = C * (n * ((b - a) * (M * (1 / 2) ^ k))) ^ (2 / 3 : ℝ) := by
      rw [show (n : ℝ) * ((b - a) * (M * (1 / 2) ^ k)) = P * (1 / 2) ^ k by rw [hP]; ring,
        Real.mul_rpow hP0.le (by positivity), mul_assoc]
      congr 2
      simp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (2 / 3 : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [e1]
    rcases (S k).eq_empty_or_nonempty with h0 | h0
    · refine MeetD.mono (meetD_tally hf MeasurableSet.empty) h0.subset ?_
      simp only [measureReal_empty, mul_zero]
      positivity
    have hbb : BddBelow (S k) := ⟨a, fun x hx => hx.1.1.le⟩
    have hba : BddAbove (S k) := ⟨b, fun x hx => hx.1.2.le⟩
    set α := sInf (S k)
    set β := sSup (S k)
    have hin : Ioo α β ⊆ S k :=
      IsConnected.Ioo_csInf_csSup_subset ⟨h0, (hSo k).isPreconnected⟩ hbb hba
    have hout : S k ⊆ Icc α β := subset_Icc_csInf_csSup hbb hba
    have haα : a ≤ α := le_csInf h0 fun x hx => hx.1.1.le
    have hbβ : β ≤ b := csSup_le h0 fun x hx => hx.1.2.le
    have hαβ : α ≤ β := by obtain ⟨x, hx⟩ := h0; exact (hout hx).1.trans (hout hx).2
    have h2 := hpiece hf hD.interval α β (M * (1 / 2) ^ k) hαβ
      (monoPiece_mono hp fun x hx => (hin hx).1) (fun x hx => (hin hx).2.2)
      (fun x hx y hy => by
        have h3 := (hin hx).2.2
        have h4 := (hin hy).2.1
        rw [pow_succ] at h4
        linarith) n
    have h3 : (tailLaw f).real {α, β} = 0 := by
      rw [hf.real_eq (by measurability)]
      exact setIntegral_measure_zero _ ((Set.toFinite _).measure_zero _)
    refine MeetD.mono (MeetD.union h2 (meetD_tally hf (S := {α, β}) (by measurability)))
      (fun x hx => ?_) ?_
    · have h4 := hout hx
      rcases h4.1.eq_or_lt with h5 | h5
      · exact .inr (.inl h5.symm)
      · rcases h4.2.eq_or_lt with h6 | h6
        · exact .inr (.inr h6)
        · exact .inl ⟨h5, h6⟩
    · rw [h3, mul_zero, add_zero]
      gcongr
  -- the rest
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < P ^ (2 / 3 : ℝ) / P by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ hP0] at hm
  let U : Set ℝ := ⋃ k ∈ Finset.range m, S k
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun k _ => hSm k
  have hcov (x) (hx : x ∈ Ioo a b) (j : ℕ) : M * (1 / 2) ^ j < f x → ∃ k < j, x ∈ S k := by
    induction j with
    | zero => intro h; rw [pow_zero, mul_one] at h; exact (h.not_ge (hM x hx)).elim
    | succ j ih =>
      intro h
      rcases lt_or_ge (M * (1 / 2) ^ j) (f x) with h1 | h1
      · obtain ⟨k, hk, h2⟩ := ih h1
        exact ⟨k, by omega, h2⟩
      · exact ⟨j, by omega, hx, h, h1⟩
  have hrest : (tailLaw f).real (Ioo a b \ U) ≤ M * (1 / 2) ^ m * (b - a) := by
    refine (law_le (m := M * (1 / 2) ^ m) hf (measurableSet_Ioo.diff hUm)
      (sdiff_subset.trans Ioo_subset_Icc_self) fun x hx => ?_).trans ?_
    · by_contra! h
      obtain ⟨k, hk, h2⟩ := hcov x hx.1 m h
      exact hx.2 (mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) h2)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (measureReal_mono sdiff_subset measure_Ioo_lt_top.ne).trans_eq ?_
      rw [Real.volume_real_Ioo_of_le hab.le]
  refine MeetD.mono (MeetD.union (MeetD.sum hf (Finset.range m) fun k _ => hlevel k)
    (meetD_tally hf (measurableSet_Ioo.diff hUm)))
    (fun x hx => (em (x ∈ U)).imp id fun h => ⟨hx, h⟩) ?_
  have h1 : ∑ k ∈ Finset.range m, C * P ^ (2 / 3 : ℝ) * ρ ^ k ≤
      C * P ^ (2 / 3 : ℝ) * (1 / (1 - ρ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    gcongr
    linarith [pow_nonneg hρ0.le m]
  have h2 : (n : ℝ) * (tailLaw f).real (Ioo a b \ U) ≤ P ^ (2 / 3 : ℝ) := by
    calc _ ≤ (n : ℝ) * (M * (1 / 2) ^ m * (b - a)) := by gcongr
      _ = (1 / 2) ^ m * P := by rw [hP]; ring
      _ ≤ _ := hm.le
  calc _ ≤ C * P ^ (2 / 3 : ℝ) * (1 / (1 - ρ)) + P ^ (2 / 3 : ℝ) := add_le_add h1 h2
    _ = _ := by ring

end TameBins.Few

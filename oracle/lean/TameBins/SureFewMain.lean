module

public import TameBins.SureFew
import Mathlib.Tactic

/-!
# The price of a short interval

`few_price`: an interval of length `l` where `f` is positive, smooth, monotone and at most `M` has the
price `C (n l M) ^ κ`. The proofs are those of `Few.piece_open` and `few_goal`, with prices in place
of bounds in mean.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Few (law_le monoPiece_mono)
open OracleCount (tailLaw)
open OracleCount.LineCount (Win FlatOn)
variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {α β m u w κ : ℝ} {Q : (ℝ → ℝ) → Set ℝ → Prop}

/-- Flat pieces with the property `Q` have a price with the exponent `κ`. -/
def Flats (κ : ℝ) (Q : (ℝ → ℝ) → Set ℝ → Prop) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  ∀ (D : Set ℝ) (f : ℝ → ℝ), Density f → IsDomain f D → ∀ u w, Good f u w →
    Q f (Icc u (u + w)) →
      Price D f n (Ico u (u + w)) (Ico u (u + w)) (C * size f n u w ^ κ) 3

/-- The property holds on smaller intervals. -/
def Down (Q : (ℝ → ℝ) → Set ℝ → Prop) : Prop :=
  ∀ f S S', S' ⊆ S → S'.OrdConnected → Q f S → Q f S'

/-- An interval on which f changes by a factor of at most two. -/
theorem open_price (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hQ : Down Q) (hpiece : Flats κ Q) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (D : Set ℝ) (f : ℝ → ℝ), Density f → IsDomain f D → ∀ α β m : ℝ, α ≤ β → MonoPiece f α β →
      Q f (Ioo α β) →
      (∀ x ∈ Ioo α β, f x ≤ m) → (∀ x ∈ Ioo α β, ∀ y ∈ Ioo α β, f x ≤ 2 * f y) →
        Price D f n (Ioo α β) (Ioo α β) (C * (n * ((β - α) * m)) ^ κ) 3 := by
  obtain ⟨C, hC, hpiece⟩ := hpiece
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hpiece, eventually_gt_atTop 0] with n hpiece hn D f hf hO α β m hab hp hPf hm hr
  have htal : ∀ {S : Set ℝ} {c : ℝ}, MeasurableSet S → n * (tailLaw f).real S ≤ c →
      Price D f n S S c 3 := fun hS hc =>
    (price_tally hf D hn hS).weaken hf subset_rfl zero_le_one (by norm_num) hc
  rcases hab.eq_or_lt with rfl | hab
  · refine htal measurableSet_Ioo ?_
    simp [Real.zero_rpow hκ0.ne']
  have hm0 : 0 < m := by
    have h : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    exact (hp.pos _ h).trans_le (hm _ h)
  have hd : 0 < β - α := sub_pos.mpr hab
  set P := (n : ℝ) * ((β - α) * m) with hP
  have hP0 : 0 ≤ P := by positivity
  have hR0 : 0 ≤ P ^ κ := by positivity
  rcases le_or_gt P 1 with h1 | h1
  · refine htal measurableSet_Ioo ?_
    have h2 := law_le hf measurableSet_Ioo Ioo_subset_Icc_self hm
    rw [Real.volume_real_Ioo_of_le hab.le] at h2
    have h3 : P ≤ P ^ κ := le_rpow_small hP0 h1 hκ0 hκ1
    calc _ ≤ (n : ℝ) * (m * (β - α)) := by gcongr
      _ = P := by rw [hP]; ring
      _ ≤ _ := by nlinarith
  -- cut off short pieces at both ends
  have hP1 : 0 < P := by linarith
  set θ := min (1 / 4) (P ^ κ / (2 * P))
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 4 := min_le_left _ _
  have hθ2 : 2 * θ * P ≤ P ^ κ := by
    have : θ ≤ P ^ κ / (2 * P) := min_le_right _ _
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
  have hF : FlatOn f u (u + w) := ⟨hp.mono.imp (·.mono hsub) (·.mono hsub),
    fun x hx y hy => hr x (hsub hx) y (hsub hy)⟩
  have hG : Good f u w := ⟨hw, ⟨α, β, by simp only [u]; linarith, by rw [huw]; linarith, hp.smooth,
    hp.pos⟩, hF⟩
  have hW := hG.win hf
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
  have hdis : Disjoint (Ico u (u + w)) (Ioo α u ∪ Ico (u + w) β) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases hx' with h | h
    exacts [h.2.not_ge hx.1, hx.2.not_ge h.1]
  have hcov : Ico u (u + w) ∪ (Ioo α u ∪ Ico (u + w) β) = Ioo α β := by
    refine (union_subset (Ico_subset_Icc_self.trans hsub) hA).antisymm fun x hx => ?_
    rcases lt_or_ge x u with h2 | h2
    · exact .inr (.inl ⟨hx.1, h2⟩)
    · rcases lt_or_ge x (u + w) with h3 | h3
      · exact .inl ⟨h2, h3⟩
      · exact .inr (.inr ⟨h3, hx.2⟩)
  have key := (hpiece D f hf hO u w hG (hQ _ _ _ hsub ordConnected_Icc hPf)).disj hf (htal hAm le_rfl) hdis
  rw [hcov] at key
  refine key.weaken hf subset_rfl (by norm_num) le_rfl ?_
  have h2 : size f n u w ^ κ ≤ P ^ κ :=
    Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg n) hW.hq.le) (by rw [hP, size]; gcongr) hκ0.le
  have h3 : (n : ℝ) * (tailLaw f).real (Ioo α u ∪ Ico (u + w) β) ≤ P ^ κ := by
    calc _ ≤ (n : ℝ) * (m * (2 * η)) := by gcongr
      _ = 2 * θ * P := by rw [hP]; simp only [η]; ring
      _ ≤ _ := hθ2
  have h4 := mul_le_mul_of_nonneg_left h2 hC.le
  linarith

/-- An interval has the price of its interior. -/
theorem ord_price (hf : Density f) {n : ℕ} {S : Set ℝ} {c M : ℝ} (hc : 0 ≤ c) (hn : 0 < n)
    (hM : 1 ≤ M) (hS : S.OrdConnected) (hb : BddBelow S) (ha : BddAbove S)
    (h : ∀ α β, α ≤ β → Ioo α β ⊆ S → S ⊆ Icc α β → Price D f n (Ioo α β) (Ioo α β) c M) :
    Price D f n S S c M := by
  rcases S.eq_empty_or_nonempty with h0 | h0
  · rw [h0]; exact (price_empty hf D hn hM).weaken hf subset_rfl (by linarith) le_rfl hc
  have hin : Ioo (sInf S) (sSup S) ⊆ S :=
    IsConnected.Ioo_csInf_csSup_subset ⟨h0, hS.isPreconnected⟩ hb ha
  have hout : S ⊆ Icc (sInf S) (sSup S) := subset_Icc_csInf_csSup hb ha
  have hle : sInf S ≤ sSup S := by obtain ⟨x, hx⟩ := h0; exact (hout hx).1.trans (hout hx).2
  have h1 := (h _ _ hle hin hout).union_null hf (S' := {sInf S, sSup S}) (by
    filter_upwards [compl_mem_ae_iff.2 ((Set.toFinite {sInf S, sSup S}).measure_zero volume)]
      with x hx hx' using (hx hx').elim)
  refine h1.mono hf (fun x hx => ?_) hS.measurableSet (wt_mono hin (by linarith) le_rfl) le_rfl
  rcases (hout hx).1.eq_or_lt with h5 | h5
  · exact .inr (.inl h5.symm)
  · rcases (hout hx).2.eq_or_lt with h6 | h6
    · exact .inr (.inr h6)
    · exact .inl ⟨h5, h6⟩

/-- **The price of a short interval.** -/
theorem few_price' (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hQ : Down Q) (hpiece : Flats κ Q) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (D : Set ℝ) (f : ℝ → ℝ), Density f → IsDomain f D → ∀ a b M : ℝ, a ≤ b → MonoPiece f a b →
      Q f (Ioo a b) →
      (∀ x ∈ Ioo a b, f x ≤ M) →
        Price D f n (Ioo a b) (Ioo a b) (C * (n * ((b - a) * M)) ^ κ) 3 := by
  obtain ⟨C, hC, hpiece⟩ := open_price hκ0 hκ1 hQ hpiece
  let ρ : ℝ := (1 / 2) ^ κ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hκ0
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨C * (1 / (1 - ρ)) + 1, by positivity, ?_⟩
  filter_upwards [hpiece, eventually_gt_atTop 0] with n hpiece hn D f hf hD a b M hab hp hPf hM
  have htal : ∀ {S : Set ℝ} {c : ℝ}, MeasurableSet S → n * (tailLaw f).real S ≤ c →
      Price D f n S S c 3 := fun hS hc =>
    (price_tally hf D hn hS).weaken hf subset_rfl zero_le_one (by norm_num) hc
  rcases hab.eq_or_lt with rfl | hab
  · refine htal measurableSet_Ioo ?_
    simp [Real.zero_rpow hκ0.ne']
  have hM0 : 0 < M := by
    have h : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    exact (hp.pos _ h).trans_le (hM _ h)
  have hd : 0 < b - a := sub_pos.mpr hab
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set P := (n : ℝ) * ((b - a) * M) with hP
  have hP0 : 0 < P := by positivity
  have hR0 : 0 < P ^ κ := by positivity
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
  have hlevel (k : ℕ) : Price D f n (S k) (S k) (C * P ^ κ * ρ ^ k) 3 := by
    have e1 : C * P ^ κ * ρ ^ k = C * (n * ((b - a) * (M * (1 / 2) ^ k))) ^ κ := by
      rw [show (n : ℝ) * ((b - a) * (M * (1 / 2) ^ k)) = P * (1 / 2) ^ k by rw [hP]; ring,
        Real.mul_rpow hP0.le (by positivity), mul_assoc]
      congr 2
      simp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm κ,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [e1]
    refine ord_price hf (by positivity) hn (by norm_num) (hSo k) ⟨a, fun x hx => hx.1.1.le⟩
      ⟨b, fun x hx => hx.1.2.le⟩ fun α β hαβ hin hout => ?_
    have h2 := hpiece D f hf hD α β (M * (1 / 2) ^ k) hαβ
      (monoPiece_mono hp fun x hx => (hin hx).1)
      (hQ _ _ _ (fun x hx => (hin hx).1) ordConnected_Ioo hPf) (fun x hx => (hin hx).2.2)
      (fun x hx y hy => by
        have h3 := (hin hx).2.2
        have h4 := (hin hy).2.1
        rw [pow_succ] at h4
        linarith)
    refine h2.weaken hf subset_rfl (by norm_num) le_rfl ?_
    have h3 : β - α ≤ b - a := by
      rcases hαβ.eq_or_lt with h | h
      · linarith
      · have h4 := (Ioo_subset_Ioo_iff h).1 fun x hx => (hin hx).1
        linarith [h4.1, h4.2]
    have h4 : 0 ≤ β - α := by linarith
    gcongr
  -- the rest
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < P ^ κ / P by positivity)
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
  have hSd : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j → Disjoint (S i) (S j) := by
    have hlt : ∀ i j, i < j → Disjoint (S i) (S j) := fun i j hij => disjoint_left.2
      fun x hx hy => by
        have h1 : M * (1 / 2) ^ j ≤ M * (1 / 2) ^ (i + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hM0.le
        linarith [hx.2.1, hy.2.2]
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    exacts [hlt i j h, (hlt j i h).symm]
  have key := (Price.sum hf hn (by norm_num) (Finset.range m) (fun k _ => hlevel k) hSd).disj hf
    (htal ((measurableSet_Ioo (a := a) (b := b)).diff hUm) le_rfl) disjoint_sdiff_right
  have hUs : U ⊆ Ioo a b := iUnion₂_subset fun k _ x hx => hx.1
  change Price D f n (U ∪ (Ioo a b \ U)) (U ∪ (Ioo a b \ U)) _ _ at key
  rw [union_sdiff_cancel hUs] at key
  refine key.weaken hf subset_rfl (by norm_num) le_rfl ?_
  have h1 : ∑ k ∈ Finset.range m, C * P ^ κ * ρ ^ k ≤
      C * P ^ κ * (1 / (1 - ρ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    gcongr
    linarith [pow_nonneg hρ0.le m]
  have h2 : (n : ℝ) * (tailLaw f).real (Ioo a b \ U) ≤ P ^ κ := by
    calc _ ≤ (n : ℝ) * (M * (1 / 2) ^ m * (b - a)) := by gcongr
      _ = (1 / 2) ^ m * P := by rw [hP]; ring
      _ ≤ _ := hm.le
  calc _ ≤ C * P ^ κ * (1 / (1 - ρ)) + P ^ κ := add_le_add h1 h2
    _ = _ := by ring

theorem few_price (hκ : 2 / 3 < κ) (hκ1 : κ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (D : Set ℝ) (f : ℝ → ℝ), Density f → IsDomain f D → ∀ a b M : ℝ, a ≤ b → MonoPiece f a b →
      (∀ x ∈ Ioo a b, f x ≤ M) →
        Price D f n (Ioo a b) (Ioo a b) (C * (n * ((b - a) * M)) ^ κ) 3 := by
  obtain ⟨C, hC, h⟩ := few_price' (Q := fun _ _ => True) (by linarith) hκ1
    (fun _ _ _ _ _ _ => trivial) (by
      obtain ⟨C, hC, h⟩ := flat_price hκ hκ1
      exact ⟨C, hC, h.mono fun n h D f hf hD u w hg _ => h D f hf hD.interval u w hg⟩)
  exact ⟨C, hC, h.mono fun n h D f hf hD a b M hab hp => h D f hf hD a b M hab hp trivial⟩

end TameBins.Sure

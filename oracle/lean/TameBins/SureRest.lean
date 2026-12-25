module

public import TameBins.SureSharp
import Mathlib.Tactic

/-!
# The rest of the line

The short pieces of an `Exhaustion` meet few bins together, off a rare event: `rest_few`. The pieces
may overlap. For each `n` finitely many of them are enough, and of these one can take a part that
covers each point at most twice (`thin_cover`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (tailLaw meets meets_union)
open TameBins.Few (law_le monoPiece_mono)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {η : ℝ} {W F : Finset (ℝ × ℝ)} {S : ℕ → ℝ × ℝ}
  {M : ℕ → ℝ}

/-- Finitely many sets whose supports overlap. -/
theorem Price.overlap {ι : Type*} (hf : Density f) (s : Finset ι) {S T : ι → Set ℝ} {c : ι → ℝ}
    {M M' : ℝ} (h : ∀ i ∈ s, Price D f n (S i) (T i) (c i) M)
    (hT : ∀ x, ∑ i ∈ s, wt (T i) M x ≤ M') :
    Price D f n (⋃ i ∈ s, S i) univ (∑ i ∈ s, c i) M' := by
  classical
  have := hf.prob_samples n
  have := hf.tail
  have h' (i) : ∃ U : (Fin n → ℝ) → ℝ, i ∈ s → MeasurableSet (T i) ∧ Integrable U (samples f n) ∧
      (∀ X, 0 ≤ U X) ∧ ∫ X, U X ∂samples f n ≤ c i ∧ Local n (T i) M U ∧
      (samples f n).real {X | ¬AtMost D f (S i) (U X) X} ≤ ((n : ℝ) ^ 2)⁻¹ * ∫ x, wt (T i) M x ∂tailLaw f := by
    by_cases hi : i ∈ s
    · obtain ⟨t1, U, a⟩ := h i hi
      exact ⟨U, fun _ => ⟨t1, a⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose U hU using h'
  refine ⟨.univ, fun X => ∑ i ∈ s, U i X, integrable_finsetSum _ fun i hi => (hU i hi).2.1,
    fun X => Finset.sum_nonneg fun i hi => (hU i hi).2.2.1 X, ?_, fun i X Y hXY => ?_, ?_⟩
  · rw [integral_finsetSum _ fun i hi => (hU i hi).2.1]
    exact Finset.sum_le_sum fun i hi => (hU i hi).2.2.2.1
  · have h1 := Finset.sum_le_sum fun j hj => (hU j hj).2.2.2.2.1 i X Y hXY
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (hT (X i)) (hT (Y i))) (cut_nonneg n)
    simp only [wt, indicator_univ] at h2 ⊢
    linarith
  · have h1 : {X | ¬AtMost D f (⋃ i ∈ s, S i) (∑ i ∈ s, U i X) X} ⊆
        ⋃ i ∈ s, {X | ¬AtMost D f (S i) (U i X) X} := by
      intro X hX
      by_contra h2
      simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_not] at h2
      exact hX (AtMost.sum s h2)
    refine (measureReal_mono h1 (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun i hi => (hU i hi).2.2.2.2.2).trans ?_))
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun i hi => wt_int hf (hU i hi).1 M]
    refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun i hi =>
      wt_int hf (hU i hi).1 M) (wt_int hf .univ M') fun x => ?_) (by positivity)
    simpa [wt] using hT x

/-- A finite set of intervals has a part with the same union that covers each point at most twice. -/
theorem thin_cover {ι : Type*} (s : Finset ι) (a b : ι → ℝ) : ∃ t ⊆ s,
    (⋃ i ∈ t, Ioo (a i) (b i)) = ⋃ i ∈ s, Ioo (a i) (b i) ∧
      ∀ x, ∑ i ∈ t, (Ioo (a i) (b i)).indicator (fun _ => (1 : ℝ)) x ≤ 2 := by
  classical
  let P (t : Finset ι) : Prop := t ⊆ s ∧ (⋃ i ∈ t, Ioo (a i) (b i)) = ⋃ i ∈ s, Ioo (a i) (b i)
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (s.powerset.filter P) Finset.card
    ⟨s, by simp [P]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at ht hmin
  refine ⟨t, ht.1, ht.2.2, fun x => ?_⟩
  by_contra! hx
  set r := t.filter fun i => x ∈ Ioo (a i) (b i) with hr
  have h1 : ∑ i ∈ t, (Ioo (a i) (b i)).indicator (fun _ => (1 : ℝ)) x = r.card := by
    simp only [indicator_apply]; rw [Finset.sum_boole]
  rw [h1] at hx
  have h2 : 2 < r.card := by exact_mod_cast hx
  have hne : r.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i, hi, hi'⟩ := Finset.exists_min_image r a hne
  obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image r b hne
  obtain ⟨k, hk, hk'⟩ : ∃ k ∈ r, k ∉ ({i, j} : Finset ι) := by
    by_contra! h3
    have := Finset.card_le_card (show r ⊆ {i, j} from h3)
    have := Finset.card_le_two (a := i) (b := j)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
  have hmem (l) (hl : l ∈ r) : l ∈ t ∧ a l < x ∧ x < b l := by
    simpa [hr] using hl
  have hsub : (⋃ l ∈ t.erase k, Ioo (a l) (b l)) = ⋃ l ∈ t, Ioo (a l) (b l) := by
    refine (biUnion_mono (fun l hl => Finset.mem_of_mem_erase hl) fun _ _ => subset_rfl).antisymm ?_
    refine iUnion₂_subset fun l hl y hy => ?_
    by_cases h3 : l = k
    · subst h3
      rcases le_total y x with h4 | h4
      · exact mem_iUnion₂.2 ⟨i, Finset.mem_erase.2 ⟨fun h => hk'.1 h.symm, (hmem i hi).1⟩,
          (hi' l hk).trans_lt hy.1, h4.trans_lt (hmem i hi).2.2⟩
      · exact mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨fun h => hk'.2 h.symm, (hmem j hj).1⟩,
          (hmem j hj).2.1.trans_le h4, hy.2.trans_le (hj' l hk)⟩
    · exact mem_iUnion₂.2 ⟨l, Finset.mem_erase.2 ⟨h3, hl⟩, hy⟩
  have h3 := hmin (t.erase k) ⟨(Finset.erase_subset _ _).trans ht.1,
    (Finset.erase_subset _ _).trans ht.1, hsub.trans ht.2.2⟩
  have h4 := Finset.card_erase_lt_of_mem (hmem k hk).1
  omega

/-- **The price of a monotone piece** of a density in the class. -/
theorem mono_price (hf : Shape f) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ D, IsDomain f D →
    ∀ a b M : ℝ, a ≤ b → MonoPiece f a b → (∀ x ∈ Ioo a b, f x ≤ M) →
      Price D f n (Ioo a b) (Ioo a b) (C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ)) 3 := by
  classical
  have hd := hf.density
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨C, hC, h⟩ := few_price' (Q := fun g S => g = f ∧ Bent f S) (by norm_num) (by norm_num)
    (fun g S S' h1 h2 h3 => ⟨h3.1, h3.2.mono h1 h2⟩) (sharp_flats hd)
  refine ⟨(Z.card + 1) * C, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h hn D hD
  -- induction on the number of points in the interval
  have key : ∀ k : ℕ, ∀ a b M : ℝ, a ≤ b → MonoPiece f a b → (∀ x ∈ Ioo a b, f x ≤ M) →
      (Z.filter (· ∈ Ioo a b)).card ≤ k →
      Price D f n (Ioo a b) (Ioo a b) ((k + 1) * (C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ))) 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a b M hab hp hM hk
      have hP0 : 0 ≤ C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ) := by
        refine mul_nonneg hC.le (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg n) ?_) _)
        rcases hab.eq_or_lt with rfl | h1
        · simp
        · have h2 : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
          exact mul_nonneg (by linarith) ((hp.pos _ h2).le.trans (hM _ h2))
      by_cases h0 : ∀ z ∈ Z, z ∉ Ioo a b
      · have hB : Bent f (Ioo a b) := by
          rcases hab.eq_or_lt with rfl | h1
          · rw [Ioo_self]; exact .inl ⟨convex_empty, by simp⟩
          · rcases hZ a b h1 h0 with h2 | ⟨c, -, h2⟩ | h2
            · have h3 : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
              exact absurd (h2 _ h3) (hp.pos _ h3).ne'
            · exact .inl ((convexOn_const c (convex_Ioo a b)).congr fun x hx => (h2 x hx).symm)
            · exact h2.convex
        refine (h D f hd hD a b M hab hp ⟨rfl, hB⟩ hM).weaken hd subset_rfl (by norm_num) le_rfl ?_
        exact le_mul_of_one_le_left hP0 (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
      · push Not at h0
        obtain ⟨z, hz, hz1⟩ := h0
        set A₁ := Z.filter (· ∈ Ioo a z)
        set A₂ := Z.filter (· ∈ Ioo z b)
        have hcard : A₁.card + A₂.card + 1 ≤ k := by
          refine le_trans ?_ hk
          have d1 : Disjoint A₁ A₂ := Finset.disjoint_left.2 fun x hx hy => by
            simp only [A₁, A₂, Finset.mem_filter, mem_Ioo] at hx hy; linarith [hx.2.2, hy.2.1]
          rw [← Finset.card_union_of_disjoint d1, ← Finset.card_insert_of_notMem (a := z) (by
            simp [A₁, A₂])]
          refine Finset.card_le_card fun x hx => ?_
          simp only [A₁, A₂, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, mem_Ioo] at hx ⊢
          rcases hx with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact ⟨hz, hz1⟩
          · exact ⟨h1, h2, h3.trans hz1.2⟩
          · exact ⟨h1, hz1.1.trans h2, h3⟩
        have hM0 : 0 ≤ M := (hp.pos z hz1).le.trans (hM z hz1)
        have s1 : Ioo a z ⊆ Ioo a b := Ioo_subset_Ioo_right hz1.2.le
        have s2 : Ioo z b ⊆ Ioo a b := Ioo_subset_Ioo_left hz1.1.le
        have p1 := ih _ (by omega) a z M hz1.1.le (monoPiece_mono hp s1) (fun x hx => hM x (s1 hx))
          (le_refl A₁.card)
        have p2 := ih _ (by omega) z b M hz1.2.le (monoPiece_mono hp s2) (fun x hx => hM x (s2 hx))
          (le_refl A₂.card)
        refine ((p1.disj hd p2 (disjoint_left.2 fun x hx hy => hx.2.not_gt hy.1)).union_null hd
          (S' := {z}) ?_).mono hd (fun x hx => ?_) measurableSet_Ioo
            (wt_mono (union_subset s1 s2) (by norm_num) le_rfl) ?_
        · filter_upwards [compl_mem_ae_iff.2 (measure_singleton z)] with x hx hx' using (hx hx').elim
        · rcases lt_trichotomy x z with h1 | h1 | h1
          exacts [.inl (.inl ⟨hx.1, h1⟩), .inr h1, .inl (.inr ⟨h1, hx.2⟩)]
        · have q1 : C * (n * ((z - a) * M)) ^ (2 / 3 : ℝ) ≤ C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ) := by
            have := hz1.1; have := hz1.2
            have : 0 ≤ z - a := by linarith
            gcongr
          have q2 : C * (n * ((b - z) * M)) ^ (2 / 3 : ℝ) ≤ C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ) := by
            have := hz1.1; have := hz1.2
            have : 0 ≤ b - z := by linarith
            gcongr
          have q3 : (A₁.card : ℝ) + A₂.card + 1 ≤ k := by exact_mod_cast hcard
          calc _ ≤ ((A₁.card : ℝ) + 1) * (C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ)) +
                ((A₂.card : ℝ) + 1) * (C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ)) := by gcongr
            _ = ((A₁.card : ℝ) + A₂.card + 1 + 1) * (C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ)) := by ring
            _ ≤ _ := by gcongr
  intro a b M hab hp hM
  rw [mul_assoc]
  exact key Z.card a b M hab hp hM (Finset.card_filter_le _ _)

/-- Finitely many of the sets have all but a small part of the mass. -/
theorem finite_part (hf : Density f) {I : ℕ → Set ℝ} (hI : ∀ k, MeasurableSet (I k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ m : ℕ, (tailLaw f).real ((⋃ k, I k) \ ⋃ k ∈ Finset.range m, I k) ≤ ε := by
  have := hf.tail
  have h1 := tendsto_measure_iInter_atTop (μ := tailLaw f)
    (s := fun m : ℕ => (⋃ k, I k) \ ⋃ k ∈ Finset.range m, I k)
    (fun m => ((MeasurableSet.iUnion hI).diff (Finset.measurableSet_biUnion _ fun k _ =>
      hI k)).nullMeasurableSet)
    (fun i j hij => sdiff_subset_sdiff_right (biUnion_mono (Finset.range_mono hij) fun _ _ =>
      subset_rfl)) ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ m : ℕ, ((⋃ k, I k) \ ⋃ k ∈ Finset.range m, I k) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hx 0).1
    exact (mem_iInter.1 hx (k + 1)).2 (mem_iUnion₂.2 ⟨k, Finset.mem_coe.2 (Finset.mem_range.2
      (by omega)), hk⟩)
  rw [h2, measure_empty] at h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨m, hm⟩ := (h3.eventually_lt_const (show (0 : ℝ≥0∞).toReal < ε by simpa)).exists
  exact ⟨m, hm.le⟩

theorem scal_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C + (n : ℝ) ^ (16 / 25 : ℝ) ≤ ε * scal n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (rpow_dom (show (0 : ℝ) < 2 / 3 by norm_num) C
    (half_pos hε)), tendsto_natCast_atTop_atTop.eventually
      (rpow_dom (show (16 / 25 : ℝ) < 2 / 3 by norm_num) 1 (half_pos hε))] with n h1 h2
  rw [Real.rpow_zero, mul_one] at h1
  rw [scal]; linarith

/-- **The short pieces meet few bins.** The constant depends only on `f`. -/
theorem rest_few (hf : Shape f) : ∃ C : ℝ, 0 < C ∧ ∀ D, IsDomain f D → ∀ (η : ℝ)
    (W F : Finset (ℝ × ℝ)) (S : ℕ → ℝ × ℝ) (M : ℕ → ℝ), 0 < η → Exhaustion f η W F S M →
      AllBut f fun n X => AtMost D f (⋃ k, Ioo (S k).1 (S k).2) (C * η * scal n) X := by
  classical
  have hd := hf.density
  obtain ⟨C, hC, h⟩ := mono_price hf
  refine ⟨4 * C + 1, by positivity, fun D hD η W F S M hη hE => ?_⟩
  have key : ∀ᶠ n : ℕ in atTop, Price D f n (⋃ k, Ioo (S k).1 (S k).2) univ (C * η * scal n + 1) 7 := by
    filter_upwards [h, eventually_gt_atTop 0] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨m, hm⟩ := finite_part hd (I := fun k => Ioo (S k).1 (S k).2)
      (fun _ => measurableSet_Ioo) (show 0 < 1 / (n : ℝ) by positivity)
    obtain ⟨t, -, ht1, ht2⟩ := thin_cover (Finset.range m) (fun k => (S k).1) fun k => (S k).2
    have p1 := Price.overlap (D := D) (n := n) (M' := 6) hd t (fun k _ => h D hD _ _ _ (hE.piece k).1
      (hE.piece k).2.1 (hE.piece k).2.2) fun x => by
        have h1 := ht2 x
        have h2 (k) : wt (Ioo (S k).1 (S k).2) 3 x =
            3 * (Ioo (S k).1 (S k).2).indicator (fun _ => (1 : ℝ)) x := by
          simp only [wt, indicator_apply]; split_ifs <;> norm_num
        simp only [h2]
        rw [← Finset.mul_sum]; linarith
    set U := ⋃ k, Ioo (S k).1 (S k).2
    have hUm : MeasurableSet (U \ ⋃ k ∈ Finset.range m, Ioo (S k).1 (S k).2) :=
      (MeasurableSet.iUnion fun _ => measurableSet_Ioo).diff
        (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo)
    have p2 := (price_tally hd D hn hUm).mono hd subset_rfl .univ
      (wt_mono (subset_univ _) zero_le_one le_rfl) (c' := 1) (by
        rw [le_div_iff₀ hn0] at hm; linarith)
    refine (p1.union hd p2).weaken hd ?_ (by norm_num) (by norm_num) ?_
    · intro x hx
      by_cases hx' : x ∈ ⋃ k ∈ Finset.range m, Ioo (S k).1 (S k).2
      · rw [← ht1] at hx'; exact .inl hx'
      · exact .inr ⟨hx, hx'⟩
    · have h0 (k) : 0 ≤ ((S k).2 - (S k).1) * M k :=
        mul_nonneg (sub_nonneg.2 (hE.piece k).1) (hE.bound k)
      have h1 (k) : (n * (((S k).2 - (S k).1) * M k)) ^ (2 / 3 : ℝ) =
          scal n * (((S k).2 - (S k).1) * M k) ^ (2 / 3 : ℝ) := Real.mul_rpow hn0.le (h0 k)
      simp only [h1]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have h2 := (hE.summable.sum_le_tsum t fun k _ => Real.rpow_nonneg (h0 k) _).trans hE.small
      have h3 := scal_pos hn
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C * scal n by positivity)
      linarith
  refine (Price.allBut hd (by norm_num) key).mono hd ?_
  filter_upwards [scal_small 4 hη] with n hn X hX
  exact hX.mono subset_rfl (by linarith)

end TameBins.Sure

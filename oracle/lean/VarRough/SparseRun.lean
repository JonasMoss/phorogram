module

public import CountClt.RunProb
import Mathlib.Tactic

/-! # Rows where only some blocks are good

`run_prob` of CountClt asks for the event of the cut in all blocks of a row. For a density in H¹
only most of the blocks are good. Here the good blocks may be spread out (`sparse_run`). If at most
one block in twelve is bad, a row of k blocks has no cut with probability at most C exp(-c√k)
(`mostly_run`). The cut serves two configurations with the same data in the row. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open OracleCount.AlmostSure OracleCount.CLT

variable {f : ℝ → ℝ} {n : ℕ} {b p : ℝ}

/-- **Spread out blocks.** The blocks [c i, d i) lie in disjoint slots [u i, v i) with a margin of
q/T on both sides. -/
theorem sparse_run (h : H1Density f) [IsProbabilityMeasure (densLaw f)] :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ D : ℝ, 0 ≤ D → ∃ A α : ℝ, 0 < A ∧ 0 < α ∧ ∀ b p : ℝ, 0 < b → 0 ≤ p →
      ∀ n : ℕ, 0 < n → ∀ {ι : Type} [Fintype ι] (G : ι → Set Batch) (u c d v : ι → ℝ) (q a₀ b₀ : ℝ),
      0 ≤ q → (∀ i, 0 ≤ a₀ ∧ a₀ ≤ u i ∧ u i ≤ c i ∧ d i ≤ v i ∧ v i ≤ b₀ ∧ b₀ ≤ 1) →
      (∀ i, IsBlock n b (c i) (d i)) →
      (∀ i, q ≤ (n:ℝ)^(1/3:ℝ)*(c i-u i) ∧ q ≤ (n:ℝ)^(1/3:ℝ)*(v i-d i)) →
      (Pairwise fun i j => Disjoint (Ico (u i) (v i)) (Ico (u j) (v j))) →
      (∀ i, MeasurableSet[countField (Ico (c i) (d i))] (G i)) →
      (∀ i, p ≤ (poissonSample (densLaw f) n).real (G i)) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f →
        (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (W W' : Ω → Batch), HasCounts Q W (densLaw f) n → HasCounts Q W' ν n →
        (∀ ω S, MeasurableSet S → S ⊆ Ico a₀ b₀ → countIn S (W' ω) = countIn S (W ω)) →
        Q.real {ω | ∀ i, ¬ (W ω ∈ G i ∧ Guard f n B₀ (c i) (d i) (W ω) ∧
          Guard f n B₀ (c i) (d i) (W' ω))} ≤
          (1 - p/2)^Fintype.card ι + Fintype.card ι*(A*Real.exp (-(α*q))) := by
  classical
  obtain ⟨Λ, hΛ, hT⟩ := noise_tails h
  have hκ := tailRate_pos hΛ
  have hc1 := tailConst_one hΛ
  have hlog : 0 ≤ Real.log (8*tailConst Λ) := Real.log_nonneg (by linarith)
  refine ⟨Real.log (8*tailConst Λ)/tailRate Λ, by positivity, fun D hD0 =>
    ⟨8*tailConst Λ*Real.exp (2*tailRate Λ*D), tailRate Λ/2, by positivity, by positivity, ?_⟩⟩
  set B := Real.log (8*tailConst Λ)/tailRate Λ
  have hB : 0 ≤ B := by positivity
  have hB' : 2*tailConst Λ*Real.exp (-(tailRate Λ*(B - 2*0))) ≤ 1/4 := by
    have h2 : tailRate Λ*(B - 2*0) = Real.log (8*tailConst Λ) := by
      simp only [B]; field_simp; ring
    rw [h2, Real.exp_neg, Real.exp_log (by linarith)]
    apply le_of_eq; field_simp; norm_num
  intro b p hb hp n hn ι _ G u c d v q a₀ b₀ hq hpos hbl hgap hd hG hL ν _ hν hD Ω _ Q _ W W'
    hW hW' heq
  have hself : densLaw f ≤ 2 • densLaw f := by
    rw [two_smul]; exact Measure.le_add_right le_rfl
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set P := poissonSample (densLaw f) n
  have hcd i : c i < d i := (hbl i).lt hb
  -- near events
  have near i := near_event (G := fun _ c' d' => if c' = c i ∧ d' = d i then G i else ∅)
    (u := u i) (c := c i) (d := d i) (v := v i) (fun c' d' _ => by
      split_ifs with h1
      · rw [h1.1, h1.2]; exact hG i
      · exact @MeasurableSet.empty _ (countField _)) hp hB' (densLaw f) (fun x y h1 h2 h3 => by
      obtain ⟨E, e1, e2, e3⟩ := hT (densLaw f) hself n hn 0 (fun x _ => by simp) x y h1 h2 h3 B 0
      refine ⟨E, e1, by simpa using e2, fun w hw s hs => ?_⟩
      have := e3 w hw s hs
      exact ⟨this.1 (mul_nonneg hT0.le (by linarith [hs.1])),
        this.2 (mul_nonneg hT0.le (by linarith [hs.2]))⟩)
    ((hpos i).1.trans (hpos i).2.1) (hpos i).2.2.1 (hcd i).le (hpos i).2.2.2.1
    ((hpos i).2.2.2.2.1.trans (hpos i).2.2.2.2.2) (hbl i) (by simpa using hL i)
  choose N mN pN cN using near
  -- far events
  let β := 2*tailConst Λ*Real.exp (-(tailRate Λ*(q/2 - 2*D)))
  have far (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ ≤ 2 • densLaw f)
      (hD' : ∀ x ∈ Icc (0:ℝ) 1,
        |ρ.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D)
      (V : Ω → Batch) (hV : HasCounts Q V ρ n) (i : ι) : ∃ F : Set Ω, Q.real F ≤ β + β ∧
        ∀ ω ∉ F, (∀ s, 0 ≤ s → q ≤ T*(c i-s) → |noise f n (V ω) s (c i)| ≤ B + T*(c i-s)) ∧
          ∀ s, s ≤ 1 → q ≤ T*(s-d i) → |noise f n (V ω) (d i) s| ≤ B + T*(s-d i) := by
    have hc0 : 0 ≤ c i := (hbl i).1
    have hd1 : d i ≤ 1 := (hbl i).2.1
    have hi := (hcd i).le
    obtain ⟨E, e1, e2, e3⟩ := hT ρ hρ n hn D hD' 0 (c i) le_rfl hc0 (hi.trans hd1) B q
    obtain ⟨F, f1, f2, f3⟩ := hT ρ hρ n hn D hD' (d i) 1 (hc0.trans hi) hd1 le_rfl B q
    have hle : 2*tailConst Λ*Real.exp (-(tailRate Λ*(B + q/2 - 2*D))) ≤ β := by
      simp only [β]; gcongr; linarith
    have tr {E : Set Batch} {x y : ℝ} (hs : Ico x y ⊆ Ico (0:ℝ) 1)
        (hE : MeasurableSet[countField (Ico x y)] E) :
        Q.real (V ⁻¹' E) = (poissonSample ρ n).real E := by
      simp only [Measure.real]; rw [hV.2 E (countField_mono hs _ hE)]
    refine ⟨V ⁻¹' E ∪ V ⁻¹' F, (measureReal_union_le _ _).trans (add_le_add ?_ ?_),
      fun ω hω => ⟨fun s h0 hs => ?_, fun s h1 hs => ?_⟩⟩
    · rw [tr (Ico_subset_Ico_right (hi.trans hd1)) e1]; exact e2.trans hle
    · rw [tr (Ico_subset_Ico_left (hc0.trans hi)) f1]; exact f2.trans hle
    · refine (e3 _ (fun h' => hω (Or.inl h')) s ⟨h0, ?_⟩).2 hs
      have : 0 ≤ T*(c i - s) := hq.trans hs
      nlinarith [nonneg_of_mul_nonneg_right this hT0]
    · refine (f3 _ (fun h' => hω (Or.inr h')) s ⟨?_, h1⟩).1 hs
      have : 0 ≤ T*(s - d i) := hq.trans hs
      nlinarith [nonneg_of_mul_nonneg_right this hT0]
  choose F₁ p1 c1 using far (densLaw f) hself (fun x _ => by simpa using hD0) W hW
  choose F₂ p2 c2 using far ν hν hD W' hW'
  have hsub : {ω | ∀ i, ¬ (W ω ∈ G i ∧ Guard f n B (c i) (d i) (W ω) ∧
      Guard f n B (c i) (d i) (W' ω))} ⊆ W ⁻¹' (⋂ i, (N i)ᶜ) ∪ ⋃ i, (F₁ i ∪ F₂ i) := by
    intro ω hω
    by_contra hno
    simp only [mem_union, mem_preimage, mem_iInter, mem_compl_iff, mem_iUnion, not_or, not_forall,
      not_not, not_exists] at hno
    obtain ⟨⟨i, hm⟩, hF⟩ := hno
    obtain ⟨g1, g2, g3⟩ := cN i _ hm
    obtain ⟨-, o1, o2, o3, o4, -⟩ := hpos i
    have guard (V : Batch) (hVe : ∀ S, MeasurableSet S → S ⊆ Ico a₀ b₀ →
          countIn S V = countIn S (W ω))
        (hV : (∀ s, 0 ≤ s → q ≤ T*(c i-s) → |noise f n V s (c i)| ≤ B + T*(c i-s)) ∧
          ∀ s, s ≤ 1 → q ≤ T*(s-d i) → |noise f n V (d i) s| ≤ B + T*(s-d i)) :
        Guard f n B (c i) (d i) V := by
      refine ⟨fun s h0 hs => ?_, fun s hs h1 => ?_⟩
      · by_cases hu : u i ≤ s
        · rw [noise_congr hVe (Ico_subset_Ico (o1.trans hu) ((hcd i).le.trans (o3.trans o4)))]
          exact g2 s ⟨hu, hs⟩
        · exact hV.1 s h0 ((hgap i).1.trans (mul_le_mul_of_nonneg_left
            (by linarith [not_le.mp hu]) hT0.le))
      · by_cases hu : s ≤ v i
        · rw [noise_congr hVe (Ico_subset_Ico (o1.trans (o2.trans (hcd i).le)) (hu.trans o4))]
          exact g3 s ⟨hs, hu⟩
        · exact hV.2 s h1 ((hgap i).2.trans (mul_le_mul_of_nonneg_left
            (by linarith [not_le.mp hu]) hT0.le))
    exact hω i ⟨by simpa using g1, guard _ (fun _ _ _ => rfl) (c1 i ω (hF i).1),
      guard _ (heq ω) (c2 i ω (hF i).2)⟩
  have hA i : Ico (u i) (v i) ⊆ Ico (0:ℝ) 1 :=
    Ico_subset_Ico ((hpos i).1.trans (hpos i).2.1) ((hpos i).2.2.2.2.1.trans (hpos i).2.2.2.2.2)
  have hind : P.real (⋂ i, (N i)ᶜ) ≤ (1 - p/2)^Fintype.card ι := by
    have e := (field_iIndep (densLaw f) n hd).meas_iInter fun i => (mN i).compl
    have h2 i : P.real (N i)ᶜ = 1 - P.real (N i) :=
      probReal_compl_eq_one_sub (countField_le _ _ (mN i))
    have e' : P.real (⋂ i, (N i)ᶜ) = ∏ i, P.real (N i)ᶜ := by
      simp only [Measure.real]; rw [e, ENNReal.toReal_prod]
    rw [e']
    refine (Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg)
      fun i _ => (h2 i).trans_le (sub_le_sub_left (pN i) 1)).trans ?_
    simp
  have h1 : Q.real (W ⁻¹' (⋂ i, (N i)ᶜ)) ≤ (1 - p/2)^Fintype.card ι := by
    refine le_trans (le_of_eq ?_) hind
    simp only [Measure.real]
    rw [hW.2 _ (@MeasurableSet.iInter _ _ (countField _) _ _
      fun i => (countField_mono (hA i) _ (mN i)).compl)]
  have h2 : Q.real (⋃ i, (F₁ i ∪ F₂ i)) ≤ ∑ _i : ι, 4*β :=
    (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ =>
      (measureReal_union_le _ _).trans (by linarith [p1 i, p2 i]))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add h1 ?_))
  refine h2.trans (le_of_eq ?_)
  have e : Real.exp (-(tailRate Λ*(q/2 - 2*D))) =
      Real.exp (2*tailRate Λ*D)*Real.exp (-(tailRate Λ/2*q)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, β]
  rw [e]; ring

/-- The numbers for `mostly_run`. -/
theorem mostly_numbers {p α A : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hα : 0 < α) (hA : 0 ≤ A) {k M : ℕ}
    (h1 : k.sqrt ≤ 6*M + 5) (h2 : M ≤ k.sqrt) :
    (1 - p/2)^M + M*(A*Real.exp (-(α*k.sqrt))) ≤
      (Real.exp p + 2*A/α*Real.exp α) * Real.exp (-(min (p/12) (α/2)*√k)) := by
  set q := k.sqrt
  have hq : √(k:ℝ) ≤ q + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : k ≤ (q+1)^2 := by have := Nat.lt_succ_sqrt' k; exact this.le
    exact_mod_cast this
  have hM : (q:ℝ) ≤ 6*M + 5 := by exact_mod_cast h1
  have hMq : (M:ℝ) ≤ q := by exact_mod_cast h2
  have hk := Real.sqrt_nonneg (k:ℝ)
  have h1 : (1 - p/2)^M ≤ Real.exp p * Real.exp (-(min (p/12) (α/2)*√k)) := by
    have h2 : 1 - p/2 ≤ Real.exp (-(p/2)) := by linarith [Real.add_one_le_exp (-(p/2))]
    refine (pow_le_pow_left₀ (by linarith) h2 M).trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (min_le_left (p/12) (α/2)) hk
    nlinarith
  have h3 : (M:ℝ)*(A*Real.exp (-(α*q))) ≤
      2*A/α*Real.exp α * Real.exp (-(min (p/12) (α/2)*√k)) := by
    have h4 : α*q/2 ≤ Real.exp (α*q/2) := by linarith [Real.add_one_le_exp (α*q/2)]
    have h5 : (M:ℝ) ≤ 2/α*Real.exp (α*q/2) := by
      refine hMq.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
    calc _ ≤ 2/α*Real.exp (α*q/2)*(A*Real.exp (-(α*q))) := by gcongr
      _ = 2*A/α*Real.exp (α*q/2 + -(α*q)) := by rw [Real.exp_add]; ring
      _ ≤ 2*A/α*Real.exp (α + -(min (p/12) (α/2)*√k)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have := mul_le_mul_of_nonneg_right (min_le_right (p/12) (α/2)) hk
        nlinarith
      _ = _ := by rw [Real.exp_add]; ring
  linarith

/-- If at most one number in twelve below k is bad, then at least ⌊q/6⌋ of the ⌊q/3⌋ slots of 3q
numbers, q = ⌊√k⌋, have a good number in their middle third. -/
theorem exists_slots {k : ℕ} (bad : Finset ℕ) (hbad : 12*bad.card ≤ k) :
    ∃ (S : Finset ℕ) (j : ℕ → ℕ), k.sqrt ≤ 6*S.card + 5 ∧ S.card ≤ k.sqrt ∧
      ∀ i ∈ S, 3*k.sqrt*(i+1) ≤ k ∧ j i ∉ bad ∧ 3*k.sqrt*i + k.sqrt ≤ j i ∧
        j i < 3*k.sqrt*i + 2*k.sqrt := by
  classical
  set q := k.sqrt
  have hq1 : q*q ≤ k := Nat.sqrt_le k
  have hq2 : k < (q+1)*(q+1) := Nat.lt_succ_sqrt k
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · exact ⟨∅, id, by simp [h0], by simp, by simp⟩
  let mid (i : ℕ) : Finset ℕ := Finset.Ico (3*q*i + q) (3*q*i + 2*q)
  let U := (Finset.range (q/3)).filter fun i => mid i ⊆ bad
  let S := (Finset.range (q/3)).filter fun i => ¬ mid i ⊆ bad
  have hS i (hi : i ∈ S) : ∃ j, j ∈ mid i ∧ j ∉ bad :=
    Finset.not_subset.mp (Finset.mem_filter.mp hi).2
  choose! j hj1 hj2 using hS
  have hU : U.card*q ≤ bad.card := by
    have hdis : (U : Set ℕ).PairwiseDisjoint mid := by
      have key {i i' : ℕ} (h : i < i') : Disjoint (mid i) (mid i') := by
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        rw [Finset.mem_Ico] at h1 h2
        have : 3*q*(i+1) ≤ 3*q*i' := Nat.mul_le_mul_left _ h
        rw [mul_add] at this; omega
      intro i _ i' _ hne
      rcases lt_or_gt_of_ne hne with h | h
      exacts [key h, (key h).symm]
    calc U.card*q = ∑ i ∈ U, (mid i).card := by
          rw [Finset.sum_congr rfl fun i _ => show (mid i).card = q by
            simp only [mid, Nat.card_Ico]; omega]
          simp
      _ = (U.biUnion mid).card := (Finset.card_biUnion hdis).symm
      _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.mpr fun i hi =>
          (Finset.mem_filter.mp hi).2)
  have hU' : 12*U.card ≤ q + 2 := by
    by_contra! h1
    have h2 : (q+3)*q ≤ 12*U.card*q := Nat.mul_le_mul_right _ h1
    nlinarith
  have hcard : U.card + S.card = q/3 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range (q/3)) fun i => mid i ⊆ bad
    simpa using this
  refine ⟨S, j, by omega, by omega, fun i hi => ?_⟩
  have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have h2 := Finset.mem_Ico.mp (hj1 i hi)
  refine ⟨?_, hj2 i hi, h2.1, h2.2⟩
  have h3 : 3*(i+1) ≤ q := by omega
  calc _ = q*(3*(i+1)) := by ring
    _ ≤ q*q := Nat.mul_le_mul_left _ h3
    _ ≤ k := hq1

/-- **A row where at most one block in twelve is bad.** -/
theorem mostly_run (h : H1Density f) [IsProbabilityMeasure (densLaw f)] :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ D b p : ℝ, 0 ≤ D → 0 < b → 0 < p → p ≤ 1 →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ (G : ℝ → ℝ → Set Batch) (k : ℕ) (y : ℕ → ℝ)
      (bad : Finset ℕ), 12*bad.card ≤ k → (∀ j < k, IsBlock n b (y j) (y (j+1))) →
      (∀ j < k, j ∉ bad → MeasurableSet[countField (Ico (y j) (y (j+1)))] (G (y j) (y (j+1)))) →
      (∀ j < k, j ∉ bad → p ≤ (poissonSample (densLaw f) n).real (G (y j) (y (j+1)))) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f →
        (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (W W' : Ω → Batch), HasCounts Q W (densLaw f) n → HasCounts Q W' ν n →
        (∀ ω S, MeasurableSet S → S ⊆ Ico (y 0) (y k) → countIn S (W' ω) = countIn S (W ω)) →
        Q.real {ω | ∀ j < k, j ∉ bad → ¬ (W ω ∈ G (y j) (y (j+1)) ∧
          Guard f n B₀ (y j) (y (j+1)) (W ω) ∧ Guard f n B₀ (y j) (y (j+1)) (W' ω))} ≤
          C*Real.exp (-(c*√k)) := by
  obtain ⟨B₀, hB₀, hs⟩ := sparse_run h
  refine ⟨B₀, hB₀, fun D b p hD hb hp hp1 => ?_⟩
  obtain ⟨A, α, hA, hα, hs⟩ := hs D hD
  have hα' : 0 < α*b := by positivity
  refine ⟨Real.exp p + 2*A/(α*b)*Real.exp (α*b), min (p/12) (α*b/2), by positivity,
    lt_min (by positivity) (by positivity), ?_⟩
  intro n hn G k y bad hbad hy hG hL ν _ hν hD Ω _ Q _ W W' hW hW' heq
  obtain ⟨S, j, h1, h2, hS⟩ := exists_slots bad hbad
  set q := k.sqrt
  have jb (i : S) : 3*q*i + q ≤ j i ∧ j i + 1 ≤ 3*q*i + 2*q ∧ 3*q*i + 3*q ≤ k ∧ j i ∉ bad := by
    obtain ⟨a1, a2, a3, a4⟩ := hS i i.2
    rw [mul_add] at a1; exact ⟨a3, a4, by omega, a2⟩
  have hjk (i : S) : j i < k := by have := jb i; omega
  have len {i i' : ℕ} (hi : i + q ≤ i') (hi' : i' ≤ k) :
      b*q ≤ (n:ℝ)^(1/3:ℝ)*(y i' - y i) := by
    refine le_trans ?_ (row_length hy (by omega) hi').1
    have : (i:ℝ) + q ≤ i' := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  have key {i i' : S} (hi : (i:ℕ) < i') : Disjoint (Ico (y (3*q*i)) (y (3*q*i + 3*q)))
      (Ico (y (3*q*i')) (y (3*q*i' + 3*q))) := by
    refine disjoint_left.mpr fun x h1 h2 => (h1.2.trans_le ((row_mono hy hb ?_ ?_).trans h2.1)).false
    · have : 3*q*(i+1) ≤ 3*q*i' := Nat.mul_le_mul_left _ hi
      rwa [mul_add, mul_one] at this
    · have := jb i'; omega
  have main := hs b p hb hp.le n hn (ι := S) (fun i => G (y (j i)) (y (j i + 1)))
    (fun i => y (3*q*i)) (fun i => y (j i)) (fun i => y (j i + 1)) (fun i => y (3*q*i + 3*q))
    (b*q) (y 0) (y k) (by positivity) (fun i => by
      have := jb i
      exact ⟨(row_unit hy hb (by omega) (Nat.zero_le k)).1, row_mono hy hb (Nat.zero_le _) (by omega),
        row_mono hy hb (by omega) (by omega), row_mono hy hb (by omega) (by omega),
        row_mono hy hb (by omega) le_rfl, (row_unit hy hb (by omega) le_rfl).2⟩)
    (fun i => hy _ (hjk i)) (fun i => by
      have := jb i
      exact ⟨len (by omega) (by omega), len (by omega) (by omega)⟩)
    (fun i i' hne => by
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with h | h
      exacts [key h, (key h).symm])
    (fun i => hG _ (hjk i) (jb i).2.2.2) (fun i => hL _ (hjk i) (jb i).2.2.2) ν hν hD Q W W' hW hW'
    heq
  rw [Fintype.card_coe] at main
  refine (measureReal_mono ?_).trans (main.trans ?_)
  · intro ω hω i
    exact hω _ (hjk i) (jb i).2.2.2
  have e : α*(b*q) = α*b*q := by ring
  rw [e]
  exact mostly_numbers hp hp1 hα' hA.le h1 h2

end OracleCount.VarRough

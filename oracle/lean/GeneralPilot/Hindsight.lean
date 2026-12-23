module

public import GeneralPilot.CV

/-! # Cross-validation compared to the best realized loss

All candidates use the same observations. The benchmark can choose a
different index on every sample and may know the density. The squared
factors in `cv_hindsight` allow a leading constant arbitrarily close to one.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

variable {ι : Type} [Fintype ι] {S L M : ι → ℝ} {δ η : ℝ}

/-- Control both deviations with a tunable relative error. -/
theorem err_le_delta (hd : 0 < δ) (he : 0 < η) (hm : ∀ i, 0 ≤ M i) (j : ι) :
    |S j - M j| ≤ δ * M j + (δ * η + errSum S L M η / δ) ∧
    |L j - M j| ≤ δ * M j + (δ * η + errSum S L M η / δ) := by
  have hp (i : ι) : 0 < M i + η := add_pos_of_nonneg_of_pos (hm i) he
  have hb : ((S j - M j)^2 + (L j - M j)^2) / (M j + η) ≤ errSum S L M η :=
    Finset.single_le_sum (f := fun i => ((S i - M i)^2 + (L i - M i)^2) / (M i + η))
      (fun i _ => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hp i).le)
      (Finset.mem_univ j)
  have aux (a : ℝ) (ha : a^2 ≤ (S j - M j)^2 + (L j - M j)^2) :
      |a| ≤ δ * M j + (δ * η + errSum S L M η / δ) := by
    have h := mul_pos (hp j) hd
    have hu := div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right ha (hp j).le).trans hb) hd.le
    rw [div_div] at hu
    linarith [abs_le_quarter (a := a) h]
  exact ⟨aux _ (le_add_of_nonneg_right (sq_nonneg _)), aux _ (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The comparison holds for every index k, including the minimizer of L. -/
theorem selection_hindsight (hd : 0 < δ) (hd' : δ < 1) (he : 0 < η)
    (hm : ∀ i, 0 ≤ M i) {s k : ι} (hs : S s ≤ S k) :
    (1 - δ)^2 * L s ≤ (1 + δ)^2 * L k + 4 * (δ * η + errSum S L M η / δ) := by
  let V := δ * η + errSum S L M η / δ
  have aux (j : ι) := err_le_delta (S := S) (L := L) hd he hm j
  have low : (1 - δ) * M s ≤ (1 + δ) * M k + 2 * V := by
    dsimp only [V]
    linarith [(abs_le.mp (aux s).1).1, (abs_le.mp (aux k).1).2]
  have h₁ : L s ≤ (1 + δ) * M s + V := by
    dsimp only [V]
    linarith [(abs_le.mp (aux s).2).2]
  have h₂ : (1 - δ) * M k ≤ L k + V := by
    dsimp only [V]
    linarith [(abs_le.mp (aux k).2).1]
  have a := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1-δ))
  have b := mul_le_mul_of_nonneg_left low (mul_nonneg (sub_nonneg.mpr hd'.le)
    (show 0 ≤ 1 + δ by positivity))
  have c := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (1+δ))
  change _ ≤ _ + 4 * V
  linarith only [a,b,c]

/-- The score minimizer competes with any integrable benchmark B that
dominates at least one realized loss on each sample. In particular one
may take B to be the pointwise minimum. C is independent of n, the menu,
the benchmark and δ. -/
theorem cv_hindsight {f : ℝ → ℝ} (h : H1Density f) (A D₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {I : Type} [Fintype I] (K : I → ℝ → ℝ → ℝ),
      (∀ j, GoodKernel A (D₀ * n) (K j)) → ∀ s : (Fin n → ℝ) → I,
      (∀ j, MeasurableSet {X | s X = j}) →
      (∀ X j, cvScore (K (s X)) X ≤ cvScore (K j) X) →
      Integrable (fun X => sqDist (linPilot (K (s X)) X) f) (sampleLaw f n) ∧
      ∀ B : (Fin n → ℝ) → ℝ, Integrable B (sampleLaw f n) →
      (∀ X, ∃ k, sqDist (linPilot (K k) X) f ≤ B X) →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ)^2 * (∫ X, sqDist (linPilot (K (s X)) X) f ∂sampleLaw f n) ≤
      (1 + δ)^2 * (∫ X, B X ∂sampleLaw f n) +
        4 * (δ + C / δ) * (Fintype.card I) / n := by
  have := h.prob
  obtain ⟨C, hC, hE⟩ := linPilot_error h A D₀
  refine ⟨C, hC, fun n hn I _ K hK s hs hmin => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hη : (0:ℝ) < 1 / n := by positivity
  let L (j : I) (X : Fin n → ℝ) := sqDist (linPilot (K j) X) f
  let M (j : I) := ∫ X, L j X ∂sampleLaw f n
  have hM (j) : 0 ≤ M j := integral_nonneg fun _ => sqDist_nonneg _ _
  have hi : Integrable (fun X => L (s X) X) (sampleLaw f n) :=
    integrable_select (L := L) (fun j => (linPilot_risk h (hK j) (by omega : 0 < n)).1) hs
  refine ⟨hi, fun B hB hdom d hd hd' => ?_⟩
  have he (j : I) := hE n hn _ (K j) le_rfl (hK j) (M j) rfl
  let U (X : Fin n → ℝ) := errSum (fun j => shiftScore f (K j) X)
    (fun j => L j X) M (1 / n)
  have hU : Integrable U (sampleLaw f n) :=
    integrable_finsetSum _ fun j _ => (he j).1.div_const _
  have hUi : ∫ X, U X ∂sampleLaw f n ≤ Fintype.card I * (C / n) := by
    have e : ∫ X, U X ∂sampleLaw f n = ∑ j, ∫ X,
        ((shiftScore f (K j) X - M j)^2 + (L j X - M j)^2) / (M j + 1 / n) ∂sampleLaw f n :=
      integral_finsetSum _ fun j _ => (he j).1.div_const _
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => C / n) fun j _ => ?_).trans_eq (by simp)
    rw [integral_div, div_le_iff₀ (add_pos_of_nonneg_of_pos (hM j) hη)]
    refine (he j).2.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpt (X : Fin n → ℝ) : (1-d)^2 * L (s X) X ≤
      (1+d)^2 * B X + 4 * (d * (1 / n) + U X / d) := by
    obtain ⟨k, hk⟩ := hdom X
    exact (selection_hindsight (S := fun j => shiftScore f (K j) X)
      (L := fun j => L j X) hd hd' hη hM (s := s X) (k := k)
      (by simp only [shiftScore]; linarith [hmin X k])).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hk (sq_nonneg _)) _)
  have hV : Integrable (fun X => d * (1 / (n:ℝ)) + U X / d) (sampleLaw f n) :=
    (integrable_const (d * (1 / (n:ℝ)))).add (hU.div_const d)
  have hbound := integral_mono (hi.const_mul ((1-d)^2))
    ((hB.const_mul ((1+d)^2)).add (hV.const_mul 4)) hpt
  simp only [Pi.add_apply] at hbound
  rw [integral_const_mul, integral_add (hB.const_mul _) (hV.const_mul _),
    integral_const_mul, integral_const_mul, integral_add (integrable_const _) (hU.div_const _),
    integral_div, integral_const] at hbound
  simp only [probReal_univ, one_smul] at hbound
  refine hbound.trans (add_le_add_right ?_ _)
  have : Nonempty I := ⟨s 0⟩
  have hN : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  calc
    _ ≤ 4 * (d * ((Fintype.card I:ℝ) / n) + Fintype.card I * (C / n) / d) := by gcongr
    _ = _ := by ring


/-- The minimum is inside the expectation. Both losses are integrable. -/
theorem cv_hindsight_min {f : ℝ → ℝ} (h : H1Density f) (A D₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {I : Type} [Fintype I] (K : I → ℝ → ℝ → ℝ),
      (∀ j, GoodKernel A (D₀ * n) (K j)) → ∀ s : (Fin n → ℝ) → I,
      (∀ j, MeasurableSet {X | s X = j}) →
      (∀ X j, cvScore (K (s X)) X ≤ cvScore (K j) X) →
      Integrable (fun X => sqDist (linPilot (K (s X)) X) f) (sampleLaw f n) ∧
      Integrable (fun X => ⨅ k, sqDist (linPilot (K k) X) f) (sampleLaw f n) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ)^2 * (∫ X, sqDist (linPilot (K (s X)) X) f ∂sampleLaw f n) ≤
      (1 + δ)^2 * (∫ X, ⨅ k, sqDist (linPilot (K k) X) f ∂sampleLaw f n) +
        4 * (δ + C / δ) * (Fintype.card I) / n := by
  obtain ⟨C,hC,he⟩ := cv_hindsight h A D₀
  refine ⟨C,hC, fun n hn I _ K hK s hs hmin => ?_⟩
  have : Nonempty I := ⟨s 0⟩
  let L (j : I) (X : Fin n → ℝ) := sqDist (linPilot (K j) X) f
  have hi (j) : Integrable (L j) (sampleLaw f n) :=
    (linPilot_risk h (hK j) (by omega : 0 < n)).1
  obtain ⟨ha,hb⟩ := he n hn K hK s hs hmin
  have hlow : Integrable (fun X => ⨅ j, L j X) (sampleLaw f n) := by
    have hm := AEMeasurable.iInf (f := L) (fun j => (hi j).aemeasurable)
    refine (hi (s 0)).mono' hm.aestronglyMeasurable (ae_of_all _ fun X => ?_)
    have hnneg (j : I) : 0 ≤ L j X := sqDist_nonneg _ _
    rw [Real.norm_of_nonneg (le_ciInf hnneg)]
    exact ciInf_le ⟨0, forall_mem_range.mpr hnneg⟩ (s 0)
  refine ⟨ha, hlow, hb _ hlow fun X => ?_⟩
  obtain ⟨i,hi'⟩ := Finite.exists_min (fun j => L j X)
  exact ⟨i, le_ciInf hi'⟩

end OracleCount.GeneralPilot

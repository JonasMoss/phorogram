module

public import LineUpper.Replace
public import LineUpper.Mean

/-! The infimum of the loss on the line tends to zero in probability for a continuous density. The
comparison has equal cells on [-R,R] and one long bin on each side. -/

open MeasureTheory Set Filter
open scoped Classical Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {a b w η c : ℝ}

theorem equal_cells (l : ℝ) (hw : 0 < w) (N : ℕ) :
    ∃ C, Patch (fun _ => True) l (l+(N+1:ℕ)*w) C ∧ ∀ F : ℝ × ℝ → ℝ,
      ∑ e ∈ C, F e = ∑ i ∈ Finset.range (N+1), F (l+i*w, l+(i+1:ℕ)*w) := by
  induction N with
  | zero =>
    refine ⟨{(l, l+w)}, by simpa using Patch.singleton (by linarith) trivial trivial, by simp⟩
  | succ N ih =>
    obtain ⟨C, hC, hF⟩ := ih
    have e : l+((N+1:ℕ)+1:ℕ)*w = l+(N+1:ℕ)*w+w := by push_cast; ring
    have hs := Patch.singleton (allowed := fun _ => True)
      (show l+(N+1:ℕ)*w < l+(N+1:ℕ)*w+w by linarith) trivial trivial
    refine ⟨C ∪ {(l+(N+1:ℕ)*w, l+(N+1:ℕ)*w+w)}, ?_, fun F => ?_⟩
    · rw [e]
      exact hC.append hs (le_add_of_nonneg_right (by positivity)) (by linarith)
    · rw [Finset.sum_union (hC.disjoint hs), hF, Finset.sum_range_succ _ (N+1), e]
      simp

/-- One cell on which f oscillates by at most η. -/
theorem cell_loss (hc : Continuous f) (hw : 0 < b-a)
    (hosc : ∀ x ∈ Icc a b, |f x - f a| ≤ η) :
    binLossOf f X a b ≤ 6*η^2*(b-a) + 4*(sampleMass X a b - ∫ t in Ico a b, f t)^2/(b-a) := by
  have hab : a ≤ b := by linarith
  set q := ∫ t in Ico a b, f t
  have hq : |q - f a*(b-a)| ≤ η*(b-a) := by
    have h1 : q - f a*(b-a) = ∫ x in a..b, (f x - f a) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le hab,
        ← integral_Ico_eq_integral_Ioc]; ring
    rw [h1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := η)
      (f := fun x => f x - f a) fun x hx => by
        rw [uIoc_of_le hab] at hx; exact hosc x ⟨hx.1.le, hx.2⟩
    rwa [Real.norm_eq_abs, abs_of_pos hw] at this
  set H := sampleHeight X a b
  have hH : H*(b-a) = sampleMass X a b := by simp only [H, sampleHeight]; field_simp
  have h1 : binLossOf f X a b ≤ ∫ x in a..b, (2*η^2 + 2*(f a - H)^2) := by
    unfold binLossOf
    refine intervalIntegral.integral_mono_on hab
      (((hc.sub continuous_const).pow 2).intervalIntegrable _ _) intervalIntegrable_const fun x hx => ?_
    have h2 : (f x - f a)^2 ≤ η^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hosc x hx) 2
    change (f x - H)^2 ≤ _
    nlinarith [sq_nonneg ((f x - f a) - (f a - H))]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h3 : ((f a - H)*(b-a))^2 ≤ 2*(η*(b-a))^2 + 2*(sampleMass X a b - q)^2 := by
    have h4 : (q - f a*(b-a))^2 ≤ (η*(b-a))^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    have h5 : (f a - H)*(b-a) = -(q - f a*(b-a)) - (sampleMass X a b - q) := by rw [← hH]; ring
    rw [h5]
    nlinarith [sq_nonneg ((q - f a*(b-a)) - (sampleMass X a b - q))]
  have h6 : (b-a)*(2*(f a - H)^2) ≤ 4*η^2*(b-a) + 4*(sampleMass X a b - q)^2/(b-a) := by
    have h7 : (b-a)*(2*(f a - H)^2) = 2*((f a - H)*(b-a))^2/(b-a) := by field_simp
    have h8 : 4*η^2*(b-a) + 4*(sampleMass X a b - q)^2/(b-a) =
        2*(2*(η*(b-a))^2 + 2*(sampleMass X a b - q)^2)/(b-a) := by field_simp; ring
    rw [h7, h8]; gcongr
  linarith

theorem LineFit.of_patch {C : Bins} {R H : ℝ} (hC : Patch (fun _ => True) (-R) R C) (hRH : R < H)
    (hR : 0 < R) (hX : ∀ i, |X i| < H) : LineFit X (insert (-H,-R) (insert (R,H) C)) := by
  constructor
  · intro e he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · dsimp only; linarith
    · exact hRH
    · exact (hC.proper e he).2.1
  · intro e he d hd
    simp only [Finset.mem_insert] at he hd
    rcases he with rfl | rfl | he <;> rcases hd with rfl | rfl | hd
    · exact .inl rfl
    · exact .inr (.inl (by dsimp only; linarith))
    · exact .inr (.inl (hC.proper d hd).1)
    · exact .inr (.inr (by dsimp only; linarith))
    · exact .inl rfl
    · exact .inr (.inr (hC.proper d hd).2.2)
    · exact .inr (.inr (hC.proper e he).1)
    · exact .inr (.inl (hC.proper e he).2.2)
    · exact hC.sep e he d hd
  · intro k
    obtain ⟨h1, h2⟩ := abs_lt.mp (hX k)
    rcases lt_or_ge (X k) (-R) with h | h
    · exact ⟨(-H,-R), by simp, h1.le, h⟩
    rcases lt_or_ge (X k) R with h' | h'
    · obtain ⟨e, he, hk⟩ := hC.covers (X k) ⟨h, h'⟩
      exact ⟨e, by simp [he], hk⟩
    · exact ⟨(R,H), by simp, h', h2⟩

/-- **Consistency.** With probability tending to one some fit has loss at most c. -/
theorem exists_cheap (hf : SquareDensity f) (hc : Continuous f) (hc0 : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n → sampleLaw n (tailLaw f)
      {X | ¬ ∃ C, LineFit X C ∧ lineLoss f X C ≤ c} ≤ ENNReal.ofReal (D/n) := by
  have := hf.prob
  have h1 : Tendsto (fun R : ℝ => ∫ x in -R..R, f x ^ 2) atTop (𝓝 (∫ x, f x ^ 2)) :=
    intervalIntegral_tendsto_integral hf.sq tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨R, hR1, hR⟩ := ((h1.eventually (lt_mem_nhds (show (∫ x, f x ^ 2) - c/4 < ∫ x, f x ^ 2 by
    linarith))).and (eventually_ge_atTop 1)).exists
  have hR0 : 0 < R := by linarith
  let η := min 1 (c/(48*R))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη2 : 12*R*η^2 ≤ c/4 := by
    have a1 : η^2 ≤ η := by nlinarith [min_le_left 1 (c/(48*R))]
    have a2 : η*(48*R) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  have huc := (isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (2*R/δ)
  have hN1 : (0:ℝ) < (N+1:ℕ) := by positivity
  let w := 2*R/(N+1:ℕ)
  have hw : 0 < w := by positivity
  have hwδ : w < δ := by
    unfold w; rw [div_lt_iff₀ hN1]; rw [div_lt_iff₀ hδ] at hN; push_cast; nlinarith
  have hend : -R+(N+1:ℕ)*w = R := by unfold w; field_simp; ring
  let cell (i : ℕ) : Set ℝ := Ico (-R+i*w) (-R+(i+1:ℕ)*w)
  let Z {n : ℕ} (X : Fin n → ℝ) := ∑ i ∈ Finset.range (N+1),
    ((tally X (cell i):ℝ) - n*(tailLaw f).real (cell i))^2
  have hm (n : ℕ) (i : ℕ) := tally_moments (n := n) (ν := tailLaw f) (measurableSet_Ico
    (a := -R+i*w) (b := -R+(i+1:ℕ)*w))
  have hZi (n : ℕ) : Integrable (fun X : Fin n → ℝ => Z X) (sampleLaw n (tailLaw f)) :=
    integrable_finsetSum _ fun i _ => (hm n i).2.2.1
  have hZ (n : ℕ) : (∫ X : Fin n → ℝ, Z X ∂sampleLaw n (tailLaw f)) ≤ (N+1:ℕ)*(2*n) := by
    unfold Z
    rw [integral_finsetSum _ fun i _ => (hm n i).2.2.1]
    refine (Finset.sum_le_sum fun i _ => ((hm n i).2.2.2.trans
      (show _ ≤ 2*(n:ℝ) by
        have := mul_le_of_le_one_right (Nat.cast_nonneg n : (0:ℝ) ≤ n)
          (measureReal_le_one (μ := tailLaw f) (s := cell i))
        linarith))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨(N+1:ℕ)*2*16/(c*w), by positivity, fun n hn => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let t := c*w*n^2/16
  have ht : 0 < t := by positivity
  have key (X : Fin n → ℝ) (hX : Z X < t) : ∃ C, LineFit X C ∧ lineLoss f X C ≤ c := by
    obtain ⟨C, hC, hF⟩ := equal_cells (-R) hw N
    rw [hend] at hC
    let H := R + 8/c + ∑ i, |X i| + 1
    have hs : 0 ≤ ∑ i, |X i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hc8 : 0 < 8/c := by positivity
    have hXH (i) : |X i| < H := by
      have := Finset.single_le_sum (f := fun i => |X i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      unfold H; linarith
    have hRH : R < H := by unfold H; linarith
    have hfit := LineFit.of_patch hC hRH hR0 hXH
    refine ⟨_, hfit, ?_⟩
    have n1 : (R,H) ∉ C := fun h => by have := hC.proper _ h; linarith [this.2.2]
    have n2 : (-H,-R) ∉ insert (R,H) C := by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => by have := (Prod.mk.inj h).2; linarith, fun h => by
        have := hC.proper _ h; linarith [this.1]⟩
    rw [hfit.loss_eq hf.integrable hf.sq, Finset.sum_insert n2, Finset.sum_insert n1]
    have hl := hC.lossOf_eq (by linarith) hf.integrable hf.sq X
    have hv (l r : ℝ) (hlr : r-l = H-R) : binValue f X l r ≤ c/8 := by
      have h2 : 0 < H-R := by linarith
      have h3 : 0 ≤ ∫ t in Ico l r, f t := setIntegral_nonneg measurableSet_Ico fun x _ => hf.nonneg x
      have h4 := sampleMass_nonneg X l r
      have h5 := sampleMass_le_one X l r
      unfold binValue
      rw [hlr, div_le_iff₀ h2]
      have h6 : 1 ≤ c/8*(H-R) := by
        have : c/8*(8/c) = 1 := by field_simp
        have h7 : c/8*(8/c) ≤ c/8*(H-R) := by gcongr; unfold H; linarith
        linarith
      nlinarith [mul_nonneg h4 h3]
    have v1 := hv (-H) (-R) (by ring)
    have v2 := hv R H rfl
    have hloss : lossOf f X C ≤ c/2 := by
      unfold lossOf
      rw [hF]
      have h2 : ∀ i ∈ Finset.range (N+1), binLossOf f X (-R+i*w) (-R+(i+1:ℕ)*w) ≤
          6*η^2*w + 4/(w*n^2)*((tally X (cell i):ℝ) - n*(tailLaw f).real (cell i))^2 := by
        intro i hi
        have hi' : ((i+1:ℕ):ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Finset.mem_range.mp hi
        have e1 : -R+(i+1:ℕ)*w - (-R+i*w) = w := by push_cast; ring
        have e2 : 0 ≤ i*w := by positivity
        have e3 := mul_le_mul_of_nonneg_right hi' hw.le
        have h3 := cell_loss (X := X) hc (a := -R+i*w) (b := -R+(i+1:ℕ)*w) (η := η)
          (by rw [e1]; exact hw) fun x hx => by
            have a1 : x ∈ Icc (-R) R := ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have a2 : -R+i*w ∈ Icc (-R) R := ⟨by linarith, by linarith [hx.1, hx.2]⟩
            have := hosc x a1 _ a2 (by
              rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
            rw [Real.dist_eq] at this; exact this.le
        rw [e1] at h3
        refine h3.trans_eq ?_
        rw [← tally_Ico, hf.law_real measurableSet_Ico]
        field_simp
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      have h3 : (N+1:ℕ)*(6*η^2*w) = 12*R*η^2 := by unfold w; field_simp; ring
      have h4 : 4/(w*n^2)*Z X ≤ c/4 := by
        calc _ ≤ 4/(w*n^2)*t := by gcongr
          _ = _ := by unfold t; field_simp; norm_num
      change (N+1:ℕ)*(6*η^2*w) + 4/(w*n^2)*Z X ≤ _
      linarith
    linarith
  have hsub : {X : Fin n → ℝ | ¬ ∃ C, LineFit X C ∧ lineLoss f X C ≤ c} ⊆ {X | t ≤ Z X} :=
    fun X hX => not_lt.mp fun h => hX (key X h)
  refine (measure_mono hsub).trans ?_
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw n (tailLaw f))
    (ae_of_all _ fun X => Finset.sum_nonneg fun i _ => sq_nonneg _ : 0 ≤ᵐ[_] fun X : Fin n → ℝ => Z X)
    (hZi n) t
  rw [← ENNReal.ofReal_toReal (measure_ne_top (sampleLaw n (tailLaw f)) {X | t ≤ Z X})]
  refine ENNReal.ofReal_le_ofReal ?_
  change (sampleLaw n (tailLaw f)).real {X | t ≤ Z X} ≤ _
  have h4 : (sampleLaw n (tailLaw f)).real {X | t ≤ Z X} ≤ (N+1:ℕ)*(2*n)/t := by
    rw [le_div_iff₀ ht, mul_comm]; exact h3.trans (hZ n)
  refine h4.trans_eq ?_
  unfold t; field_simp

end OracleCount

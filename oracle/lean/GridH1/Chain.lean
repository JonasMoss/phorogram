module

public import GridCounts.ChainSum

/-! # The weighted sum over all chains, for any increasing cells

`GridCounts/ChainSum` has the mean of the chain sum for cells [cdf(a/G), cdf(b/G)). The same
induction works for the cells [t a, t b) of any monotone t. It is used with t a = F(a/G). -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

/-- The mean of each continuation is bounded. -/
structure BoundedOn (c : ChainStep) (t : ℕ → ℝ) (G n : ℕ) (ω : ℕ × ℕ → ℕ × ℕ → ℝ≥0∞) : Prop where
  incr : ∀ P Q R, R ∈ c.next P Q → Q.1 < R.1 ∧ R.1 ≤ G
  meas : ∀ Q R, Measurable[regionField (Ico (t Q.1) (t R.1))] (c.bin Q R)
  mean : ∀ Q R, Q.1 < R.1 → R.1 ≤ G → ∫⁻ w, c.bin Q R w ∂poissonSample uniformTime n ≤ ω Q R
  sum : ∀ P Q, P.1 < Q.1 → Q.1 ≤ G → ∑ R ∈ c.next P Q, c.weight P Q R * ω Q R ≤ 1

variable {c : ChainStep} {t : ℕ → ℝ} {G n : ℕ} {ω : ℕ × ℕ → ℕ × ℕ → ℝ≥0∞}

theorem chainSum_meas (ht : Monotone t) (h : BoundedOn c t G n ω) (m : ℕ) (P Q : ℕ × ℕ) :
    Measurable[regionField (Ici (t Q.1))] (chainSum c G m P Q) := by
  induction m generalizing P Q with
  | zero => exact measurable_const
  | succ m ih =>
    change Measurable[regionField (Ici (t Q.1))] fun w => if Q.1 = G then 1 else
      ∑ R ∈ c.next P Q, c.weight P Q R * (c.bin Q R w * chainSum c G m Q R w)
    split
    · exact measurable_const
    · refine Finset.measurable_fun_sum _ fun R hR => ?_
      have hlt := h.incr P Q R hR
      have h1 : Measurable[regionField (Ici (t Q.1))] (c.bin Q R) :=
        (h.meas Q R).mono
          (region_mono measurableSet_Ico measurableSet_Ici Ico_subset_Ici_self) le_rfl
      have h2 : Measurable[regionField (Ici (t Q.1))] (chainSum c G m Q R) :=
        (ih Q R).mono (region_mono measurableSet_Ici measurableSet_Ici
          (Ici_subset_Ici.mpr (ht hlt.1.le))) le_rfl
      exact measurable_const.mul (h1.mul h2)

/-- The continuations of a chain have mean at most one. -/
theorem chainSum_mean_le (ht : Monotone t) (h : BoundedOn c t G n ω) (m : ℕ) (P Q : ℕ × ℕ)
    (hP : P.1 < Q.1) (hQ : Q.1 ≤ G) :
    ∫⁻ w, chainSum c G m P Q w ∂poissonSample uniformTime n ≤ 1 := by
  induction m generalizing P Q with
  | zero =>
    change ∫⁻ _, (if Q.1 = G then 1 else 0) ∂poissonSample uniformTime n ≤ 1
    split <;> simp
  | succ m ih =>
    change ∫⁻ w, (if Q.1 = G then 1 else ∑ R ∈ c.next P Q,
      c.weight P Q R * (c.bin Q R w * chainSum c G m Q R w)) ∂poissonSample uniformTime n ≤ 1
    split
    · simp
    have hb (R) : Measurable (c.bin Q R) :=
      (h.meas Q R).mono (region_le measurableSet_Ico) le_rfl
    have hc (R) : Measurable (chainSum c G m Q R) :=
      (chainSum_meas ht h m Q R).mono (region_le measurableSet_Ici) le_rfl
    rw [lintegral_finsetSum (f := fun R w => c.weight P Q R * (c.bin Q R w * chainSum c G m Q R w))
      _ (fun R _ => measurable_const.mul ((hb R).mul (hc R)))]
    refine (Finset.sum_le_sum fun R hR => ?_).trans (h.sum P Q hP hQ)
    obtain ⟨h1, h2⟩ := h.incr P Q R hR
    rw [lintegral_const_mul (f := fun w => c.bin Q R w * chainSum c G m Q R w) _
        ((hb R).mul (hc R)),
      region_lintegral_mul n measurableSet_Ico measurableSet_Ici ?_ (h.meas Q R)
        (chainSum_meas ht h m Q R)]
    · refine mul_le_mul_right ?_ _
      calc _ ≤ ω Q R * 1 := mul_le_mul' (h.mean Q R h1 h2) (ih Q R h1 h2)
        _ = _ := mul_one _
    · exact disjoint_left.mpr fun x hx hx' => hx.2.not_ge hx'

theorem chainTotal_meas (ht : Monotone t) (h : BoundedOn c t G n ω) :
    Measurable (chainTotal c G n) :=
  Finset.measurable_fun_sum _ fun Q _ =>
    ((h.meas _ Q).mono (region_le measurableSet_Ico) le_rfl).mul
      ((chainSum_meas ht h G _ Q).mono (region_le measurableSet_Ici) le_rfl)

/-- The sum over all chains from the origin has polynomial mean. -/
theorem chainTotal_mean_le (ht : Monotone t) (h : BoundedOn c t G n ω)
    (hω : ∀ Q, 0 < Q.1 → Q.1 ≤ G → ω (0,0) Q ≤ 1) :
    ∫⁻ w, chainTotal c G n w ∂poissonSample uniformTime n ≤ ((G+1)*(n+1) : ℕ) := by
  have hb (Q) : Measurable (c.bin (0,0) Q) :=
    (h.meas _ Q).mono (region_le measurableSet_Ico) le_rfl
  have hc (Q) : Measurable (chainSum c G G (0,0) Q) :=
    (chainSum_meas ht h G _ Q).mono (region_le measurableSet_Ici) le_rfl
  unfold chainTotal
  rw [lintegral_finsetSum (f := fun Q w => c.bin (0,0) Q w * chainSum c G G (0,0) Q w) _
    (fun Q _ => (hb Q).mul (hc Q))]
  calc _ ≤ ∑ Q ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter (fun Q => 0 < Q.1),
        (1:ℝ≥0∞) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hQ
        have h3 : Q.1 ≤ G :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)
        rw [region_lintegral_mul n measurableSet_Ico measurableSet_Ici ?_ (h.meas _ Q)
          (chainSum_meas ht h G _ Q)]
        · calc _ ≤ (1:ℝ≥0∞) * 1 := mul_le_mul' ((h.mean _ Q h2 h3).trans (hω Q h2 h3))
                (chainSum_mean_le ht h G _ Q h2 h3)
            _ = 1 := mul_one _
        · exact disjoint_left.mpr fun x hx hx' => hx.2.not_ge hx'
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      refine Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans ?_)
      rw [Finset.card_product, Finset.card_range, Finset.card_range]

end OracleCount.GridH1

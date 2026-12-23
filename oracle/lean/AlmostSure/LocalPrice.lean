module

public import AlmostSure.LocalTail
public import AlmostSure.LocalLaw
public import AlmostSure.Measurable
public import AlmostSure.RegProb
public import AlmostSure.Scale
import Mathlib.Tactic

/-! # A small price changes the block values little (Lemma 8) -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {a b ℓ M T U q δ η : ℝ} {n : ℕ} {w : Batch} {L R : Prop}
  {A : Batch → Bins → ℝ}

/-- If the count of each state is at most U + 24T times its cost, then the price η/T changes the
value of the block by at most ηU/T plus the value without a price. -/
theorem block_price (hA : IsCount a b A) (hab : a < b) (hT : 0 < T) (h0 : 0 ≤ η) (h1 : η ≤ 1/48)
    (h : ∀ s, IsState w a b L R s →
      ((occ w s.bins).card:ℝ) ≤ U + 24*T*stateCost f n w a b s) :
    |blockVal f n 0 (noCount 0) a b L R w - blockVal f n (η/T) A a b L R w| ≤
      η/T*U + blockVal f n 0 (noCount 0) a b L R w := by
  have ht : 0 ≤ η/T := by positivity
  have : Nonempty {s // IsState w a b L R s} :=
    let ⟨s, hs⟩ := exists_state w hab L R; ⟨⟨s, hs⟩⟩
  set W0 := blockVal f n 0 (noCount 0) a b L R w
  set W1 := blockVal f n (η/T) A a b L R w
  have key (s) (hs : IsState w a b L R s) :
      η/T*|A w (occ w s.bins)| ≤ η/T*U + 1/2*stateCost f n w a b s := by
    have h2 := mul_le_mul_of_nonneg_left ((hA.le_card hs.good).trans (h s hs)) ht
    have h3 : η/T*(U + 24*T*stateCost f n w a b s) = η/T*U + 24*η*stateCost f n w a b s := by
      field_simp
    have h4 := mul_le_mul_of_nonneg_right (show 24*η ≤ 1/2 by linarith)
      (stateCost_nonneg f n hs)
    linarith
  have u1 (s) (hs : IsState w a b L R s) : W0 ≤ stateCost f n w a b s := by
    have := blockVal_le (f := f) (n := n) (IsCount.zero a b) le_rfl hs
    simpa [stateVal] using this
  have u2 (s) (hs : IsState w a b L R s) :
      W1 ≤ η/T*U + 3/2*stateCost f n w a b s := by
    have h2 := blockVal_le (f := f) (n := n) hA ht hs
    have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (A w (occ w s.bins))) ht
    have h4 := key s hs
    rw [stateVal] at h2
    linarith
  have h2 : (W1 - η/T*U)*(2/3) ≤ W0 := by
    refine le_ciInf fun s => ?_
    have := u2 s.1 s.2
    rw [stateVal, zero_mul, sub_zero]
    linarith
  have h3 : 1/2*W0 - η/T*U ≤ W1 := by
    refine le_ciInf fun s => ?_
    have h4 := key s.1 s.2
    have h5 := u1 s.1 s.2
    have h6 := mul_le_mul_of_nonneg_left (le_abs_self (A w (occ w s.1.bins))) ht
    rw [stateVal]
    linarith
  have h4 : 0 ≤ W0 := by
    refine le_ciInf fun s => ?_
    rw [stateVal, zero_mul, sub_zero]
    exact stateCost_nonneg f n s.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Lemma 8** for one block. The event depends on the observations in the block only, so it can
be moved to another density. -/
theorem block_prob : ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧ ∀ (f g : ℝ → ℝ) (M a ℓ T q η δ : ℝ) (n : ℕ)
    (L R : Prop) (A : Batch → Bins → ℝ), Dens f g → 0 ≤ M → (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) →
    0 < ℓ → ℓ ≤ 1/4 → M*ℓ ≤ 1/4 → 0 ≤ a → a+ℓ ≤ 1 → 144 ≤ ℓ*T → 1 ≤ ℓ^5*T → (n:ℝ) = T^3 →
    0 < T → 1 ≤ q → 0 ≤ η → η ≤ 1/48 → IsCount a (a+ℓ) A →
    (∀ F G : ℝ → ℝ, Dens F G → (∀ x ∈ Icc (0:ℝ) 1, F x ≤ M+4) → ∃ E : Set (Fin n → ℝ),
      (iidLaw (densLaw F) n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, RegAt F n (1/T) q (draw n X)) →
    ∃ S : Set Batch, MeasurableSet S ∧
      (∀ r, (iidLaw (densLaw f) n).real {X | draw n X ∈ Sᶜ} ≤ (C r/q)^r + δ) ∧
      ∀ w ∈ S, |blockVal f n 0 (noCount 0) a (a+ℓ) L R w - blockVal f n (η/T) A a (a+ℓ) L R w| ≤
        η/T*(((∫ x in (0:ℝ)..1, |g x|) + 27648*(M+4)^2 + 4*M + 475) *
            (q*(T^2*ℓ) + T^2*∫ x in a..a+ℓ, g x^2)) +
          blockVal f n 0 (noCount 0) a (a+ℓ) L R w := by
  obtain ⟨C, hC, main⟩ := local_tail
  refine ⟨C, hC, fun f g M a ℓ T q η δ n L R A hD hM hfM hℓ hℓ1 hMℓ ha hb hℓT hT5 hnT hT hq h0 h1
    hA hreg => ?_⟩
  have hn : 0 < n := by
    have : (0:ℝ) < n := by rw [hnT]; positivity
    exact_mod_cast this
  have hab : a < a+ℓ := by linarith
  set U := ((∫ x in (0:ℝ)..1, |g x|) + 27648*(M+4)^2 + 4*M + 475) *
    (q*(T^2*ℓ) + T^2*∫ x in a..a+ℓ, g x^2)
  let S : Set Batch := {w | |blockVal f n 0 (noCount 0) a (a+ℓ) L R w -
    blockVal f n (η/T) A a (a+ℓ) L R w| ≤ η/T*U + blockVal f n 0 (noCount 0) a (a+ℓ) L R w}
  have hSr : MeasurableSet[regionField a (a+ℓ)] S := by
    have m0 := blockVal_measurable (IsCount.zero a (a+ℓ)) hD.cont hn le_rfl hab L R
    have m1 := blockVal_measurable hA hD.cont hn (show 0 ≤ η/T by positivity) hab L R
    let _ : MeasurableSpace Batch := regionField a (a+ℓ)
    exact measurableSet_le (continuous_abs.measurable.comp (m0.sub m1)) (measurable_const.add m0)
  have hS : MeasurableSet S := region_le a (a+ℓ) S hSr
  refine ⟨S, hS, fun r => ?_, fun w hw => hw⟩
  obtain ⟨F, G, hF, k1, k2, k3, k4, k5, k6⟩ := exists_local hD hfM hℓ hℓ1 hMℓ ha hb
  have := hF.prob
  obtain ⟨E, hE1, hE2⟩ := hreg F G hF fun x _ => k1 x
  have hFf : ∀ x ∈ Ico a (a+ℓ), F (x-(a-1/2)) = f x := fun x hx => by
    have := k2 (x-a) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rwa [show 1/2+(x-a) = x-(a-1/2) by ring, show a+(x-a) = x by ring] at this
  have e1 : a-(a-1/2) = 1/2 := by ring
  have e2 : a+ℓ-(a-1/2) = 1/2+ℓ := by ring
  rw [region_law (t := a-1/2) hD hF ha hb (by linarith) (by linarith) hFf hS.compl hSr.compl]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((main f g F G M a ℓ T q n hD hF hM k1 k3 k4 k5 k6 hℓ hℓ1 hℓT hT5 hnT hq r E hE2).trans
      (add_le_add le_rfl hE1))
  intro X hX
  by_contra h
  refine hX (block_price hA hab hT h0 h1 fun s hs => ?_)
  by_contra hlt
  push Not at hlt
  refine h ⟨moveCells (· - (a-1/2)) s, ?_, ?_⟩
  · have := (state_shift X hs).weaken (L' := True) (R' := True) (fun _ => trivial) fun _ => trivial
    rwa [e1, e2] at this
  · have h2 := stateCost_shift hD.cont hF.cont hFf X hs
    rw [e1, e2] at h2
    rw [h2]
    have h3 := occ_shift X (a-1/2) s.bins
    change _ < ((occ (draw n X) (move (· - (a-1/2)) s.bins)).card : ℝ)
    rw [h3]
    exact hlt

/-- **Lemmas 7 and 8.** -/
theorem price_tail (h : H1Density f) (h0 : 0 ≤ η) (h1 : η ≤ 1/48) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ → ℕ → Batch → Bins → ℝ,
      (∀ n, ∀ J < blockNum n, IsCount (ends n J) (ends n (J+1)) (A n J)) →
      Sure f fun n X => ∀ J < blockNum n,
        |val (ext f) n 0 noCount (blockNum n) (ends n) J (draw n X) -
          val (ext f) n (η/(n:ℝ)^(1/3:ℝ)) (A n) (blockNum n) (ends n) J (draw n X)| ≤
            C * blockBound f n J := by
  obtain ⟨M, hM0, -, hM⟩ := exists_max h
  obtain ⟨C, hC, main⟩ := block_prob
  obtain ⟨Cr, hCr⟩ := reg_prob (M+4)
  have hD := h.dens
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  set Γ := (∫ x in (0:ℝ)..1, |g x|) + 27648*(M+4)^2 + 4*M + 475 with hΓ
  have hΓ0 : 0 ≤ ∫ x in (0:ℝ)..1, |g x| :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
  have hΓ1 : 0 < Γ := by positivity
  refine ⟨Γ+4, by linarith, fun A hA => ⟨2*|Cr| + C 300^300, ?_⟩⟩
  have hK : Tendsto (fun n : ℕ => (n:ℝ)^(1/15:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hK.eventually_ge_atTop (4*M+5), eventually_gt_atTop 0] with n hKn hn
  have := h.prob
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set K := blockNum n with hKdef
  set T := (n:ℝ)^(1/3:ℝ) with hT
  set q := (n:ℝ)^(1/75:ℝ) with hq
  have hK1 := blockNum_le n
  have hK2 := lt_blockNum n
  rw [← hKdef] at hK1 hK2
  have hK4 : (4:ℝ) ≤ K := by linarith
  have hKM : 4*M ≤ K := by linarith
  have hK0 : (0:ℝ) < K := by linarith
  have hT0 : 0 < T := by positivity
  have hq1 : 1 ≤ q := Real.one_le_rpow hn1 (by norm_num)
  have hq0 : 0 < q := by linarith
  have hnT : (n:ℝ) = T^3 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hTv : (n:ℝ)^(-(1/3):ℝ) = 1/T :=
    (Real.rpow_neg hn0.le _).trans (one_div _).symm
  have hKT : (K:ℝ)^5 ≤ T := by
    refine (pow_le_pow_left₀ hK0.le hK1 5).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, hT]; norm_num
  have hKn' : (K:ℝ) ≤ n := hK1.trans (Real.rpow_le_self_of_one_le hn1 (by norm_num))
  let ℓ := 1/(K:ℝ)
  have hℓ : 0 < ℓ := one_div_pos.mpr hK0
  have c1 : ℓ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hK4
  have c2 : M*ℓ ≤ 1/4 := by rw [mul_one_div, div_le_iff₀ hK0]; linarith
  have c3 : 1 ≤ ℓ^5*T := by
    rw [div_pow, one_pow, one_div_mul_eq_div, one_le_div (by positivity)]; exact hKT
  have c4 : 144 ≤ ℓ*T := by
    rw [one_div_mul_eq_div, le_div_iff₀ hK0]
    have h2 := pow_le_pow_left₀ (by norm_num) hK4 4
    have h3 := mul_le_mul_of_nonneg_right h2 hK0.le
    rw [show (K:ℝ)^4*K = K^5 by ring] at h3
    linarith
  have hend (J : ℕ) : ends n (J+1) = ends n J + ℓ := by
    simp only [ends, ℓ, ← hKdef]; push_cast; ring
  have hends (J : ℕ) (hJ : J < K) : 0 ≤ ends n J ∧ ends n J + ℓ ≤ 1 := by
    refine ⟨by unfold ends; positivity, ?_⟩
    rw [← hend, ends, div_le_one (by exact_mod_cast hK0)]
    exact_mod_cast hJ
  -- one block
  have hblock (J : ℕ) : ∃ S : Set Batch, MeasurableSet S ∧ (J < K →
      (iidLaw (densLaw (ext f)) n).real {X | draw n X ∈ Sᶜ} ≤ (C 300/q)^300 + |Cr|/(n:ℝ)^3 ∧
      ∀ w ∈ S, |val (ext f) n 0 noCount K (ends n) J w -
        val (ext f) n (η/T) (A n) K (ends n) J w| ≤
        η/T*(Γ*(q*(T^2*ℓ) + T^2*∫ x in ends n J..ends n J + ℓ, g x^2)) +
          val (ext f) n 0 noCount K (ends n) J w) := by
    by_cases hJ : J < K
    · obtain ⟨S, h2, h3, h4⟩ := main (ext f) g M (ends n J) ℓ T q η (|Cr|/(n:ℝ)^3) n (J ≠ 0)
        (J+1 ≠ K) (A n J) hD hM0.le (fun x _ => hM x) hℓ c1 c2 (hends J hJ).1 (hends J hJ).2 c4 c3
        hnT hT0 hq1 h0 h1 (hend J ▸ hA n J hJ) fun F G hF hFM => by
          obtain ⟨E, -, h5, h6⟩ := hCr F G hF hFM n hn
          refine ⟨E, h5.trans (by gcongr; exact le_abs_self _), fun X hX => ?_⟩
          have := h6 X hX
          rwa [RegSample, hTv] at this
      refine ⟨S, h2, fun _ => ⟨h3 300, fun w hw => ?_⟩⟩
      have h5 := h4 w hw
      rw [val, val, hend]
      exact h5
    · exact ⟨univ, MeasurableSet.univ, fun h' => (hJ h').elim⟩
  choose S hS1 hS2 using hblock
  obtain ⟨E₀, m0, p0, r0⟩ := hCr (ext f) g hD (fun x _ => (hM x).trans (by linarith)) n hn
  have hPE : (iidLaw (densLaw (ext f)) n) = sampleLaw f n := by rw [h.law_ext]
  let E := E₀ ∩ ⋂ J ∈ Finset.range K, {X | draw n X ∈ S J}
  have hEm : MeasurableSet E := m0.inter
    (Finset.measurableSet_biInter _ fun J _ => measurable_draw n (hS1 J))
  refine ⟨E, hEm, ?_, fun X hX J hJ => ?_⟩
  · -- the probability
    have := hD.prob
    rw [← hPE]
    have h2 : Eᶜ ⊆ E₀ᶜ ∪ ⋃ J ∈ Finset.range K, {X | draw n X ∈ (S J)ᶜ} := by
      intro X hX
      by_contra h3
      simp only [mem_union, mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_or, not_exists,
        not_not] at h3
      exact hX ⟨h3.1, mem_iInter₂.mpr fun J hJ => h3.2 J hJ⟩
    have h3 : (iidLaw (densLaw (ext f)) n).real (⋃ J ∈ Finset.range K, {X | draw n X ∈ (S J)ᶜ}) ≤
        K*((C 300/q)^300 + |Cr|/(n:ℝ)^3) := by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
        fun J hJ => (hS2 J (Finset.mem_range.mp hJ)).1).trans_eq ?_)
      rw [Finset.card_range, nsmul_eq_mul]
    have h4 : (C 300/q)^300 = C 300^300/(n:ℝ)^4 := by
      rw [div_pow, hq]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast]; norm_num
    have h5 : K*((C 300/q)^300 + |Cr|/(n:ℝ)^3) ≤ (C 300^300 + |Cr|)/(n:ℝ)^2 := by
      have h6 : C 300^300/(n:ℝ)^4 ≤ C 300^300/(n:ℝ)^3 :=
        div_le_div_of_nonneg_left (pow_nonneg (hC 300).le _) (by positivity)
          (pow_le_pow_right₀ hn1 (by norm_num))
      have h7 : 0 ≤ C 300^300 := pow_nonneg (hC 300).le _
      rw [h4]
      calc _ ≤ (n:ℝ)*(C 300^300/(n:ℝ)^3 + |Cr|/(n:ℝ)^3) :=
            mul_le_mul hKn' (add_le_add h6 le_rfl) (by positivity) hn0.le
        _ = _ := by field_simp
    have h6 : Cr/(n:ℝ)^3 ≤ |Cr|/(n:ℝ)^2 :=
      div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity)
        (pow_le_pow_right₀ hn1 (by norm_num))
    calc _ ≤ _ := measureReal_mono h2 (measure_ne_top _ _)
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ |Cr|/(n:ℝ)^2 + (C 300^300 + |Cr|)/(n:ℝ)^2 :=
        add_le_add (p0.trans h6) (h3.trans h5)
      _ = _ := by ring
  · -- the bound
    have h2 := (hS2 J hJ).2 _ (mem_iInter₂.mp hX.2 J (Finset.mem_range.mpr hJ))
    refine h2.trans ?_
    have hz : IsBlocks K (ends n) (1/T) := ends_blocks hn (by
      rw [← hKdef, mul_one_div, div_le_one hT0]
      exact (le_self_pow₀ (by linarith) (by norm_num)).trans hKT)
    have h3 := r0 X hX.1
    rw [RegSample, hTv] at h3
    have h4 := (val_zero_le hD hn hz (one_div_pos.mpr hT0) h3 hJ).2
    have e : ∫ x in ends n J..ends n (J+1), g x^2 = ∫ x in ends n J..ends n (J+1), deriv f x^2 := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      have h5 := hends J hJ
      rw [uIoc_of_le (by rw [hend]; linarith), hend] at hx
      simp only [g]
      rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨h5.1.trans_lt hx.1, hx.2.trans h5.2⟩)]
    rw [← hend, e]
    rw [e, hend, add_sub_cancel_left] at h4
    rw [← hend] at h4
    rw [blockBound, ← hKdef]
    set I := ∫ x in ends n J..ends n (J+1), deriv f x^2
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall
      (by rw [hend]; linarith) fun _ => sq_nonneg _
    have h5 : q*(ℓ/(1/T)) + 4*n*(1/T)^2*I = T*(q/K) + 4*(T*I) := by
      rw [hnT]; simp only [ℓ]; field_simp
    have h6 : η/T*(Γ*(q*(T^2*ℓ) + T^2*I)) = η*(Γ*(T*(q/K + I))) := by
      simp only [ℓ]; field_simp
    have h7 : 0 ≤ T*(q/K) := by positivity
    have h8 : 0 ≤ T*I := by positivity
    have h9 : 0 ≤ Γ*(T*(q/K + I)) := by positivity
    have h10 := mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith) h9
    rw [h5] at h4
    rw [h6]
    linarith

end OracleCount.AlmostSure

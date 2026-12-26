module

public import TameBins.SureCritEnd
public import TameBins.SureLight
public import TameBins.SureFinite
public import TameBins.TotalCritical
import Mathlib.Tactic

/-!
# The count and the contents off rare events at index 3/2

`central_critical`: at index `3/2`, with an infinite integral of the rate, the sums over all best
histograms are nearly constant, off events whose probabilities have a finite sum. `critical_holds`: the
formula for the numbers of bins off rare events. `sure_total_law`: the same for all densities.
`sure_contents_law`: the contents law off rare events.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Sparse.Ends TameBins.Profile.Tails TameBins.Profile.Tails.CritRange TameBins.Total
open TameBins.Profile
open OracleCount (borelMass borelMass_nonneg)
open OracleCount.SharpCount (countC countC_pos)
open TameBins.Profile.Tails.Law (borel_sum)

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {e : End} {a K Λ : ℝ} {g : ℕ → ℝ} {n : ℕ}
  {H : Finset End}

/-- The scale is at most of the order `n`. -/
theorem top_order (hf : Density f) (h : Arms f H a) (hΛ : 2 ≤ Λ) :
    ∀ᶠ n : ℕ in atTop, ∫ x, Total.top f n x ≤ 4 * (H.card + 1) * n := by
  set c : ℝ := 1 / (4 * (H.card + 1)) with hc
  have hc0 : 0 < c := by positivity
  filter_upwards [h.size hf hΛ hc0] with n ⟨h1, _, h3, h4⟩
  set T := ∫ x, Total.top f n x
  have h5 : rows f H Λ a n ≤ ∑ e ∈ H, (2 * (c * T) + 2 * n) := by
    rw [rows, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => (row_le hf (h.crit e he) n (le_stop _ _ _ _)
      (by linarith [(h.crit e he).crit.one_le])).trans (by linarith [h3 e he])
  rw [Finset.sum_const, nsmul_eq_mul] at h5
  have h6 := (abs_le.1 h4).2
  have h7 : c * (4 * (H.card + 1)) = 1 := by rw [hc]; field_simp
  have h8 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  have h9 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h10 : (H.card : ℝ) * (2 * (c * T)) + c * T ≤ 1 / 2 * T := by
    have : (H.card : ℝ) * (2 * (c * T)) + c * T = (2 * H.card + 1) * c * T := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ h1.le
    nlinarith
  nlinarith

/-- For each `n` a set with nearly constant sums, and a small price of the rest. -/
theorem central_step (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (hidx : index f = 3 / 2)
    (hr : ¬Integrable (rate f)) (hg : ∀ k, |g k| ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (L M : ℝ), 0 ≤ M ∧ (∀ᶠ n : ℕ in atTop, 0 < ∫ x, Total.top f n x ∧ (n : ℝ) ^ (2 / 3 : ℝ) ≤
      θ * ∫ x, Total.top f n x) ∧ ∀ᶠ n : ℕ in atTop, ∃ (c₀ : ℝ) (U : Set ℝ),
        Price D f n Uᶜ univ (θ * ∫ x, Total.top f n x) M ∧
        (samples f n).real {X | ¬Central f D g U c₀ (θ * ∫ x, Total.top f n x) X} ≤ L * (n : ℝ) ^ (-2 : ℝ) := by
  classical
  have hd := hf.density
  obtain ⟨Λ, Mo, hΛ, hMo, hfam⟩ := end_fam
  obtain ⟨H, hH, harms⟩ := exists_arms hf hl hidx hr
  obtain ⟨a, ha, hbal⟩ := (harms.and ((Finset.eventually_all H).2 fun e he =>
    exists_bal hf ((hH e).1 he))).exists
  have hvv : Tendsto (fun m : ℕ => vv m 0) atTop atTop := by
    unfold vv
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two))
  obtain ⟨m, hb, hrest, hI, ham⟩ := (hvv.eventually (harms.and ((critical_rest hf hl hD hidx hH).and
    (((Finset.eventually_all H).2 fun e _ => (psi_tail hd e).eventually_le_const
      (show (0 : ℝ) < 1 / 2 by norm_num)).and (eventually_gt_atTop a))))).exists
  obtain ⟨Kr, Mr, hKr, hMr, hrest⟩ := hrest
  set h₀ : ℝ := H.card + 1 with hh₀
  have hc0 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  have hh1 : 1 ≤ h₀ := by linarith
  set K : ℝ := 4 * h₀ with hK
  have hM2 := hMo 2
  -- the small number
  set ε : ℝ := min (1 / K) (min 1 (θ / (51 * (1 + Mo 2)))) / h₀ with hε
  have hε0 : 0 < ε := by positivity
  have hεh : H.card * ε ≤ min (1 / K) (min 1 (θ / (51 * (1 + Mo 2)))) := by
    calc _ ≤ h₀ * ε := by gcongr; linarith
      _ = _ := by rw [hε]; field_simp
  have w1 : H.card * ε ≤ 1 / K := hεh.trans (min_le_left _ _)
  have w2 : H.card * ε ≤ 1 := hεh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have w3 : H.card * ε * (1 + Mo 2) * 51 ≤ θ := by
    have := hεh.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have w4 : 0 ≤ H.card * ε := by positivity
  have w5 : H.card * ε * 51 ≤ θ := by nlinarith [mul_nonneg w4 hM2]
  set c : ℝ := min (min (1 / (2 * K)) (ε / (32 * Λ))) (min (θ / (2 * (Kr + 1))) (min 1 θ)) with hc
  have hc1 : 0 < c := by positivity
  have hsize := hb.size hd hΛ hc1
  refine ⟨5 * h₀, Mr + (H.card + 1), by positivity, hsize.mono fun n h => ⟨h.1, h.2.1.trans
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      h.1.le)⟩, ?_⟩
  filter_upwards [hsize, top_order hd hb hΛ, hrest, eventually_gt_atTop 0,
    (Finset.eventually_all H).2 fun e he => hfam f D e a m hd hD (hbal e he) ham.le (hI e he) ε K hε0
      (by linarith), Fam.centre hd hD hg hMo (show (0 : ℝ) < 1 / 200 by norm_num) hθ]
    with n ⟨s1, s2, s3, s4⟩ s5 hrest hn hfam hcen
  have := hd.prob_samples n
  set T := ∫ x, Total.top f n x
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have cle {y : ℝ} (hy : c ≤ y) : c * T ≤ y * T := mul_le_mul_of_nonneg_right hy s1.le
  have c1 : c * T ≤ 1 * T := cle ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrow (e : End) (he : e ∈ H) : (n : ℝ) ^ (2 / 3 : ℝ) *
      ∫ u in vv m 0..rowEnd (e.psi f) Λ (vv m 0) n, e.psi (rate f) u ≤ 2 * T := by
    have h1 : rows f H Λ (vv m 0) n ≤ 2 * T := by linarith [(abs_le.1 s4).1]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun e : End => ∫ u in vv m 0..rowEnd (e.psi f) Λ (vv m 0) n, e.psi (rate f) u)
      (fun e he => intervalIntegral.integral_nonneg (le_stop (e.psi f) Λ (vv m 0) n)
      fun u hu => (hb.crit e he).crit.nonneg hu.1) he) (by positivity)) h1
  have hF (e : End) (he : e ∈ H) := hfam e he T s1 s5 (by linarith)
    ((s3 e he).trans (cle (min_le_left _ _))) (hrow e he)
  choose! G N f1 f2 f3 using hF
  let U (e : End) : Set ℝ := Shells e.z e.σ (jd e m) (kd e) 0 (N e)
  have hdis : ∀ e ∈ H, ∀ e' ∈ H, e ≠ e' → Disjoint (U e) (U e') := by
    have h1 (e : End) : U e ⊆ e.arm a := (shells_sub (Nat.zero_le _)).trans
      (image_mono fun u hu => ham.trans_le hu.1)
    exact fun e he e' he' h => (ha.dis e he e' he' h).mono (h1 e) (h1 e')
  have hF := Fam.biUnion H (fun e he => (f2 e he).weaken (A' := ⋂ e ∈ H, G e) (fun _ => le_rfl) hMo
    (iInter₂_subset e he)) hdis
  simp only [Finset.sum_const, nsmul_eq_mul] at hF
  have hq0 : 0 ≤ (n : ℝ) ^ (-(1 / 200) : ℝ) * T ^ 2 := by positivity
  obtain ⟨c₀, hc₀⟩ := hcen T _ _ _ _ _ _ s1 hF
    (by
      calc _ = H.card * ε * T := by ring
        _ ≤ 1 / K * (K * n) := by gcongr
        _ = n := by rw [one_div, inv_mul_cancel_left₀ (by positivity)])
    (by nlinarith) (by nlinarith) (by nlinarith)
  refine ⟨c₀, ⋃ e ∈ H, U e, ?_, hc₀.trans ?_⟩
  · -- the rest
    have h1 : ∀ s ⊆ H, Price D f n (⋃ e ∈ s, e.pt '' Ici (vv m (N e))) univ
        (s.card * (2 * ε * T)) (s.card + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simpa using (price_empty hd D hn le_rfl).mono hd subset_rfl .univ
          (wt_mono (empty_subset _) zero_le_one le_rfl) le_rfl
      | insert e s hes ih =>
        intro hs
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hes]
        refine (((tally_price hd D hn (e.measurableSet_slice measurableSet_Ici)).weaken hd subset_rfl
          zero_le_one le_rfl (f3 e (hs (Finset.mem_insert_self e s)))).union hd
            (ih fun x hx => hs (Finset.mem_insert_of_mem hx))).weaken hd subset_rfl (by positivity) ?_ ?_
        all_goals push_cast; linarith
    refine (hrest.union hd (h1 H subset_rfl)).weaken hd (fun x hx => ?_) (by positivity) le_rfl ?_
    · by_cases h2 : x ∈ ⋃ e ∈ H, e.arm (vv m 0)
      · obtain ⟨e, he, u, hu, rfl⟩ := mem_iUnion₂.1 h2
        refine .inr (mem_iUnion₂.2 ⟨e, he, u, ?_, rfl⟩)
        by_contra h3
        exact hx (mem_iUnion₂.2 ⟨e, he, sub_shells ⟨u, ⟨hu, not_le.1 h3⟩, rfl⟩⟩)
      · exact .inl h2
    · have h2 : Kr * (n : ℝ) ^ (2 / 3 : ℝ) ≤ θ / 2 * T := by
        have h3 := s2.trans (cle ((min_le_right _ _).trans (min_le_left _ _)))
        calc _ ≤ Kr * (θ / (2 * (Kr + 1)) * T) := by gcongr
          _ ≤ (Kr + 1) * (θ / (2 * (Kr + 1)) * T) := by gcongr; linarith
          _ = _ := by field_simp
      nlinarith
  · have h1 : (samples f n).real (⋂ e ∈ H, G e)ᶜ ≤ H.card * (3 / (n : ℝ) ^ 2) := by
      rw [compl_iInter₂]
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum f1).trans (le_of_eq ?_))
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
      rw [Real.rpow_neg hn0.le, one_div]; norm_cast
    rw [h2]
    have h3 : 0 < 1 / (n : ℝ) ^ 2 := by positivity
    have h4 : 3 / (n : ℝ) ^ 2 = 3 * (1 / (n : ℝ) ^ 2) := by ring
    rw [h4] at h1
    nlinarith

/-- **The sums are nearly constant** at index `3/2`. -/
theorem central_critical (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (hidx : index f = 3 / 2)
    (hr : ¬Integrable (rate f)) (hg : ∀ k, |g k| ≤ 1) :
    Centred f D g fun n => ∫ x, Total.top f n x := by
  intro θ hθ
  have hd := hf.density
  obtain ⟨L, M, hM, hT, h⟩ := central_step hf hl hD hidx hr hg (show 0 < θ / 8 by positivity)
  have h' : ∀ n : ℕ, ∃ (c₀ : ℝ) (U : Set ℝ), (∃ (c₀ : ℝ) (U : Set ℝ),
      Price D f n Uᶜ univ (θ / 8 * ∫ x, Total.top f n x) M ∧ (samples f n).real
        {X | ¬Central f D g U c₀ (θ / 8 * ∫ x, Total.top f n x) X} ≤ L * (n : ℝ) ^ (-2 : ℝ)) →
      Price D f n Uᶜ univ (θ / 8 * ∫ x, Total.top f n x) M ∧ (samples f n).real
        {X | ¬Central f D g U c₀ (θ / 8 * ∫ x, Total.top f n x) X} ≤ L * (n : ℝ) ^ (-2 : ℝ) := fun n => by
    by_cases h : ∃ (c₀ : ℝ) (U : Set ℝ),
      Price D f n Uᶜ univ (θ / 8 * ∫ x, Total.top f n x) M ∧ (samples f n).real
        {X | ¬Central f D g U c₀ (θ / 8 * ∫ x, Total.top f n x) X} ≤ L * (n : ℝ) ^ (-2 : ℝ)
    · obtain ⟨c₀, U, h1⟩ := h; exact ⟨c₀, U, fun _ => h1⟩
    · exact ⟨0, ∅, fun h1 => absurd h1 h⟩
  choose c U hcU using h'
  have k1 := Price.allBut hd hM (h.mono fun n hn => (hcU n hn).1)
  have k2 : AllBut f fun n X => Central f D g (U n) (c n) (θ / 8 * ∫ x, Total.top f n x) X :=
    AllBut.of_bound ((Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1)).mul_left L)
      (h.mono fun n hn => (hcU n hn).2)
  refine ⟨c, (k1.and hd k2).transfer hd ?_⟩
  filter_upwards [hT, eventually_ge_atTop 1] with n ⟨t1, t2⟩ hn
  filter_upwards [ae_fine hd D n, ae_best_nonempty hd hD n] with X hX hne ⟨j1, j2⟩
  have hD' : D.Nonempty := by obtain ⟨a, ha, -⟩ := hd.exists_lt hD; exact ⟨a, ha⟩
  have h3 : (n : ℝ) ^ (16 / 25 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have hp := mul_pos hθ t1
  have k5 := j2 _ fun c' hc' => j1.best hd hD.interval hD' hX hc'
  exact ⟨fun c' hc' => (k5.1 c' hc').trans (by linarith), fun h => by
    obtain ⟨c', h1, h2⟩ := k5.2 h
    exact ⟨c', h1, by linarith⟩⟩

/-- **The count and the contents off rare events** at index `3/2`. -/
theorem critical_sure (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (hidx : index f = 3 / 2)
    (hr : ¬Integrable (rate f)) {ε : ℝ} (hε : 0 < ε) : Surely f D fun n c =>
      |(c.length : ℝ) / (∫ x, Total.top f n x) - countC| ≤ ε ∧
      ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε := by
  obtain ⟨ρ, hρ⟩ := profile_goal
  have h := critical_scaled hρ hf hl hD hidx hr
  have e0 : countC * mass₀ 0 = countC := by simp [mass₀]
  have e1 (k : ℕ) : countC * mass₀ (k + 1) / (countC * mass₀ 0) = borelMass (k + 1) := by
    rw [e0, mass₀, ite_eq_right k.succ_ne_zero, mul_div_cancel_left₀ _ countC_pos.ne']
  exact sure_of_centred hf.density hD h.pos (fun g hg => central_critical hf hl hD hidx hr hg)
    countC_pos (by simpa only [e0] using h.count) (by simpa only [e1] using h.shares) hε

/-- **One formula off rare events, for all densities in the class.** -/
theorem sure_total_law (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hs : ∃ x, deriv f x ≠ 0) : SureHolds ρ f D := by
  by_cases h : index f ≠ 3 / 2 ∨ Integrable (rate f)
  · exact sure_total_all hρ hf hl hD hs h
  · obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 := not_not.1 h1
    have hS := critical_scaled hρ hf hl hD h1 h2
    exact sure_holds_of hf.density countC_pos (fun _ => borelMass_nonneg _) borel_sum
      (fun _ hε => ⟨_, hS.pos, critical_sure hf hl hD h1 h2 hε⟩) (hS.holds hρ hf.density)

end TameBins.Sure

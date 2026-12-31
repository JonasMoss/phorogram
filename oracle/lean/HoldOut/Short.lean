import HoldOut.Main
import HoldOut.Span
import ShortBins.Main

/-! # Hold-out at least widths far below 1/n -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.HoldOut
open BinNumber FrequencyRule SharpRisk GeneralPilot CountCurve ShortBins

variable {f : ℝ → ℝ} {κ : ℝ} {b v : ℕ → ℕ} {w τ : ℕ → ℝ}

/-- The limit of the least loss, without a choice in the statement. -/
theorem short_limit (h : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hκ : 0 < κ) (hw : ∀ n, 0 < w n) (hw1 : ∀ n, w n ≤ 1)
    (hr : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2*w n ∧ n^2*w n ≤ (n:ℝ)^(3/5-κ))
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ} (hc : ∀ n, Fits (w n) (τ n) (c n)) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*meanHindsight f (c n)) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))/3^(1/3:ℝ))) := by
  have hK : ∀ n, ∃ K, PerfectChoice f (c n) K := fun n => by
    have := numbers_finite (hw n)
    have : Nonempty (Numbers (w n)) := ⟨⟨1, le_rfl, by simpa using hw1 n⟩⟩
    obtain ⟨K, h1, h2⟩ := exists_least
      (S := fun X k => FrequencyRule.score X (cutBins (c n k X)) + meanGap f (c n) k)
      fun k => ((hc n).score_meas (hw n) k).add_const _
    exact ⟨K, h1, h2⟩
  choose K hK using hK
  exact (perfect_short h hpos hne hκ hr hτ hc hK).2.2

/-- What the width, the tolerance and the mean of the least loss are at one sample size. -/
def Row (f : ℝ → ℝ) (m : ℕ) (x : ℝ × ℝ × ℝ) : Prop := 0 < x.1 ∧ x.1 ≤ 1 ∧
  ∃ c : ∀ k : Numbers x.1, (Fin m → ℝ) → Fin (k + 1) → ℝ, Fits x.1 x.2.1 c ∧ meanHindsight f c = x.2.2

/-- **The least loss is stable in the sample size, at widths far below 1/n.** -/
theorem short_sizes (h : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hb : Close b) (hκ : 0 < κ) (hw : ∀ n, 0 < w n) (hw1 : ∀ n, w n ≤ 1)
    (hr : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2*w n ∧ n^2*w n ≤ (n:ℝ)^(3/5-κ)) (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {a : ∀ n, ∀ k : Numbers (w n), (Fin (b n) → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (ha : ∀ n, Fits (w n) (τ n) (a n)) :
    Tendsto (fun n => meanHindsight f (a n)/meanHindsight f (c n)) atTop (𝓝 1) := by
  refine reduce (φ := id) (q := fun n => meanHindsight f (a n)/meanHindsight f (c n)) strictMono_id hb
    fun ψ hψ s1 s2 => ?_
  simp only [id] at s1 s2 ⊢
  have tN := hψ.tendsto_atTop
  have tB : Tendsto (fun i => b (ψ i)) atTop atTop := hb.top.comp tN
  have tr : Tendsto (fun i => (b (ψ i):ℝ)/ψ i) atTop (𝓝 1) := hb.ratio.comp tN
  have hκ' : κ ≤ 3/10 := by
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (hr.and (eventually_ge_atTop 2)).exists
    have h4 : (1:ℝ) < n := by exact_mod_cast h3
    have := (Real.rpow_le_rpow_left_iff h4).mp (h1.trans h2)
    linarith
  -- the widths elsewhere
  have hrow : ∀ m, ∃ y, Row f m (spare m, 1/((m:ℝ)+1), y) := fun m => by
    choose d d1 d2 using fun k : Numbers (spare m) => exists_nearBest m (spare_pos m) k.2.1 k.2.2
      (show 0 < 1/((m:ℝ)+1) by positivity)
    have hd : Fits (spare m) (1/((m:ℝ)+1)) d := ⟨d1, d2⟩
    exact ⟨meanHindsight f d, spare_pos m, spare_le m, d, hd, rfl⟩
  choose y hy using hrow
  obtain ⟨u, hu, hP, hG⟩ := merge_two s1 s2 (fun n => (w n, τ n, meanHindsight f (c n)))
    (fun n => (w n, τ n, meanHindsight f (a n))) (fun m => (spare m, 1/((m:ℝ)+1), y m))
  have hR := hP (Row f) (fun i => ⟨hw _, hw1 _, c _, hc _, rfl⟩) (fun i => ⟨hw _, hw1 _, a _, ha _, rfl⟩) hy
  have half : ∀ᶠ i in atTop, 0 < (b (ψ i):ℝ) ∧ (ψ i:ℝ)/2 ≤ b (ψ i) ∧ (b (ψ i):ℝ) ≤ ψ i := by
    filter_upwards [tr.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)), tN.eventually_gt_atTop 0,
      tB.eventually_gt_atTop 0] with i h1 h2 h3
    have h4 : (0:ℝ) < ψ i := by exact_mod_cast h2
    rw [lt_div_iff₀ h4] at h1
    exact ⟨by exact_mod_cast h3, by linarith, Nat.cast_le.mpr (s1 i).le⟩
  have hrN := tN.eventually hr
  -- the range
  have l1 := hG (fun m z => (m:ℝ)^2*z.1/(m:ℝ)^(κ/2)) atTop (first_low tN hκ hrN)
    (second_low tN hκ (fun i => hw _) hrN half) (spare_low hκ' hκ)
  have l2 := hG (fun m z => (m:ℝ)^2*z.1/(m:ℝ)^(3/5-κ/2)) (𝓝 0) (first_high tN hκ (fun i => hw _) hrN)
    (second_high tN hκ (fun i => hw _) hrN half hκ') (spare_high hκ' hκ)
  have l3 := hG (fun m z => ((m:ℝ)^2*z.1)^(2/3:ℝ)*z.2.1) (𝓝 0) (hτ.comp tN)
    (by
      refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (Real.rpow_nonneg
        (mul_nonneg (sq_nonneg _) (hw _).le) _) (hτ0 _)) ?_ (hτ.comp tN)
      filter_upwards [half] with i ⟨h2, h3, h5⟩
      have h6 := hw (ψ i)
      have h7 := hτ0 (ψ i)
      simp only [Function.comp]
      gcongr)
    spare_tol
  choose r1 r2 d hd hdv using hR
  have hrange : ∀ᶠ m : ℕ in atTop, (m:ℝ)^(κ/2) ≤ m^2*(u m).1 ∧ m^2*(u m).1 ≤ (m:ℝ)^(3/5-κ/2) := by
    filter_upwards [l1.eventually_ge_atTop 1, l2.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0]
      with m h1 h2 h3
    have h4 : (0:ℝ) < m := by exact_mod_cast h3
    exact ⟨(one_le_div (by positivity)).mp h1, ((div_lt_one (by positivity)).mp h2).le⟩
  have lim := short_limit h hpos hne (half_pos hκ) r1 r2 hrange l3 hd
  set L := (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))/3^(1/3:ℝ) with hL
  have hL0 : 0 < L := by
    have hg : Good f := ⟨h, hpos, hne⟩
    have := cst_pos h hne
    rw [hL, ← const_eq hg]; positivity
  have a1 : Tendsto (fun i => ((ψ i:ℝ)^2*w (ψ i))^(2/3:ℝ)*meanHindsight f (c (ψ i))) atTop (𝓝 L) :=
    (lim.comp tN).congr fun i => by simp only [Function.comp, hdv, (hu i).1]
  have a2 : Tendsto (fun i => ((b (ψ i):ℝ)^2*w (ψ i))^(2/3:ℝ)*meanHindsight f (a (ψ i))) atTop (𝓝 L) :=
    (lim.comp tB).congr fun i => by simp only [Function.comp, hdv, (hu i).2]
  have a3 := (tr.pow 2).rpow_const (p := 2/3) (Or.inl (by norm_num))
  rw [one_pow, Real.one_rpow] at a3
  have a4 := (a2.div a1 hL0.ne').div a3 one_ne_zero
  rw [div_self hL0.ne', div_one] at a4
  refine a4.congr' ?_
  filter_upwards [half, a1.eventually (lt_mem_nhds hL0)] with i ⟨h2, h3, h5⟩ h7
  have h4 : (0:ℝ) < ψ i := h2.trans_le h5
  have h6 := hw (ψ i)
  have h8 : 0 < meanHindsight f (c (ψ i)) := (mul_pos_iff_of_pos_left (by positivity)).mp h7
  have h9 : 0 < w (ψ i)^(2/3:ℝ) := by positivity
  simp only [Pi.div_apply]
  rw [div_pow, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) h6.le,
    Real.mul_rpow (by positivity) h6.le]
  field_simp

/-- **Hold-out matches hindsight at least widths far below 1/n.** Draw n observations independently from
a density f on [0,1] that is absolutely continuous with a square-integrable derivative, positive, and
not uniform. Let n^κ ≤ n² w ≤ n^(3/5-κ) for all large n, for some κ > 0. Split the sample into b
training and v validation observations, with b/n → 1 and v (n² w)^(1/3) / (n log² n) → ∞. Fit as in
`hold_out`, with (n² w)^(2/3) τ → 0. Then the mean loss of the training fit with K bins, divided by the
mean of the least loss over k of the fits to the full sample, tends to one. -/
theorem hold_out_short (h : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hκ : 0 < κ) (hw : ∀ n, 0 < w n)
    (hr : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2*w n ∧ n^2*w n ≤ (n:ℝ)^(3/5-κ)) (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    {s : ∀ n, Fin (b n) ⊕ Fin (v n) → Fin n} (hs : ∀ n, Function.Injective (s n))
    (hb : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 1))
    (hv : Tendsto (fun n : ℕ => (v n:ℝ)*((n:ℝ)^2*w n)^(1/3:ℝ)/(n*Real.log n^2)) atTop atTop)
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {a : ∀ n, ∀ k : Numbers (w n), (Fin (b n) → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (ha : ∀ n, Fits (w n) (τ n) (a n))
    {K : ∀ n, (Fin n → ℝ) → Numbers (w n)} (hK : ∀ n, Rule (a n) (s n) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (a n) (K n X) (train (s n) X) ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) := by
  have hw1 : ∀ n, w n ≤ 1 := fun n => by
    have h1 := (K n fun _ => 0).2
    have h2 : (1:ℝ) ≤ ((K n fun _ => 0 : Numbers (w n)):ℕ) := by exact_mod_cast h1.1
    exact (le_mul_of_one_le_left (hw n).le h2).trans h1.2
  have hv0 : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [hv.eventually_gt_atTop 0] with n h1
    rcases Nat.eq_zero_or_pos (v n) with h0 | h0
    · simp [h0] at h1
    · exact h0
  have hC : Close b := by
    refine ⟨?_, hb⟩
    filter_upwards [hv0] with n h1
    have := Fintype.card_le_of_injective _ (hs n)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨F₀, hF₀⟩ := density_bound h
  let F := max F₀ 1
  have hF : 0 < F := lt_max_of_lt_right one_pos
  have hsz := short_sizes h hpos hne hC hκ hw hw1 hr hτ0 hτ hc ha
  have lim := short_limit h hpos hne hκ hw hw1 hr hτ hc
  have hL0 : 0 < (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))/3^(1/3:ℝ) := by
    have hg : Good f := ⟨h, hpos, hne⟩
    have := cst_pos h hne
    rw [← const_eq hg]; positivity
  have hU : ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ)^2*w n := by
    filter_upwards [hr, eventually_ge_atTop 1] with n h1 h2
    exact (Real.one_le_rpow (by exact_mod_cast h2) hκ.le).trans h1.1
  -- the error of the selection against the least loss
  have hg : Tendsto (fun n : ℕ => (Real.log n^2/(n*w n*v n))/meanHindsight f (c n)) atTop (𝓝 0) := by
    have h1 := hv.inv_tendsto_atTop.div lim hL0.ne'
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [hU, eventually_gt_atTop 0, hv0, lim.eventually (lt_mem_nhds hL0), hlog] with n h1 h2 h3 h4 h5
    have h6 : (0:ℝ) < n := by exact_mod_cast h2
    have h7 : (0:ℝ) < v n := by exact_mod_cast h3
    have h8 := hw n
    set U := (n:ℝ)^2*w n with hUd
    have hU0 : 0 < U := by positivity
    have h9 : 0 < meanHindsight f (c n) := (mul_pos_iff_of_pos_left (by positivity)).mp h4
    have e1 : U^(1/3:ℝ)*U^(2/3:ℝ) = n*(n*w n) := by
      rw [← Real.rpow_add hU0]; norm_num; rw [hUd]; ring
    have h10 : 0 < U^(1/3:ℝ) := by positivity
    have h11 : 0 < U^(2/3:ℝ) := by positivity
    have h12 : 0 < Real.log n := by linarith
    simp only [Pi.div_apply, Pi.inv_apply, inv_div]
    rw [div_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
    calc _ = Real.log n^2*(n*(n*w n))*(v n*meanHindsight f (c n)) := by ring
      _ = _ := by rw [← e1]; ring
  refine conclude (Hb := fun n => meanHindsight f (a n)) (H := fun n => meanHindsight f (c n))
    (g := fun n : ℕ => Real.log n^2/(n*w n*v n)) (fun n => hind_nonneg) hsz hg
    fun e he he1 => ⟨32*(F/e + 6*F + 24), ?_⟩
  have hnw : ∀ᶠ n : ℕ in atTop, n*w n ≤ 1 := by
    filter_upwards [hr, eventually_ge_atTop 1] with n h1 h2
    have h3 : (1:ℝ) ≤ n := by exact_mod_cast h2
    have h4 : (n:ℝ)^(3/5-κ) ≤ n := by
      calc _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h3 (by linarith)
        _ = _ := Real.rpow_one _
    have h5 : (n:ℝ)*(n*w n) ≤ n*1 := by linarith [h1.2]
    exact le_of_mul_le_mul_left h5 (by linarith)
  filter_upwards [hv0, hlog, hU, hnw, eventually_ge_atTop 2,
    hb.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))] with n h1 h2 h3 h4 h5 h6
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast h5
  have hv' : (0:ℝ) < v n := by exact_mod_cast h1
  rw [lt_div_iff₀ (by linarith)] at h6
  have hb0 : 0 < b n := by
    have : (0:ℝ) < b n := by linarith
    exact_mod_cast this
  obtain ⟨-, s1, s2⟩ := selection h (F := F) (fun x => (hF₀ x).trans (le_max_left _ _)) hF (hw n) (hw1 n) hb0 h1
    (ha n) (hs n) (hK n) he
  refine ⟨s1, s2.trans ?_⟩
  have hx := hw n
  change _ + slack F e (w n) (b n) (v n) ≤ (1+e)*meanHindsight f (a n) + _
  refine add_le_add_right ?_ _
  have k1 : 1/w n ≤ (n:ℝ)^2 := by rw [div_le_iff₀ hx]; exact h3
  have k2 : Real.log (1/w n) ≤ 2*Real.log n := by
    have := Real.log_le_log (by positivity) k1
    rwa [Real.log_pow] at this
  have k0 : 0 ≤ Real.log (1/w n) := Real.log_nonneg ((one_le_div hx).mpr (hw1 n))
  have k3 : Real.log (1/w n+1) ≤ 3*Real.log n := by
    have : 1/w n + 1 ≤ (n:ℝ)^3 := by nlinarith [sq_nonneg ((n:ℝ))]
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_pow] at this
  have k5 : 0 ≤ Real.log (1/w n+1) := Real.log_nonneg (by linarith [one_div_pos.mpr hx])
  have hnx : 0 < n*w n := by positivity
  have k4 : F/e + 6*F + 3*(Real.log (1/w n+1) + 1)/(b n*w n) ≤ (F/e + 6*F + 24)*(Real.log n/(n*w n)) := by
    have j1 : 1 ≤ Real.log n/(n*w n) := (one_le_div hnx).mpr (h4.trans h2)
    have j2 : 3*(Real.log (1/w n+1) + 1)/(b n*w n) ≤ 24*(Real.log n/(n*w n)) := by
      calc _ ≤ 3*(4*Real.log n)/(n*w n/2) := by
            refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
            have := mul_le_mul_of_nonneg_right h6.le hx.le
            linarith
        _ = _ := by field_simp; norm_num
    have j3 : 0 ≤ F/e + 6*F := by positivity
    nlinarith [mul_le_mul_of_nonneg_left j1 j3]
  have k6 : 0 ≤ F/e + 6*F + 3*(Real.log (1/w n+1) + 1)/(b n*w n) := by positivity
  unfold slack
  calc _ ≤ 16*(2*Real.log n)*((F/e + 6*F + 24)*(Real.log n/(n*w n)))/v n := by gcongr
    _ = _ := by field_simp; norm_num

end OracleCount.HoldOut

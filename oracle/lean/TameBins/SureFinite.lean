module

public import TameBins.SureCentre
public import TameBins.SureOne
import Mathlib.Tactic

/-!
# The laws off rare events, for a finite integral

`sure_count_law`: the count law `CountLaw` with failure probabilities that have a finite sum.
`finite_holds`: the formula of `total_law` with such probabilities, if `∫ (f |f'|)^(1/3)` is finite.
`sure_total_all` and `sure_contents_all`: the formula and the contents law for each index but `3/2`,
and for index `3/2` if the integral is finite. `sure_all_ae` and `tame_all_ae`: the formula along
almost every sequence of observations.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (borelMass borelMass_nonneg sizeCount)
open OracleCount.SharpCount (countC countC_pos)
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends TameBins.Total
open TameBins.Profile.Tails.Law (borel_sum)
open TameBins.Profile.Tails.Contents (likely_mono)

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ}

theorem tot_one (c : List ℕ) : tot (fun _ => 1) c = c.length := by simp [tot]

theorem tot_single (k : ℕ) (c : List ℕ) : tot (fun j => if j = k then 1 else 0) c = c.count k := by
  induction c with
  | nil => simp [tot]
  | cons a c ih =>
    simp only [tot, List.map_cons, List.sum_cons, List.count_cons] at ih ⊢
    rw [ih]; by_cases h : a = k <;> simp [h, add_comm]

theorem borel_le_one (k : ℕ) : borelMass (k + 1) ≤ 1 :=
  le_hasSum borel_sum k fun _ _ => borelMass_nonneg _

/-- **From sums with a centre to the count and the contents**, for any scale. The limits in probability
are limits off rare events. -/
theorem sure_of_centred (hd : Density f) (hD : IsDomain f D) {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n)
    (hC : ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 1) → Centred f D g T) {J : ℝ} (hJ0 : 0 < J)
    (h1 : ∀ ε : ℝ, 0 < ε → Likely f D fun n c => |(c.length : ℝ) / T n - J| ≤ ε)
    (h2 : ∀ ε : ℝ, 0 < ε → Likely f D fun _ c => ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : Surely f D fun n c =>
      |(c.length : ℝ) / T n - J| ≤ ε ∧ ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε := by
  have base {ε : ℝ} (hε : 0 < ε) : Likely f D fun n c => |(c.length : ℝ) / T n - J| ≤ ε ∧
      ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε :=
    Total.likely_of hd (h1 ε hε) (h2 ε hε) (.of_forall fun _ _ a b => ⟨a, b⟩)
  have w1 {ε : ℝ} (hε : 0 < ε) : Surely f D fun n c =>
      |(c.length : ℝ) - J * T n| ≤ ε * T n := by
    have := surely_tot (g := fun _ => 1) (t := J) hd hD hT hC (fun _ => by simp) (fun ε hε => by
      simp only [tot_one]; exact likely_mono hd (base hε) fun n c h => h.1) hε
    simpa only [tot_one] using this
  have w2 (k : ℕ) {ε : ℝ} (hε : 0 < ε) : Surely f D fun n c =>
      |(c.count (k + 1) : ℝ) - J * borelMass (k + 1) * T n| ≤ ε * T n := by
    have := surely_tot (g := fun j => if j = k + 1 then 1 else 0) (t := J * borelMass (k + 1)) hd hD hT
      hC (fun _ => by split_ifs <;> simp) (fun ε hε => by
        simp only [tot_single]
        refine likely_mono hd (base (show 0 < min 1 (ε / (J + 2)) by positivity)) fun n c h => ?_
        obtain ⟨h1, h2⟩ := h
        set δ := min 1 (ε / (J + 2))
        have hδ1 : δ ≤ 1 := min_le_left _ _
        have hδ2 : δ * (J + 2) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        have h3 : |share c (k + 1) - borelMass (k + 1)| ≤ δ :=
          (((Total.summable_share c).sub borel_sum.summable).abs.le_tsum k
            fun _ _ => abs_nonneg _).trans h2
        have h4 := borel_le_one k
        have h5 := borelMass_nonneg (k + 1)
        set r := (c.length : ℝ) / T n
        have hr : |r| ≤ J + 1 := by
          have := abs_le.1 h1; exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
        have e : (c.count (k + 1) : ℝ) / T n - J * borelMass (k + 1) =
            r * (share c (k + 1) - borelMass (k + 1)) + (r - J) * borelMass (k + 1) := by
          rw [Total.count_eq_share]; simp only [r]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h5]
        have a1 := mul_le_mul hr h3 (abs_nonneg _) (by positivity)
        have a2 := mul_le_mul h1 h4 h5 ((abs_nonneg _).trans h1)
        linarith) hε
    simpa only [tot_single] using this
  -- finitely many sizes are enough
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - ε / 4 ≤ ∑ k ∈ Finset.range K, borelMass (k + 1) :=
    (Tendsto.eventually_const_le (by linarith : 1 - ε / 4 < 1) borel_sum.tendsto_sum_nat).exists
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ 2 * δ ≤ J ∧ K * (4 * δ / J) ≤ ε / 4 := by
    refine ⟨min (min ε (J / 2)) (ε * J / (16 * (K + 1))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · linarith [(min_le_left (min ε (J / 2)) (ε * J / (16 * (K + 1)))).trans (min_le_right _ _)]
    · have h1 := min_le_right (min ε (J / 2)) (ε * J / (16 * (K + 1)))
      set δ := min (min ε (J / 2)) (ε * J / (16 * (K + 1)))
      have h0 : 0 < δ := by positivity
      rw [le_div_iff₀ (by positivity)] at h1
      rw [mul_div_assoc', div_le_iff₀ hJ0]
      nlinarith
  refine ((w1 hδ).and hd (AllBut.forall_finset hd (Finset.range K) fun k _ => w2 k hδ)).transfer hd ?_
  filter_upwards [eventually_gt_atTop 0, hT] with n hn hT
  filter_upwards [Finite.ae_links hd hD n] with X hX ⟨k1, k2⟩
  refine ⟨k1.1, fun c hc => ?_⟩
  have h1 : |(c.length : ℝ) - J * T n| ≤ δ * T n := k1.2 c hc
  obtain ⟨B, -, hocc, hsize⟩ := hX.2 c hc 1 one_pos
  constructor
  · have e : (c.length : ℝ) / T n - J = (c.length - J * T n) / T n := by field_simp
    rw [e, abs_div, abs_of_pos hT, div_le_iff₀ hT]
    exact h1.trans (by gcongr)
  · have h2 : 0 < OracleCount.occupied X B := by
      have : (0 : ℝ) < OracleCount.occupied X B := by
        rw [hocc]; have := (abs_le.1 h1).1; nlinarith
      exact_mod_cast this
    have e1 (k : ℕ) : J * mass₀ (k + 1) / (J * mass₀ 0) = borelMass (k + 1) := by
      rw [show J * mass₀ 0 = J by simp [mass₀], mass₀, ite_eq_right k.succ_ne_zero,
        mul_div_cancel_left₀ _ hJ0.ne']
    have e0 : J * mass₀ 0 = J := by simp [mass₀]
    have h3 := Assembly.shares_law (W := fun k => J * mass₀ k) (A := T n) (δ := δ) (ε := ε) (K := K)
      hn h2 hT (by simpa only [e0] using hJ0) (fun k => by rw [e1]; exact borelMass_nonneg _)
      (by simpa only [e1] using borel_sum) (by simpa only [e1] using hK) (by simpa only [e0] using hδ2)
      (by simpa only [e0] using hδ3) (by simpa only [e0, hocc] using h1) fun k hk => by
        have h4 : |(c.count (k + 1) : ℝ) - J * borelMass (k + 1) * T n| ≤ δ * T n :=
          (k2 k (Finset.mem_range.2 hk)).2 c hc
        rw [hsize (k + 1) (by omega)]
        simpa [mass₀] using h4
    refine le_of_eq_of_le (tsum_congr fun k => ?_) h3
    rw [e1, hsize (k + 1) (by omega), hocc, share]

/-- **The count and the contents off rare events.** -/
theorem finite_sure (hf : Shape f) (hD : IsDomain f D) (hs : ∃ x, deriv f x ≠ 0)
    (hi : Integrable (rate f)) {ε : ℝ} (hε : 0 < ε) : Surely f D fun n c =>
      |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - countC * ∫ x, rate f x| ≤ ε ∧
      ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε := by
  have hd := hf.density
  have hI := Finite.rate_pos hf hi hs
  have base (ε : ℝ) (hε : 0 < ε) := Finite.likely hf hD hi hI window_goal few_goal flat_goal
    exhaust_goal hε
  exact sure_of_centred (T := scal) hd hD (eventually_gt_atTop 0 |>.mono fun n hn => scal_pos hn)
    (fun g hg => central_all hf hD hi hg) (mul_pos countC_pos (Finite.rate_pos hf hi hs))
    (fun ε hε => likely_mono hd (base ε hε) fun n c h => h.1)
    (fun ε hε => likely_mono hd (base ε hε) fun n c h => h.2) hε

/-- **The count law, off events whose probabilities have a finite sum.** -/
theorem sure_count_law : SureCountLaw :=
  ⟨countC, countC_pos, fun _ _ hf hD hs hi =>
    ⟨Finite.rate_pos hf hi hs, fun _ hε => finite_sure hf hD hs hi hε⟩⟩

/-- **One formula off rare events**, if the integral of the rate is finite. -/
theorem finite_holds (hρ : IsProfile ρ) (hf : Shape f) (hD : IsDomain f D)
    (hs : ∃ x, deriv f x ≠ 0) (hi : Integrable (rate f)) : SureHolds ρ f D :=
  sure_holds_of hf.density (mul_pos countC_pos (Finite.rate_pos hf hi hs))
    (fun _ => borelMass_nonneg _) borel_sum
    (fun _ hε => ⟨scal, (eventually_gt_atTop 0).mono fun _ hn => scal_pos hn,
      finite_sure hf hD hs hi hε⟩)
    ((finite_scaled hρ hf hD hs hi).holds hρ hf.density)

/-- **One formula off rare events**, for each index but `3/2`, and for index `3/2` if the integral of
the rate is finite. -/
theorem sure_total_all (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hs : ∃ x, deriv f x ≠ 0) (hi : index f ≠ 3 / 2 ∨ Integrable (rate f)) : SureHolds ρ f D := by
  by_cases h : Integrable (rate f)
  · exact finite_holds hρ hf hD hs h
  · rcases lt_or_gt_of_ne (hi.resolve_right h) with h1 | h1
    · exact sure_total hρ hf hl hD hs h1
    · exact absurd (rate_integrable_of_index hf h1) h

/-- **The contents law off rare events**, for each index but `3/2`. -/
theorem sure_contents_all : SureContentsOn {p | p ≠ 3 / 2} := by
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := contents_law
  obtain ⟨π', h1', h2', h3', h4', h5'⟩ := sure_contents
  refine ⟨π, h1, h2, h3, h4, fun f D hf hl hD hs hi ε hε => ?_⟩
  have h0 : 1 ≤ index f := le_self_add
  have hπ := (h1 (index f) h0).2.summable
  rcases lt_or_gt_of_ne hi with h | h
  · exact surely_center hf.density (h1' (index f) h0).2.summable hπ
      (fun ε hε => h5' f D hf hl hD hs ⟨h0, h⟩ ε hε) (h5 f D hf hl hD hs) hε
  · refine (finite_sure hf hD hs (rate_integrable_of_index hf h) hε).mono hf.density
      (.of_forall fun n X hX => ⟨hX.1, fun c hc => ?_⟩)
    refine le_of_eq_of_le (tsum_congr fun k => ?_) (hX.2 c hc).2
    rw [h3 _ h.le (k + 1) (by omega)]

/-- **The number and the contents of the bins along almost every sequence**, if the integral of the
rate is finite. -/
theorem finite_ae (hf : Shape f) (hD : IsDomain f D) (hs : ∃ x, deriv f x ≠ 0)
    (hi : Integrable (rate f)) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧ ∀ c ∈ best f D fun i : Fin n => ω i,
        |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - countC * ∫ x, rate f x| +
          ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε :=
  ae_tendsto hf.density fun _ hε => (finite_sure hf hD hs hi (half_pos hε)).mono hf.density
    (.of_forall fun n X hX => ⟨hX.1, fun c hc => by linarith [(hX.2 c hc).1, (hX.2 c hc).2]⟩)

/-- **Along almost every sequence** the numbers of bins of all best histograms follow the formula. -/
theorem sure_all_ae (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hs : ∃ x, deriv f x ≠ 0) (hi : index f ≠ 3 / 2 ∨ Integrable (rate f)) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, gapTo ρ f n c ≤ ε :=
  (sure_total_all hρ hf hl hD hs hi).ae hf.density

/-- **The same for tame densities.** -/
theorem tame_all_ae.{u, v} (hρ : IsProfile ρ) (L : FirstOrder.Language.{u, v}) [L.Structure ℝ]
    (hL : OMinimal L) (he : DefinableFun L Real.exp) (hd : DefinableFun L f) (hf : Density f)
    (hD : IsDomain f D) (hs : ∃ x, deriv f x ≠ 0) (hi : index f ≠ 3 / 2 ∨ Integrable (rate f)) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, gapTo ρ f n c ≤ ε :=
  sure_all_ae hρ (tame_shape L hL f hd hf) (tame_logShape L hL he f hd hf) hD hs hi

end TameBins.Sure

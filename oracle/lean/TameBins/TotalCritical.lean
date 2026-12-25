module

public import TameBins.TotalRange
public import TameBins.TotalAssembly
import Mathlib.Tactic

/-!
# The formula at index 3/2 with an infinite integral

`critical_scaled`: if `(f |f'|)^(1/3)` is not integrable, the formula and the best histograms both
have `κ n^(2/3) ∫ (f |f'|)^(1/3)` bins, in first order, with the integral over the places with
`n d f ≥ 1`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open TameBins.Profile.Tails.CritRange
open OracleCount OracleCount.SharpCount Row

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {k n : ℕ} {a Λ : ℝ} {G : Finset End}

theorem mass₀_nonneg (k : ℕ) : 0 ≤ mass₀ k := by
  rw [mass₀]; split_ifs; exacts [zero_le_one, borelMass_nonneg k]

/-- The integrand is `κ mass₀ k * top` up to a part of `top` and a multiple of `low`. -/
theorem dens_near (hρ : IsProfile ρ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ f, Density f → ∀ (n : ℕ) (x : ℝ), |dens ρ f n k x - countC * mass₀ k * top f n x| ≤
      ε * top f n x + (1 + countC * mass₀ k) * low f n Λ x := by
  obtain ⟨Λ, h1⟩ := eventually_atTop.1 (((profile_high ρ hρ k).eventually
    (Metric.closedBall_mem_nhds _ hε)).and (eventually_ge_atTop 1))
  have hΛ := (h1 Λ le_rfl).2
  have hκ : 0 ≤ countC * mass₀ k := mul_nonneg countC_pos.le (mass₀_nonneg k)
  refine ⟨Λ, hΛ, fun f hf n x => ?_⟩
  set κ := countC * mass₀ k
  rcases lt_or_ge (level f n x) Λ with h2 | h2
  · have h3 : low f n Λ x = n * (f x * order f (gap f) x ^ (1 / 3 : ℝ)) := ite_eq_left h2
    have h4 := dens_nonneg hρ hf n k x
    have h5 := (dens_le_mass hρ hf n k x).trans_eq h3.symm
    have h6 := (top_le_base hf n x).trans_eq h3.symm
    have h7 := top_nonneg hf n x
    have h8 := mul_le_mul_of_nonneg_left h6 hκ
    have h9 := mul_nonneg hκ h7
    have h10 := mul_nonneg hε.le h7
    rw [abs_le]; constructor <;> linarith
  · have h3 := (h1 _ h2).1
    rw [Real.dist_eq] at h3
    have h4 : top f n x = (n : ℝ) ^ (2 / 3 : ℝ) * rate f x := ite_eq_left (hΛ.trans h2)
    have h5 : low f n Λ x = 0 := ite_eq_right (not_lt.2 h2)
    have h6 := h4 ▸ top_nonneg hf n x
    rw [h5, h4, mul_zero, add_zero, dens_eq hf, mul_comm κ, ← mul_sub, abs_mul, abs_of_nonneg h6,
      mul_comm ε]
    exact mul_le_mul_of_nonneg_left h3 h6

/-- **The formula at index 3/2.** -/
theorem critical_mean (hρ : IsProfile ρ) (hf : Density f) (h : Arms f G a) :
    (∀ n k, Integrable (dens ρ f n k)) ∧ ∀ k, Tendsto (fun n => mean ρ f n k / ∫ x, top f n x)
      atTop (𝓝 (countC * mass₀ k)) := by
  obtain ⟨C₀, -, htop⟩ := h.top_bounds hf
  have hint : ∀ n k, Integrable (dens ρ f n k) := fun n k => by
    obtain ⟨Λ, hΛ, h1⟩ := dens_near hρ k one_pos
    obtain ⟨C₁, -, hlow⟩ := h.low_bound hf hΛ
    refine ((((htop n).1.const_mul (1 : ℝ)).add ((hlow n).1.const_mul
      (1 + countC * mass₀ k))).add ((htop n).1.const_mul (countC * mass₀ k))).mono'
        (measurable_dens hρ hf n k).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (dens_nonneg hρ hf n k x)]
    simp only [Pi.add_apply]
    linarith [(abs_le.1 (h1 f hf n x)).2]
  refine ⟨hint, fun k => Metric.tendsto_atTop'.2 fun ε hε => ?_⟩
  have hκ : 0 ≤ countC * mass₀ k := mul_nonneg countC_pos.le (mass₀_nonneg k)
  set κ := countC * mass₀ k
  obtain ⟨Λ, hΛ, h1⟩ := dens_near hρ k (show 0 < ε / 4 by linarith)
  obtain ⟨C₁, -, hlow⟩ := h.low_bound hf hΛ
  refine eventually_atTop.1 ?_ |>.imp fun N hN n hn => hN n hn.le
  filter_upwards [h.low_small hf hΛ (show 0 < ε / (4 * (1 + κ)) by positivity),
    h.size hf le_rfl one_pos] with n h2 h3
  have hT := h3.1
  set T := ∫ x, top f n x
  have h4 : |mean ρ f n k - κ * T| ≤ ε / 4 * T + (1 + κ) * ∫ x, low f n Λ x := by
    rw [mean, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hint n k) ((htop n).1.const_mul κ), ← integral_add
        ((htop n).1.const_mul _) ((hlow n).1.const_mul _), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (((htop n).1.const_mul _).add ((hlow n).1.const_mul _))
      (.of_forall fun x => h1 f hf n x)
  have h5 : (1 + κ) * ∫ x, low f n Λ x ≤ ε / 4 * T := by
    refine (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (le_of_eq ?_)
    field_simp
  rw [Real.dist_eq, div_sub' hT.ne', abs_div, abs_of_pos hT, div_lt_iff₀ hT, mul_comm T]
  nlinarith

/-- **The number of bins at index 3/2.** -/
theorem critical_count (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hidx : index f = 3 / 2) (hr : ¬Integrable (rate f)) {ε : ℝ} (hε : 0 < ε) :
    Likely f D fun n c => |(c.length : ℝ) / (∫ x, top f n x) - countC| ≤ ε := by
  have hd := hf.density
  have hκ := countC_pos
  obtain ⟨G, hG, harms⟩ := exists_arms hf hl hidx hr
  obtain ⟨G', hG', hrest⟩ := exists_ends hf hl hD hidx
  obtain rfl : G' = G := Finset.ext fun e => (hG' e).trans (hG e).symm
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun δ hδ => ?_⟩
  set θ := ε / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  set η := δ * θ / 8 with hη
  have hη0 : 0 < η := by positivity
  choose! Λ v h1 using fun (e : End) (he : e ∈ G') =>
    row_goal f D hf hl hD e (3 / 2) ((hG e).1 he).1 ((hG e).1 he).2 η hη0 0
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, (∀ e ∈ G', Λ e ≤ L) ∧ 2 ≤ L :=
    (((Finset.eventually_all G').2 fun e _ => eventually_ge_atTop (Λ e)).and
      (eventually_ge_atTop 2)).exists
  obtain ⟨b, hb⟩ := eventually_atTop.1 hrest
  obtain ⟨a₁, ha₁⟩ := harms.exists
  obtain ⟨a, ha, hv, hab, haa⟩ := (harms.and (((Finset.eventually_all G').2 fun e _ =>
    eventually_ge_atTop (v e)).and ((eventually_ge_atTop b).and (eventually_gt_atTop a₁)))).exists
  obtain ⟨-, C, hC, hrest⟩ := hb a hab
  let S (n : ℕ) (e : End) : Set ℝ := strip e a (rowEnd (e.psi f) L a n)
  have hw : ∀ n, ∑ e ∈ G', weightOf f n (S n e) = rows f G' L a n := fun n => by
    rw [rows, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [S]
    rw [weightOf, CritShape.integral_strip e _ (le_stop _ _ _ _)]
  set K := C + G'.card * (4 * L) + 1 with hK
  have hK0 : 0 < K := by positivity
  set c := min (min 1 (θ / countC)) (η / K) with hc
  have hc0 : 0 < c := by positivity
  filter_upwards [ha.size hd hL2 hc0] with n hn
  obtain ⟨hT, h2, h3, h4⟩ := hn
  have := hd.prob_samples n
  set T := ∫ x, top f n x
  set W := rows f G' L a n
  have hcT : c * T ≤ T := mul_le_of_le_one_left hT.le ((min_le_left _ _).trans (min_le_left _ _))
  have hW : W ≤ 2 * T := by linarith [(abs_le.1 h4).1]
  have hWT : countC * |T - W| ≤ θ * T := by
    refine (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) hT.le)) hκ.le).trans (le_of_eq ?_)
    field_simp
  have hmeet : MeetD D f n (⋃ e ∈ G', S n e)ᶜ (η * T) := by
    refine ((hrest n).union (MeetD.sum hd G' fun e he =>
      (meet_tail hd D e n (rowEnd (e.psi f) L a n)).mono subset_rfl
        (tail_stop hd (ha.crit e he).crit (by linarith : 0 < L) n))).mono
          (fun x hx => ?_) ?_
    · by_cases h5 : x ∈ ⋃ e ∈ G', e.arm a
      · obtain ⟨e, he, u, hu, rfl⟩ := mem_iUnion₂.1 h5
        refine .inr (mem_iUnion₂.2 ⟨e, he, mem_image_of_mem _ (not_lt.1 fun h6 => hx ?_)⟩)
        exact mem_iUnion₂.2 ⟨e, he, mem_image_of_mem _ ⟨le_of_lt hu, h6⟩⟩
      · exact .inl h5
    · have h5 : ∑ e ∈ G', 4 * L * rowEnd (e.psi f) L a n ≤ ∑ e ∈ G', 4 * L * (c * T) :=
        Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (h3 e he) (by linarith)
      rw [Finset.sum_const, nsmul_eq_mul] at h5
      refine (add_le_add (mul_le_mul_of_nonneg_left h2 hC) h5).trans ?_
      have h6 : c * T ≤ η / K * T := mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le
      have h7 : 0 ≤ c * T := by positivity
      calc _ = (C + G'.card * (4 * L)) * (c * T) := by ring
        _ ≤ K * (η / K * T) := mul_le_mul (by linarith) h6 h7 hK0.le
        _ = _ := by field_simp
  have hSd : ∀ e ∈ G', ∀ e' ∈ G', e ≠ e' → Disjoint (S n e) (S n e') := fun e he e' he' hne => by
    have h5 : ∀ e : End, S n e ⊆ e.arm a₁ := fun e => image_mono fun u hu => haa.trans_le hu.1
    exact (ha₁.dis e he e' he' hne).mono (h5 e) (h5 e')
  have h5 := Law.count_bound (k := 0) (w := countC * mass₀ 0) (a := fun e => weightOf f n (S n e))
    (η := η) (r := η * T) hd hD hSd (fun e he =>
      h1 e he n (row (e.psi f) L a n) a (hv e he) fun j hj =>
        (hL e he).trans (le_of_lt_row hj)) hmeet
  rw [hw] at h5
  have e0 : countC * mass₀ 0 = countC := by simp [mass₀]
  rw [e0] at h5
  have h6 := Row.bound_markov h5 (mul_pos hθ0 hT)
  have hsub : {X : Fin n → ℝ | ¬((best f D X).Nonempty ∧ ∀ c ∈ best f D X,
      |(c.length : ℝ) / T - countC| ≤ ε)} ≤ᵐ[samples f n]
      {X : Fin n → ℝ | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
        |(fitCount X B 0 : ℝ) - countC * W| ≤ θ * T} := by
    filter_upwards [Finite.ae_links hd hD n] with X g1 g2 g3
    refine g2 ⟨g1.1, fun c hc => ?_⟩
    obtain ⟨τ, hτ, h7⟩ := g3
    obtain ⟨B, hB, hocc, -⟩ := g1.2 c hc τ hτ
    have h8 := h7 B hB
    rw [show fitCount X B 0 = c.length by simpa [fitCount] using hocc] at h8
    rw [div_sub' hT.ne', abs_div, abs_of_pos hT, div_le_iff₀ hT, mul_comm T]
    have h9 : |countC * W - countC * T| ≤ θ * T := by
      rwa [← mul_sub, abs_mul, abs_of_pos hκ, abs_sub_comm]
    refine (abs_sub_le _ (countC * W) _).trans ((add_le_add h8 h9).trans (le_of_eq ?_))
    rw [hθ]; ring
  have h7 : (η * W + η * T) / (θ * T) ≤ 3 * δ / 8 := by
    rw [div_le_iff₀ (mul_pos hθ0 hT)]
    have h10 := mul_le_mul_of_nonneg_left hW hη0.le
    rw [hη] at h10 ⊢
    linarith
  have hm := (measure_mono_ae hsub).trans (h6.trans (ENNReal.ofReal_le_ofReal h7))
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hm).trans_lt
    (show 3 * δ / 8 < δ by linarith)

/-- **The scale at index 3/2.** -/
theorem critical_scaled (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hidx : index f = 3 / 2) (hr : ¬Integrable (rate f)) :
    Scaled ρ f D (fun n => ∫ x, top f n x) fun k => countC * mass₀ k := by
  have hd := hf.density
  have hκ := countC_pos
  obtain ⟨G, -, harms⟩ := exists_arms hf hl hidx hr
  obtain ⟨a, ha⟩ := harms.exists
  obtain ⟨h1, h2⟩ := critical_mean hρ hd ha
  have e0 : countC * mass₀ 0 = countC := by simp [mass₀]
  have e1 : ∀ k, countC * mass₀ (k + 1) / (countC * mass₀ 0) = borelMass (k + 1) := fun k => by
    rw [e0, mul_div_cancel_left₀ _ hκ.ne', mass₀, ite_eq_right k.succ_ne_zero]
  refine ⟨(ha.size hd le_rfl one_pos).mono fun n h => h.1, by rw [e0]; exact hκ,
    fun k => mul_nonneg hκ.le (mass₀_nonneg k), by simpa only [e1] using Law.borel_sum,
    .of_forall fun n => h1 n 0, h2, fun ε hε => ?_, fun ε hε => ?_⟩
  · rw [e0]; exact critical_count hf hl hD hidx hr hε
  · simpa only [e1] using critical_law f D hf hl hD hidx hr ε hε

/-- The scale in the usual form. -/
theorem integral_top (hf : Density f) (n : ℕ) : ∫ x, top f n x =
    (n : ℝ) ^ (2 / 3 : ℝ) * ∫ x in {x | 1 ≤ n * (Metric.infDist x (insert 0 (poles f)) * f x)},
      rate f x := by
  have hm : MeasurableSet {x | 1 ≤ level f n x} :=
    measurableSet_le measurable_const (measurable_level hf n)
  change _ = (n : ℝ) ^ (2 / 3 : ℝ) * ∫ x in {x | 1 ≤ level f n x}, rate f x
  rw [← integral_const_mul, ← integral_indicator hm]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [top, indicator, mem_ofPred_eq])

end TameBins.Total

module

public import MeshExcess.UpperTail

/-! # Taxed knots are rare: one knot and one window

`oracle/notes/wip/mesh-upper.md`, section 6. The mean of the length of the bins at k over a rare
event for the noise next to k is at most a small multiple of the mean length of the bins at all
knots near k (`rare_knot`). The rare event is decoupled from the partition by the fresh path. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {η t Λ B : ℝ} {k R M : ℕ}

/-- The sums over both halves of the window are at most t. -/
def calm (k R : ℕ) (t : ℝ) : Set (ℕ → ℝ) :=
  {g | |∑ l ∈ lblock k R, g l| ≤ t ∧ |∑ l ∈ rblock k R, g l| ≤ t}

theorem calm_measurable (k R : ℕ) (t : ℝ) : MeasurableSet (calm k R t) := by
  have h (s : Finset ℕ) : Measurable fun g : ℕ → ℝ => |∑ l ∈ s, g l| := by fun_prop
  exact (measurableSet_le (h _) measurable_const).inter (measurableSet_le (h _) measurable_const)

theorem fresh_calm (g h : ℕ → ℝ) : fresh k R g h ∈ calm k R t ↔ g ∈ calm k R t := by
  simp only [calm, mem_ofPred_eq, fresh_sum_left, fresh_sum_right]

/-- Taxed knots with short bins, a calm window and the rare event 𝒲. -/
def taxed (η Λ t : ℝ) (k R M : ℕ) (𝒲 : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  {g | (knotLen η k M g ≤ Λ ∧ flag g k = 1) ∧ g ∈ calm k R t ∩ 𝒲}

theorem knotLen_measurable (η : ℝ) (k M : ℕ) : Measurable (knotLen η k M) :=
  knotSum_measurable (h := fun _ i q j => if q = k then (j:ℝ) - i else 0)
    (fun i j => taxCost_measurable η i j) (fun _ _ _ => measurable_const) M

theorem near_measurable (η : ℝ) (k R M : ℕ) : Measurable (near η k R M) :=
  knotSum_measurable (h := fun _ i q j => if k < q + R ∧ q ≤ k + R then (j:ℝ) - i else 0)
    (fun i j => taxCost_measurable η i j) (fun _ _ _ => measurable_const) M

theorem taxed_measurable {𝒲 : Set (ℕ → ℝ)} (h : MeasurableSet 𝒲) :
    MeasurableSet (taxed η Λ t k R M 𝒲) :=
  ((measurableSet_le (knotLen_measurable η k M) measurable_const).inter
    (measurableSet_eq_fun (flag_measurable k) measurable_const)).inter
    ((calm_measurable k R t).inter h)

theorem dev_sq (s : Finset ℕ) (x : ℕ → ℝ) {l : ℕ} (hl : l ∈ s) :
    (x l - bmean s x)^2 ≤ ∑ i ∈ s, x i ^ 2 := by
  have h1 : ∑ i ∈ s, (x i - bmean s x)^2 = ∑ i ∈ s, x i ^ 2 - s.card * bmean s x ^ 2 := by
    have h2 := card_mul_bmean s x
    have e : ∑ i ∈ s, (x i - bmean s x)^2 =
        ∑ i ∈ s, x i ^ 2 - 2*bmean s x * ∑ i ∈ s, x i + s.card * bmean s x ^ 2 := by
      rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, ← h2]; ring
  have h3 := Finset.single_le_sum (f := fun i => (x i - bmean s x)^2)
    (fun _ _ => sq_nonneg _) hl
  have h4 : 0 ≤ (s.card:ℝ) * bmean s x ^ 2 := by positivity
  linarith

/-- The mean over the left block of a calm window. -/
theorem calm_mean (hR : R ≤ k) (hR1 : 1 ≤ R) (ht : t ≤ 2*R) {g : ℕ → ℝ} (hg : g ∈ calm k R t) :
    |bmean (lblock k R) g| ≤ 2 := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  rw [bmean, card_lblock hR, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
  exact hg.1.trans ht

/-- The bound for one pair of paths. -/
theorem rare_point (hη : 0 < η) (hΛ : 2*η*Λ*(R+1) ≤ 1) (hR : R ≤ k) (hR1 : 1 ≤ R)
    (ht : t ≤ 2*R) {𝒲 : Set (ℕ → ℝ)} {g h : ℕ → ℝ} (hg : g ∈ taxed η Λ t k R M 𝒲)
    (hh : h ∈ good k R) :
    knotLen η k M g * g (k-1) ^ 2 ≤
      near η k R M (fresh k R g h) * (800*R^2 * (1 + wsq k R (fresh k R h g))^2) := by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hg
  obtain ⟨h4, h5⟩ := hh
  have hR1' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hk : k-1 ∈ lblock k R := by simp only [lblock, Finset.mem_Ico]; omega
  have hm := abs_le.1 (calm_mean hR hR1 ht h3)
  have h0 : flag (fresh k R g h) k = 0 := by
    have h6 : |h (k-1) - bmean (lblock k R) h| ≤ 4 :=
      abs_le_of_sq_le_sq (by linarith) (by norm_num)
    have h7 := abs_le.1 h6
    unfold flag
    split_ifs with h8 h9
    · rfl
    · exfalso
      rw [fresh_left _ _ hk] at h9
      have : |bmean (lblock k R) g + h (k-1) - bmean (lblock k R) h| ≤ 8 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    · rfl
  have h6 := fresh_knot hη hΛ hR g h h1 h2 h0
  set Q := wsq k R (fresh k R h g) with hQ
  have hQ0 : 0 ≤ Q := wsq_nonneg _ _ _
  have h7 : 3 + 12*R*(Q + wsq k R h) ≤ 100*R^2*(1+Q) := by
    have h8 : 12*R*(Q + wsq k R h) ≤ 12*R*(Q + 8*R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : (R:ℝ) ≤ R^2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h9 hQ0
    nlinarith
  have h8 : g (k-1) ^ 2 ≤ 8*(1+Q) := by
    have e : g (k-1) = bmean (lblock k R) g +
        (fresh k R h g (k-1) - bmean (lblock k R) (fresh k R h g)) := by
      rw [bmean_fresh_left, fresh_left _ _ hk]; ring
    have h9 := dev_sq (lblock k R) (fresh k R h g) hk
    have h10 : ∑ l ∈ lblock k R, fresh k R h g l ^ 2 ≤ Q := by
      have : 0 ≤ ∑ l ∈ rblock k R, fresh k R h g l ^ 2 := by positivity
      rw [hQ, wsq]; linarith
    set v := fresh k R h g (k-1) - bmean (lblock k R) (fresh k R h g)
    have h11 : bmean (lblock k R) g ^ 2 ≤ 4 := by nlinarith
    rw [e]
    nlinarith [sq_nonneg (bmean (lblock k R) g - v)]
  have h9 := near_nonneg η k R M (fresh k R g h)
  calc _ ≤ (100*R^2*(1+Q) * near η k R M (fresh k R g h)) * (8*(1+Q)) := by
        refine mul_le_mul (h6.trans (mul_le_mul_of_nonneg_right h7 h9)) h8 (sq_nonneg _) ?_
        positivity
    _ = _ := by ring

open scoped Classical in
/-- **Proposition 7 for one knot and one window.** -/
theorem rare_knot (hη : 0 < η) (hΛ : 2*η*Λ*(R+1) ≤ 1) (hR : R ≤ k) (hR1 : 1 ≤ R)
    (ht : t ≤ 2*R) {𝒲 : Set (ℕ → ℝ)} (hW : MeasurableSet 𝒲) (hB0 : 0 ≤ B)
    (hB : ∀ g ∈ calm k R t, ∫ h, (1 + wsq k R h)^2 *
      (if fresh k R g h ∈ 𝒲 then 1 else 0) ∂gaussLaw ≤ B) :
    ∫ g, (if g ∈ taxed η Λ t k R M 𝒲 then knotLen η k M g * g (k-1) ^ 2 else 0) ∂gaussLaw ≤
      1600*R^2*B * ∫ g, near η k R M g ∂gaussLaw := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  let F (g : ℕ → ℝ) : ℝ :=
    if g ∈ taxed η Λ t k R M 𝒲 then knotLen η k M g * g (k-1) ^ 2 else 0
  let G (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
    (if p.1 ∈ calm k R t then near η k R M p.1 * (800*R^2) else 0) *
      ((1 + wsq k R p.2)^2 * (if fresh k R p.1 p.2 ∈ 𝒲 then 1 else 0))
  let T (p : (ℕ → ℝ) × (ℕ → ℝ)) := (fresh k R p.1 p.2, fresh k R p.2 p.1)
  have hF0 (g : ℕ → ℝ) : 0 ≤ F g := by
    simp only [F]; split_ifs
    · exact mul_nonneg (knotLen_nonneg _ _ _ _) (sq_nonneg _)
    · exact le_rfl
  have hw0 (h : ℕ → ℝ) := wsq_nonneg k R h
  have hn0 (g : ℕ → ℝ) := near_nonneg η k R M g
  have hG0 (p : (ℕ → ℝ) × (ℕ → ℝ)) : 0 ≤ G p := by
    have := hw0 p.2
    have := hn0 p.1
    simp only [G]; split_ifs <;> positivity
  have hFm : Measurable F := Measurable.ite (taxed_measurable hW)
    ((knotLen_measurable η k M).mul (by fun_prop)) measurable_const
  have hTm : Measurable T := fresh_pair_measurable k R
  have hGm : Measurable G := by
    refine (Measurable.ite (measurable_fst (calm_measurable k R t))
      (((near_measurable η k R M).comp measurable_fst).mul_const _) measurable_const).mul ?_
    exact ((((wsq_measurable k R).comp measurable_snd).const_add 1).pow_const 2).mul
      (Measurable.ite (fresh_measurable k R hW) measurable_const measurable_const)
  have hFi : Integrable F gaussLaw := by
    refine ((cell_pow_integrable (k-1) 1).const_mul (2*M)).mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (hF0 g)]
    simp only [F]; split_ifs
    · exact mul_le_mul_of_nonneg_right (knotLen_le _ _ _ _) (sq_nonneg _)
    · have := even_pow_nonneg (g (k-1)) 1
      positivity
  have hsq : Integrable (fun h => (1 + wsq k R h)^2) gaussLaw := by
    refine (wsq_four hR hR1).1.mono'
      (((wsq_measurable k R).const_add 1).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun h => ?_)
    have h1 := hw0 h
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hGi : Integrable G (gaussLaw.prod gaussLaw) := by
    refine ((hsq.comp_snd gaussLaw).const_mul (2*M*(800*R^2))).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hG0 p)]
    have h1 := hw0 p.2
    have h2 := near_le η k R M p.1
    have h3 := hn0 p.1
    refine mul_le_mul ?_ ?_ (by split_ifs <;> positivity) (by positivity)
    · split_ifs
      · exact mul_le_mul_of_nonneg_right h2 (by positivity)
      · positivity
    · split_ifs
      · rw [mul_one]
      · rw [mul_zero]; positivity
  have hGT : Integrable (G ∘ T) (gaussLaw.prod gaussLaw) := by
    have h1 := hGi
    rw [← fresh_law k R] at h1
    exact h1.comp_measurable hTm
  -- the bound for one pair
  have key (g h : ℕ → ℝ) : (good k R).indicator (fun _ => F g) h ≤ G (T (g, h)) := by
    by_cases hh : h ∈ good k R
    · rw [indicator_of_mem hh]
      by_cases hg : g ∈ taxed η Λ t k R M 𝒲
      · have h1 := rare_point hη hΛ hR hR1 ht hg hh
        have h2 : g ∈ calm k R t := hg.2.1
        have h3 : g ∈ 𝒲 := hg.2.2
        simp only [F, G, T, ite_eq_left hg, fresh_fresh, fresh_calm, ite_eq_left h2,
          ite_eq_left h3]
        linarith
      · simp only [F, ite_eq_right hg]; exact hG0 _
    · rw [indicator_of_notMem hh]; exact hG0 _
  -- the mean over the fresh noise
  have h1 : ∫ g, (1/2) * F g ∂gaussLaw ≤ ∫ g, ∫ h, G (T (g, h)) ∂gaussLaw ∂gaussLaw := by
    refine integral_mono_ae (hFi.const_mul _) hGT.integral_prod_left ?_
    filter_upwards [hGT.prod_right_ae] with g hg
    have h2 := integral_mono ((integrable_const (F g)).indicator (good_measurable k R)) hg
      (key g)
    rw [integral_indicator_const _ (good_measurable k R), smul_eq_mul] at h2
    exact (mul_le_mul_of_nonneg_right (good_prob hR hR1) (hF0 g)).trans h2
  have h2 : ∫ g, ∫ h, G (T (g, h)) ∂gaussLaw ∂gaussLaw =
      ∫ g, ∫ h, G (g, h) ∂gaussLaw ∂gaussLaw := by
    rw [← integral_prod G hGi]
    refine (integral_prod (G ∘ T) hGT).symm.trans ?_
    conv_rhs => rw [← fresh_law k R]
    exact (integral_map hTm.aemeasurable hGm.aestronglyMeasurable).symm
  have hni : Integrable (near η k R M) gaussLaw :=
    (integrable_const (2*(M:ℝ))).mono' (near_measurable η k R M).aestronglyMeasurable
      (ae_of_all _ fun g => by rw [Real.norm_of_nonneg (hn0 g)]; exact near_le η k R M g)
  have h3 : ∫ g, ∫ h, G (g, h) ∂gaussLaw ∂gaussLaw ≤
      ∫ g, near η k R M g * (800*R^2*B) ∂gaussLaw := by
    refine integral_mono hGi.integral_prod_left (hni.mul_const _) fun g => ?_
    simp only [G]
    rw [integral_const_mul]
    have h4 := hn0 g
    split_ifs with hg
    · have := mul_le_mul_of_nonneg_left (hB g hg)
        (show 0 ≤ near η k R M g * (800*R^2) by positivity)
      linarith
    · rw [zero_mul]; positivity
  rw [integral_const_mul] at h1
  rw [integral_mul_const] at h3
  change ∫ g, F g ∂gaussLaw ≤ _
  linarith

end OracleCount.MeshExcess

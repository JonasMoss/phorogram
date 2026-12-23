module

public import PhiFinite.RoundNear
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! # Taxed knots are rare, with the fourth power

Lemma 2 of `oracle/notes/phi-law-finite.md`, case 4. This is `MeshExcess.rare_knot` and
`MeshExcess.level_sum` for the cost F_* with forbidden points, and with g(k-1)^4 for g(k-1)^2.

* `mass_rare`: one knot and one window.
* `mass_level`: all points at one level. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e t Λ B : ℝ} {S : Set ℕ} {k m R M : ℕ}

theorem lenF_measurable (δ e : ℝ) (S : Set ℕ) (k M : ℕ) : Measurable (lenF δ e S k M) :=
  MeshExcess.knotSum_measurable (h := fun _ i q j => if q = k then (j:ℝ) - i else 0)
    (fun i j => wallCost_measurable δ e S M i j) (fun _ _ _ => measurable_const) M

theorem nearF_measurable (δ e : ℝ) (S : Set ℕ) (k R M : ℕ) : Measurable (nearF δ e S k R M) :=
  MeshExcess.knotSum_measurable
    (h := fun _ i q j => if k < q + R ∧ q ≤ k + R + 1 then (j:ℝ) - i else 0)
    (fun i j => wallCost_measurable δ e S M i j) (fun _ _ _ => measurable_const) M

theorem nearF_integrable (δ e : ℝ) (S : Set ℕ) (k R M : ℕ) :
    Integrable (nearF δ e S k R M) gaussLaw :=
  (integrable_const (2*(M:ℝ))).mono' (nearF_measurable δ e S k R M).aestronglyMeasurable
    (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (nearF_nonneg _ _ _ _ _ _ _)]; exact nearF_le δ e S k R M g)

/-! ### The good event for two cells -/

/-- The fresh noise is not large, also at the second cell. -/
def goodTwo (k R : ℕ) : Set (ℕ → ℝ) :=
  good k R ∩ {h | (h (k-2) - bmean (lblock k R) h)^2 ≤ 16}

theorem goodTwo_measurable (k R : ℕ) : MeasurableSet (goodTwo k R) := by
  have h1 : Measurable fun h : ℕ → ℝ => h (k-2) - bmean (lblock k R) h :=
    (measurable_pi_apply _).sub (bmean_measurable _)
  exact (good_measurable k R).inter (measurableSet_le (h1.pow_const 2) measurable_const)

theorem goodTwo_prob (hR : R ≤ k) (hR1 : 1 ≤ R) : 1/4 ≤ gaussLaw.real (goodTwo k R) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have hR1' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  let F (h : ℕ → ℝ) : ℝ := 2 * h (k-2) ^ (2*1) + 2/R^2 * (∑ l ∈ lblock k R, h l)^(2*1)
  have hF : Integrable F gaussLaw :=
    ((cell_pow_integrable _ 1).const_mul _).add ((sum_pow_integrable _ 1).const_mul _)
  have hFm : ∫ h, F h ∂gaussLaw ≤ 4 := by
    rw [integral_add ((cell_pow_integrable _ 1).const_mul _) ((sum_pow_integrable _ 1).const_mul _),
      integral_const_mul, integral_const_mul, cell_pow, sum_pow, mom_one, card_lblock hR]
    have : 2/(R:ℝ)^2 * ((R:ℝ)^1 * 1) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h2 := markov (F := F) (fun h => by
    have := even_pow_nonneg (h (k-2)) 1
    have := even_pow_nonneg (∑ l ∈ lblock k R, h l) 1
    positivity) hF (t := 16) (by norm_num) hFm
  have h3 : good k R ⊆ goodTwo k R ∪ {h | 16 ≤ F h} := by
    intro h hh
    by_cases h4 : (h (k-2) - bmean (lblock k R) h)^2 ≤ 16
    · exact .inl ⟨hh, h4⟩
    · refine .inr ((not_le.1 h4).le.trans ?_)
      have e : bmean (lblock k R) h = (∑ l ∈ lblock k R, h l) / R := by
        rw [bmean, card_lblock hR]
      have e2 : 2/(R:ℝ)^2 * (∑ l ∈ lblock k R, h l)^(2*1) =
          2 * ((∑ l ∈ lblock k R, h l) / R)^2 := by field_simp
      simp only [F]
      rw [e, e2]
      nlinarith [sq_nonneg (h (k-2) + (∑ l ∈ lblock k R, h l) / R)]
  have h4 := (measureReal_mono h3).trans (measureReal_union_le (μ := gaussLaw) _ _)
  have h5 := good_prob hR hR1
  linarith

/-! ### The sixth moment -/

/-- Constant for the sixth moment. -/
def csix : ℝ := 32 * (1 + 64 * mom 6)

theorem csix_pos : 0 < csix := by have := mom_nonneg 6; unfold csix; positivity

theorem wsq_six_le (hR : R ≤ k) (h : ℕ → ℝ) : (1 + wsq k R h)^6 ≤
    32 * (1 + (2*R)^5 * ∑ l ∈ Finset.Ico (k-R) (k+R), h l ^ (2*6)) := by
  have h0 := wsq_nonneg k R h
  have h1 := add_pow_le (zero_le_one' ℝ) h0 6
  have h2 := pow_sum_le_card_mul_sum_pow (s := Finset.Ico (k-R) (k+R)) (f := fun l => h l ^ 2)
    (fun l _ => sq_nonneg _) 5
  rw [← wsq_eq, Nat.card_Ico, show k + R - (k - R) = 2*R by omega] at h2
  simp only [← pow_mul] at h2
  push_cast at h2
  norm_num at h1 h2 ⊢
  linarith

theorem wsq_six (hR : R ≤ k) (hR1 : 1 ≤ R) :
    Integrable (fun h => (1 + wsq k R h)^6) gaussLaw ∧
      ∫ h, (1 + wsq k R h)^6 ∂gaussLaw ≤ csix * R^6 := by
  have hs : Integrable (fun h : ℕ → ℝ => ∑ l ∈ Finset.Ico (k-R) (k+R), h l ^ (2*6)) gaussLaw :=
    integrable_finsetSum _ fun l _ => cell_pow_integrable l 6
  have hi : Integrable (fun h : ℕ → ℝ => 32 * (1 + (2*R)^5 *
      ∑ l ∈ Finset.Ico (k-R) (k+R), h l ^ (2*6))) gaussLaw :=
    ((integrable_const _).add (hs.const_mul _)).const_mul _
  have h1 : Integrable (fun h => (1 + wsq k R h)^6) gaussLaw := by
    refine hi.mono' (((wsq_measurable k R).const_add 1).pow_const 6).aestronglyMeasurable
      (ae_of_all _ fun h => ?_)
    rw [Real.norm_of_nonneg (by have := wsq_nonneg k R h; positivity)]
    exact wsq_six_le hR h
  refine ⟨h1, (integral_mono h1 hi (wsq_six_le hR)).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) (hs.const_mul _), integral_const_mul,
    integral_finsetSum _ fun l _ => cell_pow_integrable l 6]
  simp only [cell_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, integral_const,
    probReal_univ, one_smul]
  rw [show k + R - (k - R) = 2*R by omega]
  have hR1' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have h2 : (1:ℝ) ≤ R^6 := one_le_pow₀ hR1'
  unfold csix
  push_cast
  linarith

/-! ### One knot and one window -/

/-- Taxed knots with short bins, a calm window and the rare event 𝒲. -/
def taxedF (δ e : ℝ) (S : Set ℕ) (Λ t : ℝ) (k R M : ℕ) (𝒲 : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  {g | (lenF δ e S k M g ≤ Λ ∧ flagF g k = 1) ∧ g ∈ calm k R t ∩ 𝒲}

theorem taxedF_measurable {𝒲 : Set (ℕ → ℝ)} (h : MeasurableSet 𝒲) :
    MeasurableSet (taxedF δ e S Λ t k R M 𝒲) :=
  ((measurableSet_le (lenF_measurable δ e S k M) measurable_const).inter
    (measurableSet_eq_fun (flagF_measurable k) measurable_const)).inter
    ((calm_measurable k R t).inter h)

/-- The fresh path has no tax at k. -/
theorem fresh_untaxed (hR : R ≤ k) (hR2 : 2 ≤ R) (ht : t ≤ 2*R) {g h : ℕ → ℝ}
    (hg : g ∈ calm k R t) (hh : h ∈ goodTwo k R) : flagF (fresh k R g h) k = 0 := by
  obtain ⟨⟨-, h5⟩, h6⟩ := hh
  have hm := abs_le.1 (calm_mean hR (by omega) ht hg)
  have key (l : ℕ) (hl : l ∈ lblock k R) (h7 : (h l - bmean (lblock k R) h)^2 ≤ 16) :
      ¬ 8 < |fresh k R g h l| := by
    have h8 := abs_le.1 (abs_le_of_sq_le_sq (b := (4:ℝ)) (h7.trans (by norm_num)) (by norm_num))
    rw [fresh_left _ _ hl, not_lt, abs_le]
    constructor <;> linarith
  have k1 := key (k-1) (by simp only [lblock, Finset.mem_Ico]; omega) h5
  have k2 := key (k-2) (by simp only [lblock, Finset.mem_Ico]; omega) h6
  unfold flagF
  exact ite_eq_right fun h7 => h7.elim (fun h7 => k1 h7.2) fun h7 => k2 h7.2.2

/-- The bound for one pair of paths. -/
theorem mass_point (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hΛ : 2*(δ*√δ)*Λ*(R+2) ≤ √e)
    (hR : R ≤ k) (hR2 : 2 ≤ R) (ht : t ≤ 2*R) {𝒲 : Set (ℕ → ℝ)} {g h : ℕ → ℝ}
    (hg : g ∈ taxedF δ e S Λ t k R M 𝒲) (hh : h ∈ goodTwo k R) :
    lenF δ e S k M g * g (k-1) ^ 4 ≤
      nearF δ e S k R M (fresh k R g h) * (8704/e*R^2 * (1 + wsq k R (fresh k R h g))^3) := by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hg
  have h0 := fresh_untaxed hR hR2 ht h3 hh
  obtain ⟨⟨h4, -⟩, -⟩ := hh
  have hR1 : 1 ≤ R := by omega
  have hR1' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hk : k-1 ∈ lblock k R := by simp only [lblock, Finset.mem_Ico]; omega
  have hm := abs_le.1 (calm_mean hR hR1 ht h3)
  have h6 := mass_fresh (S := S) (M := M) hδ he he1 hΛ hR g h h1 h2 h0
  set Q := wsq k R (fresh k R h g) with hQ
  have hQ0 : 0 ≤ Q := wsq_nonneg _ _ _
  have h7 : 1 + 2*R*(Q + wsq k R h) ≤ 17*R^2*(1+Q) := by
    have h8 : 2*R*(Q + wsq k R h) ≤ 2*R*(Q + 8*R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : (R:ℝ) ≤ R^2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h9 hQ0
    nlinarith
  have h8 : g (k-1) ^ 2 ≤ 8*(1+Q) := by
    have e' : g (k-1) = bmean (lblock k R) g +
        (fresh k R h g (k-1) - bmean (lblock k R) (fresh k R h g)) := by
      rw [bmean_fresh_left, fresh_left _ _ hk]; ring
    have h9 := dev_sq (lblock k R) (fresh k R h g) hk
    have h10 : ∑ l ∈ lblock k R, fresh k R h g l ^ 2 ≤ Q := by
      have : 0 ≤ ∑ l ∈ rblock k R, fresh k R h g l ^ 2 := by positivity
      rw [hQ, wsq]; linarith
    set v := fresh k R h g (k-1) - bmean (lblock k R) (fresh k R h g)
    have h11 : bmean (lblock k R) g ^ 2 ≤ 4 := by nlinarith
    rw [e']
    nlinarith [sq_nonneg (bmean (lblock k R) g - v)]
  have h9 := nearF_nonneg δ e S k R M (fresh k R g h)
  have h10 : g (k-1) ^ 4 ≤ (8*(1+Q))^2 := by
    calc g (k-1) ^ 4 = (g (k-1) ^ 2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h8 2
  calc _ ≤ (8/e*(17*R^2*(1+Q)) * nearF δ e S k R M (fresh k R g h)) * (8*(1+Q))^2 := by
        refine mul_le_mul (h6.trans ?_) h10 (by positivity) (by positivity)
        gcongr
    _ = _ := by ring

open scoped Classical in
/-- **Lemma 2 for one knot and one window.** -/
theorem mass_rare (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hΛ : 2*(δ*√δ)*Λ*(R+2) ≤ √e)
    (hR : R ≤ k) (hR2 : 2 ≤ R) (ht : t ≤ 2*R) {𝒲 : Set (ℕ → ℝ)} (hW : MeasurableSet 𝒲)
    (hB0 : 0 ≤ B) (hB : ∀ g ∈ calm k R t, ∫ h, (1 + wsq k R h)^3 *
      (if fresh k R g h ∈ 𝒲 then 1 else 0) ∂gaussLaw ≤ B) :
    ∫ g, (if g ∈ taxedF δ e S Λ t k R M 𝒲 then lenF δ e S k M g * g (k-1) ^ 4 else 0) ∂gaussLaw ≤
      34816/e*R^2*B * ∫ g, nearF δ e S k R M g ∂gaussLaw := by
  have hR1 : 1 ≤ R := by omega
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  let F (g : ℕ → ℝ) : ℝ :=
    if g ∈ taxedF δ e S Λ t k R M 𝒲 then lenF δ e S k M g * g (k-1) ^ 4 else 0
  let G (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
    (if p.1 ∈ calm k R t then nearF δ e S k R M p.1 * (8704/e*R^2) else 0) *
      ((1 + wsq k R p.2)^3 * (if fresh k R p.1 p.2 ∈ 𝒲 then 1 else 0))
  let T (p : (ℕ → ℝ) × (ℕ → ℝ)) := (fresh k R p.1 p.2, fresh k R p.2 p.1)
  have hF0 (g : ℕ → ℝ) : 0 ≤ F g := by
    simp only [F]; split_ifs
    · exact mul_nonneg (lenF_nonneg _ _ _ _ _ _) (by positivity)
    · exact le_rfl
  have hw0 (h : ℕ → ℝ) := wsq_nonneg k R h
  have hn0 (g : ℕ → ℝ) := nearF_nonneg δ e S k R M g
  have hG0 (p : (ℕ → ℝ) × (ℕ → ℝ)) : 0 ≤ G p := by
    have := hw0 p.2
    have := hn0 p.1
    simp only [G]; split_ifs <;> positivity
  have hFm : Measurable F := Measurable.ite (taxedF_measurable hW)
    ((lenF_measurable δ e S k M).mul (by fun_prop)) measurable_const
  have hTm : Measurable T := fresh_pair_measurable k R
  have hGm : Measurable G := by
    refine (Measurable.ite (measurable_fst (calm_measurable k R t))
      (((nearF_measurable δ e S k R M).comp measurable_fst).mul_const _) measurable_const).mul ?_
    exact ((((wsq_measurable k R).comp measurable_snd).const_add 1).pow_const 3).mul
      (Measurable.ite (fresh_measurable k R hW) measurable_const measurable_const)
  have hFi : Integrable F gaussLaw := by
    refine ((cell_pow_integrable (k-1) 2).const_mul (2*M)).mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (hF0 g)]
    simp only [F]; split_ifs
    · exact mul_le_mul_of_nonneg_right (lenF_le _ _ _ _ _ _) (by positivity)
    · have := even_pow_nonneg (g (k-1)) 2
      positivity
  have hsq : Integrable (fun h => (1 + wsq k R h)^3) gaussLaw := by
    refine (wsq_six hR hR1).1.mono'
      (((wsq_measurable k R).const_add 1).pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun h => ?_)
    have h1 := hw0 h
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hGi : Integrable G (gaussLaw.prod gaussLaw) := by
    refine ((hsq.comp_snd gaussLaw).const_mul (2*M*(8704/e*R^2))).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hG0 p)]
    have h1 := hw0 p.2
    have h2 := nearF_le δ e S k R M p.1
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
  have key (g h : ℕ → ℝ) : (goodTwo k R).indicator (fun _ => F g) h ≤ G (T (g, h)) := by
    by_cases hh : h ∈ goodTwo k R
    · rw [indicator_of_mem hh]
      by_cases hg : g ∈ taxedF δ e S Λ t k R M 𝒲
      · have h1 := mass_point hδ he he1 hΛ hR hR2 ht hg hh
        have h2 : g ∈ calm k R t := hg.2.1
        have h3 : g ∈ 𝒲 := hg.2.2
        simp only [F, G, T, ite_eq_left hg, fresh_fresh, fresh_calm, ite_eq_left h2,
          ite_eq_left h3]
        linarith
      · simp only [F, ite_eq_right hg]; exact hG0 _
    · rw [indicator_of_notMem hh]; exact hG0 _
  -- the mean over the fresh noise
  have h1 : ∫ g, (1/4) * F g ∂gaussLaw ≤ ∫ g, ∫ h, G (T (g, h)) ∂gaussLaw ∂gaussLaw := by
    refine integral_mono_ae (hFi.const_mul _) hGT.integral_prod_left ?_
    filter_upwards [hGT.prod_right_ae] with g hg
    have h2 := integral_mono ((integrable_const (F g)).indicator (goodTwo_measurable k R)) hg
      (key g)
    rw [integral_indicator_const _ (goodTwo_measurable k R), smul_eq_mul] at h2
    exact (mul_le_mul_of_nonneg_right (goodTwo_prob hR hR1) (hF0 g)).trans h2
  have h2 : ∫ g, ∫ h, G (T (g, h)) ∂gaussLaw ∂gaussLaw =
      ∫ g, ∫ h, G (g, h) ∂gaussLaw ∂gaussLaw := by
    rw [← integral_prod G hGi]
    refine (integral_prod (G ∘ T) hGT).symm.trans ?_
    conv_rhs => rw [← fresh_law k R]
    exact (integral_map hTm.aemeasurable hGm.aestronglyMeasurable).symm
  have h3 : ∫ g, ∫ h, G (g, h) ∂gaussLaw ∂gaussLaw ≤
      ∫ g, nearF δ e S k R M g * (8704/e*R^2*B) ∂gaussLaw := by
    refine integral_mono hGi.integral_prod_left
      ((nearF_integrable δ e S k R M).mul_const _) fun g => ?_
    simp only [G]
    rw [integral_const_mul]
    have h4 := hn0 g
    split_ifs with hg
    · have := mul_le_mul_of_nonneg_left (hB g hg)
        (show 0 ≤ nearF δ e S k R M g * (8704/e*R^2) by positivity)
      linarith
    · rw [zero_mul]; positivity
  rw [integral_const_mul] at h1
  rw [integral_mul_const] at h3
  change ∫ g, F g ∂gaussLaw ≤ _
  have e' : 34816/e*(R:ℝ)^2*B = 4*(8704/e*R^2*B) := by ring
  rw [e', mul_assoc]
  linarith

/-! ### The levels -/

/-- Constant for the inner mean. -/
def cin : ℝ := csix + (1 + 4*mom 32)

theorem cin_pos : 0 < cin := by
  have := csix_pos; have := mom_nonneg 32; unfold cin; positivity

open scoped Classical in
theorem mass_inner (hm : 1 ≤ m) (hk : 16^m ≤ k) {g : ℕ → ℝ} (hg : g ∈ calmAt k m) :
    ∫ h, (1 + wsq k (16^m) h)^3 *
      (if fresh k (16^m) g h ∈ rareSet k m then 1 else 0) ∂gaussLaw ≤
      cin * (1/2:ℝ)^(32*(m-1)) * ((16:ℝ)^m)^3 := by
  set s : ℝ := (1/2:ℝ)^(32*(m-1)) with hs
  have hs0 : 0 < s := by positivity
  have hR1 : 1 ≤ 16^m := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hi, hle⟩ := wsq_six hk hR1
  push_cast at hle
  set r : ℝ := (16:ℝ)^m with hr
  have hr0 : 0 < r := by positivity
  have hE : MeasurableSet {h | fresh k (16^m) g h ∈ rareSet k m} :=
    ((fresh_measurable k (16^m)).comp measurable_prodMk_left) (rareSet_measurable k m)
  have hEi : Integrable (fun h : ℕ → ℝ =>
      if fresh k (16^m) g h ∈ rareSet k m then (1:ℝ) else 0) gaussLaw :=
    ((integrable_const (1:ℝ)).indicator hE).congr (ae_of_all _ fun h => by
      simp [indicator, mem_ofPred_eq])
  have hEv : ∫ h : ℕ → ℝ, (if fresh k (16^m) g h ∈ rareSet k m then (1:ℝ) else 0) ∂gaussLaw =
      gaussLaw.real {h | fresh k (16^m) g h ∈ rareSet k m} := by
    rw [← integral_indicator_one hE]
    exact integral_congr_ae (ae_of_all _ fun h => by simp [indicator, mem_ofPred_eq])
  have hp := rare_prob hm hk hg
  rw [← hEv, ← hs] at hp
  have key : ∫ h, (1 + wsq k (16^m) h)^3 *
      (if fresh k (16^m) g h ∈ rareSet k m then 1 else 0) ∂gaussLaw ≤
      ∫ h, (s/r^3 * (1 + wsq k (16^m) h)^6 +
        r^3/s * (if fresh k (16^m) g h ∈ rareSet k m then 1 else 0)) ∂gaussLaw := by
    refine integral_mono_of_nonneg (ae_of_all _ fun h => ?_)
      ((hi.const_mul _).add (hEi.const_mul _)) (ae_of_all _ fun h => ?_)
    · have := wsq_nonneg k (16^m) h
      simp only [Pi.zero_apply]; split_ifs <;> positivity
    · have h0 := wsq_nonneg k (16^m) h
      dsimp only
      split_ifs
      · have h3 : 0 ≤ (1 + wsq k (16^m) h)^3 := by positivity
        rw [show (1 + wsq k (16^m) h)^6 = ((1 + wsq k (16^m) h)^3)^2 by ring]
        set a := (1 + wsq k (16^m) h)^3
        have h1 : 0 ≤ r^3/s * (s/r^3*a - 1)^2 := by positivity
        have h2 : r^3/s * (s/r^3*a - 1)^2 = s/r^3*a^2 - 2*a + r^3/s := by field_simp; ring
        linarith
      · rw [mul_zero, mul_zero, add_zero]; positivity
  refine key.trans ?_
  rw [integral_add (hi.const_mul _) (hEi.const_mul _), integral_const_mul, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hle (show 0 ≤ s/r^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hp (show 0 ≤ r^3/s by positivity)
  have h3 : r^3/s * ((1 + 4*mom 32) * s^2) = (1 + 4*mom 32) * s * r^3 := by field_simp
  have h4 : s/r^3 * (csix * r^6) = csix * s * r^3 := by field_simp
  rw [h3] at h2
  rw [h4] at h1
  unfold cin
  linarith

/-- Every knot lies in at most 2R + 1 windows. -/
theorem nearF_sum (hR1 : 1 ≤ R) (δ e : ℝ) (S : Set ℕ) (M : ℕ) (s : Finset ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ s, nearF δ e S k R M g ≤ 6 * R * M := by
  unfold nearF
  rw [← knotSum_sum s (wallCost δ e S M g)
    (fun k i q j => if k < q + R ∧ q ≤ k + R + 1 then (j:ℝ) - i else 0) M]
  have h1 : MeshExcess.knotSum (wallCost δ e S M g) (fun i q j =>
      ∑ k ∈ s, if k < q + R ∧ q ≤ k + R + 1 then (j:ℝ) - i else 0) M ≤
      MeshExcess.knotSum (wallCost δ e S M g) (fun i _ j => (3*R) * ((j:ℝ) - i)) M := by
    refine MeshExcess.knotSum_mono fun i q j h2 h3 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (len_pos (h2.trans h3)).le
    have h4 : (s.filter fun k => k < q + R ∧ q ≤ k + R + 1) ⊆ Finset.Ico (q-(R+1)) (q+R) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      omega
    have h5 := Finset.card_le_card h4
    rw [Nat.card_Ico] at h5
    have h6 : (s.filter fun k => k < q + R ∧ q ≤ k + R + 1).card ≤ 3*R := by omega
    exact_mod_cast h6
  rw [MeshExcess.knotSum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (knotSum_length (wallCost δ e S M g) M)
    (show (0:ℝ) ≤ 3*R by positivity)
  linarith

open scoped Classical in
/-- The term of the knot k at level m. -/
def massTerm (δ e : ℝ) (S : Set ℕ) (Λ : ℝ) (M k m : ℕ) (g : ℕ → ℝ) : ℝ :=
  if g ∈ taxedF δ e S Λ (4*8^m) k (16^m) M (rareSet k m) then
    lenF δ e S k M g * g (k-1) ^ 4 else 0

/-- Constant for the sum over the levels. -/
def cmass : ℝ := 417792 * 2^24 * cin

theorem cmass_pos : 0 < cmass := by have := cin_pos; unfold cmass; positivity

/-- **All points at one level.** -/
theorem mass_level (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hm : 1 ≤ m)
    (hΛ : 2*(δ*√δ)*Λ*(16^m+2) ≤ √e) (S : Set ℕ) (M : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, 16^m ≤ k) :
    ∑ k ∈ s, ∫ g, massTerm δ e S Λ M k m g ∂gaussLaw ≤ cmass/e * (1/2)^m * M := by
  have hR1 : 1 ≤ 16^m := Nat.one_le_pow _ _ (by norm_num)
  have hR2 : 2 ≤ 16^m := le_trans (by norm_num) (Nat.pow_le_pow_right (n := 16) (by norm_num) hm)
  set B : ℝ := cin * (1/2:ℝ)^(32*(m-1)) * ((16:ℝ)^m)^3 with hB
  have hc := cin_pos
  have hB0 : 0 ≤ B := by positivity
  have ht : (4:ℝ)*8^m ≤ 2*((16^m:ℕ):ℝ) := by
    push_cast
    have h1 : (16:ℝ)^m = 2^m * 8^m := by rw [← mul_pow]; norm_num
    have h2 : (2:ℝ) ≤ 2^m := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hm
    rw [h1]
    have : (0:ℝ) < 8^m := by positivity
    nlinarith
  have h1 : ∑ k ∈ s, ∫ g, massTerm δ e S Λ M k m g ∂gaussLaw ≤
      ∑ k ∈ s, 34816/e*((16^m:ℕ):ℝ)^2*B * ∫ g, nearF δ e S k (16^m) M g ∂gaussLaw := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h2 := mass_rare (S := S) (M := M) (Λ := Λ) hδ he he1 (by push_cast; exact hΛ) (hs k hk)
      hR2 ht (rareSet_measurable k m) hB0 fun g hg => by
        refine le_trans (le_of_eq ?_) (mass_inner hm (hs k hk) hg)
        rfl
    unfold massTerm
    exact h2
  refine h1.trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => nearF_integrable δ e S k (16^m) M]
  have h3 : ∫ g, ∑ k ∈ s, nearF δ e S k (16^m) M g ∂gaussLaw ≤ 6*((16^m:ℕ):ℝ)*M := by
    have h4 := integral_mono (μ := gaussLaw)
      (integrable_finsetSum s fun k _ => nearF_integrable δ e S k (16^m) M)
      (integrable_const (6*((16^m:ℕ):ℝ)*M)) fun g => nearF_sum hR1 δ e S M s g
    simpa using h4
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m-1, by omega⟩
  have e2 : (16:ℝ)^(p+1) = 16*(2^p)^4 := by
    rw [pow_succ, show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  have e1 : ((16^(p+1):ℕ):ℝ) = 16*(2^p)^4 := by rw [← e2]; push_cast; rfl
  have e3 : (1/2:ℝ)^(32*(p+1-1)) = 1/(2^p)^32 := by
    rw [Nat.add_sub_cancel, one_div, inv_pow, one_div, ← pow_mul]; ring_nf
  have e4 : (1/2:ℝ)^(p+1) = 1/(2*2^p) := by
    rw [one_div, inv_pow, one_div, pow_succ]; ring_nf
  have hx : (1:ℝ) ≤ 2^p := one_le_pow₀ one_le_two
  rw [hB, e1, e2, e3, e4]
  unfold cmass
  set x : ℝ := 2^p
  have hx0 : 0 < x := by linarith
  have h5 : 34816/e*(16*x^4)^2*(cin*(1/x^32)*(16*x^4)^3)*(6*(16*x^4)*M) =
      208896*2^24*cin/e*M*(1/x^8) := by field_simp; ring
  have h6 : 417792*2^24*cin/e*(1/(2*x))*M = 208896*2^24*cin/e*M*(1/x) := by field_simp; ring
  rw [h5, h6]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact one_div_le_one_div_of_le hx0 (le_self_pow₀ hx (by norm_num))

end OracleCount.PhiFinite

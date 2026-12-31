import NoFloor.Main
import AllowedBins.Example
import Mathlib.Tactic

/-! # An example that meets every hypothesis

The density 1/2 + x, any finite menu of fractions, and no least width. For almost every sample the
score minus the price is bounded over all finite trees, so nearly best trees exist. One of them can
be chosen as a measurable function of the sample. -/
open Set MeasureTheory Real Filter Topology
open scoped ENNReal
noncomputable section
namespace OracleCount.NoFloor
open AllowedBins CutTree GeneralPilot SharpRisk Penalised
open scoped Classical

variable {F : Finset ℝ} {n A : ℕ} {X : Fin n → ℝ} {η price l r δ ω : ℝ} {f : ℝ → ℝ}

theorem base_nonneg (hη : 0 < η) (hη1 : η ≤ 1/2) (A : ℕ) : 0 ≤ base η A := by
  have : 0 ≤ log (1/η) := log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη).2 (by linarith))
  unfold base; positivity

/-- If the random sum is finite, the score minus the price is bounded over all finite trees. -/
theorem bounded (hn : 0 < n) (hη : 0 < η) (hη1 : η ≤ 1/2) (hFη : ∀ p ∈ F, η ≤ p ∧ p ≤ 1-η)
    (hpr : base η A ≤ price) {ν : ℝ → ℝ → ℝ} (hν : ∀ l r, 0 ≤ l → 0 < ν l r) (d : ℕ) (hl : 0 ≤ l)
    (hlr : l < r) (hd : (1-η)^d*(r-l) ≤ δ)
    (hfin : reach F (shortSum F (leafQ η A) ν δ) d l r (draw n X) ≠ ∞) :
    ∃ C : ℝ, ∀ t : CutTree, t.Uses (fun _ => (F : Set ℝ)) l r →
      ∑ e ∈ t.bins l r, (term X e-price) ≤ C := by
  have hbal {t : CutTree} {l r : ℝ} (ht : t.Uses (fun _ => (F : Set ℝ)) l r) : t.Balanced η :=
    ht.balanced fun _ p hp => hFη p hp
  have short {l r : ℝ} {d : ℕ} (hl : 0 ≤ l) (hlr : l < r) (h : r-l ≤ δ)
      (hfin : reach F (shortSum F (leafQ η A) ν δ) d l r (draw n X) ≠ ∞) :
      ∃ C : ℝ, ∀ t : CutTree, t.Uses (fun _ => (F : Set ℝ)) l r →
        ∑ e ∈ t.bins l r, (term X e-price) ≤ C := by
    have h1 : allTrees F (leafQ η A) (ν l r) l r (draw n X) ≠ ∞ := by
      refine ne_top_of_le_ne_top hfin (le_trans (le_of_eq ?_) (reach_self d _))
      rw [shortSum, ite_eq_left h]
    refine ⟨4*(allTrees F (leafQ η A) (ν l r) l r (draw n X)).toReal +
      2*(cnt X l r*(log (ν l r/n)+1) - ν l r*(r-l)), fun t ht => ?_⟩
    have h2 := (weight_le (X := X) (κ := base η A/8) (ν := ν l r) hη (fun _ => subset_rfl) ht
      (hbal ht) hlr (Nat.lt_succ_self _)).trans (le_iSup (fun d => treeSum F _ (ν l r) d l r (draw n X)) _)
    have h3 := ENNReal.toReal_mono h1 h2
    rw [ENNReal.toReal_ofReal (exp_pos _).le] at h3
    have h4 := (add_one_le_exp _).trans h3
    have h5 := sum_term (X := X) hn hη (hbal ht) (hν l r hl) hlr
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h4 ⊢
    rw [← Finset.sum_div] at h4
    have h6 : base η A/2*(t.bins l r).card ≤ price*(t.bins l r).card := by
      gcongr; linarith [base_nonneg hη hη1 A]
    rw [h5]
    linarith
  induction d generalizing l r with
  | zero => exact short hl hlr (by simpa using hd) hfin
  | succ d ih =>
    rcases le_or_gt (r-l) δ with h | h
    · exact short hl hlr h hfin
    have hw := sub_pos.2 hlr
    have hq : 0 ≤ 1-η := by linarith
    have hsub (p) (hp : p ∈ F) : reach F (shortSum F (leafQ η A) ν δ) d l (l+p*(r-l)) (draw n X) +
        reach F (shortSum F (leafQ η A) ν δ) d (l+p*(r-l)) r (draw n X) ≠ ∞ := by
      refine ne_top_of_le_ne_top hfin (le_trans ?_ le_add_self)
      exact Finset.single_le_sum (f := fun p => reach F (shortSum F (leafQ η A) ν δ) d l (l+p*(r-l)) (draw n X) +
        reach F (shortSum F (leafQ η A) ν δ) d (l+p*(r-l)) r (draw n X)) (fun _ _ => zero_le) hp
    have key (p) (hp : p ∈ F) : ∃ C : ℝ, ∀ t u : CutTree,
        (node p t u).Uses (fun _ => (F : Set ℝ)) l r →
        ∑ e ∈ (node p t u).bins l r, (term X e-price) ≤ C := by
      obtain ⟨k1, k2⟩ := cut_in hη ⟨(hFη p hp).1, by linarith [(hFη p hp).2]⟩ hlr
      have side (q : ℝ) (b : q ≤ 1-η) : (1-η)^d*(q*(r-l)) ≤ δ := by
        calc _ ≤ (1-η)^d*((1-η)*(r-l)) := by gcongr
          _ = (1-η)^(d+1)*(r-l) := by ring
          _ ≤ δ := hd
      have hs := ENNReal.add_ne_top.1 (hsub p hp)
      obtain ⟨C₁, h1⟩ := ih hl k1 (by
        rw [show l+p*(r-l)-l = p*(r-l) by ring]; exact side p (hFη p hp).2) hs.1
      obtain ⟨C₂, h2⟩ := ih (hl.trans k1.le) k2 (by
        rw [show r-(l+p*(r-l)) = (1-p)*(r-l) by ring]
        exact side (1-p) (by linarith [(hFη p hp).1])) hs.2
      refine ⟨C₁+C₂, fun t u ht => ?_⟩
      rw [sum_node hη (hbal ht) hlr]
      exact add_le_add (h1 t ht.2.1) (h2 u ht.2.2)
    choose! C hC using key
    refine ⟨|term X (l,r)-price| + ∑ p ∈ F, |C p|, fun t ht => ?_⟩
    cases t with
    | leaf =>
      simp only [bins, Finset.sum_singleton]
      exact (le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    | node p t u =>
      have hp : p ∈ F := ht.1
      refine (hC p hp t u ht).trans ((le_abs_self _).trans ?_)
      exact (Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _) hp).trans
        (le_add_of_nonneg_left (abs_nonneg _))

/-- There are countably many finite trees with fractions in a finite set. -/
theorem countable_menu (hη : 0 < η) (hFη : ∀ p ∈ F, η ≤ p ∧ p ≤ 1-η) :
    (treeMenu (fun _ => (F : Set ℝ)) 0).Countable := by
  have h1 : (⋃ N : ℕ, {t : CutTree | t.Balanced η ∧ (∃ l r, l < r ∧
      t.Uses (fun _ => (F : Set ℝ)) l r ∧ (t.bins l r).card ≤ N)}).Countable :=
    countable_iUnion fun N => (finite_trees F hη N).countable
  refine (h1.image fun t => t.bins 0 1).mono ?_
  rintro _ ⟨t, ht, -, rfl⟩
  exact ⟨t, mem_iUnion.2 ⟨_, ht.balanced fun _ p hp => hFη p hp, 0, 1, zero_lt_one, ht, le_rfl⟩, rfl⟩

/-- A member within 1 of the supremum can be chosen measurably from a countable family. -/
theorem nearly_choice {Ω : Type*} [MeasurableSpace Ω] (v : Ω → Bins → ℝ) {𝒜 : Set Bins}
    (hc : 𝒜.Countable) (hne : 𝒜.Nonempty) (hv : ∀ B ∈ 𝒜, Measurable fun X => v X B) :
    ∃ fit : Ω → Bins, (∀ X, (∃ C, ∀ B ∈ 𝒜, v X B ≤ C) →
        fit X ∈ 𝒜 ∧ ∀ P ∈ 𝒜, v X P ≤ v X (fit X)+1) ∧
      ∀ G : Ω → Bins → ℝ, (∀ B ∈ 𝒜, Measurable fun X => G X B) → Measurable fun X => G X (fit X) := by
  obtain ⟨B, hB⟩ := hc.exists_eq_range hne
  have hBm (k) : B k ∈ 𝒜 := hB ▸ mem_range_self k
  let good (X : Ω) (k : ℕ) : Prop := ∀ j, v X (B j) ≤ v X (B k)+1
  have hgood (k) : MeasurableSet {X | good X k} := by
    simp only [good, ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hv _ (hBm j)) ((hv _ (hBm k)).add_const 1)
  let p (X : Ω) (k : ℕ) : Prop := good X k ∨ ∀ i, ¬ good X i
  have hp (X) : ∃ k, p X k := by
    by_cases h : ∃ k, good X k
    · exact h.imp fun k hk => .inl hk
    · exact ⟨0, .inr (not_exists.1 h)⟩
  have hpm (k) : MeasurableSet {X | p X k} := by
    have h1 : {X | p X k} = {X | good X k} ∪ {X | ∀ i, ¬ good X i} := by ext X; simp [p]
    rw [h1]
    refine (hgood k).union ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => (hgood i).compl
  have hfind := measurable_find hp hpm
  refine ⟨fun X => B (Nat.find (hp X)), fun X ⟨C, hC⟩ => ⟨hBm _, ?_⟩, fun G hG => ?_⟩
  · have hbdd : BddAbove (range fun k => v X (B k)) := ⟨C, by rintro _ ⟨k, rfl⟩; exact hC _ (hBm k)⟩
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (range_nonempty fun k => v X (B k))
      (sub_one_lt (sSup (range fun k => v X (B k))))
    have h1 : good X k := fun j => by
      have := le_csSup hbdd (mem_range_self j)
      beta_reduce at this hk
      linarith
    have h2 := (Nat.find_spec (hp X)).resolve_right fun h => h k h1
    intro P hP
    obtain ⟨j, rfl⟩ : P ∈ range B := hB ▸ hP
    exact h2 j
  · exact (measurable_from_prod_countable_left (f := fun q : Ω × ℕ => G q.1 (B q.2))
      fun k => hG _ (hBm k)).comp (measurable_id.prodMk hfind)

/-- **The example.** For the density 1/2 + x, a finite menu of fractions and a price that is high
enough, there is for all large n a measurable choice of a finite tree whose likelihood score minus
price is within 1 of the supremum over all finite trees, for almost every sample. There is no
least width. The mean loss is at most C n^(-2/3). -/
theorem linear_example (hF : F.Nonempty) (hF1 : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ fit : (Fin n → ℝ) → Bins,
        (∀ᵐ X ∂sampleLaw density n, NearBest .likelihood price (fun B => B.card) X
          (treeMenu (fun _ => (F : Set ℝ)) 0) (fit X)) ∧
        Integrable (fun X => histLoss density X (fit X)) (sampleLaw density n) ∧
        ∫ X, histLoss density X (fit X) ∂sampleLaw density n ≤ C*(n:ℝ)^(-(2/3):ℝ) := by
  obtain ⟨η, hη, hη1, hFη⟩ := share hF hF1
  obtain ⟨p₀, hp₀, h⟩ := no_floor hF hF1 (m := 1/2) (M := 3/2) (by norm_num) (by norm_num)
  obtain ⟨A, hA, hq, hq2⟩ := exponent F hη hη1
  refine ⟨max p₀ (base η A), lt_max_of_lt_left hp₀, fun price hpr => ?_⟩
  obtain ⟨C, hC⟩ := h price ((le_max_left _ _).trans hpr) density density_h1 (fun x hx => by
    unfold density; constructor <;> linarith [hx.1, hx.2])
  obtain ⟨c, hc, hpay⟩ := pay_mean
  obtain ⟨K, hK, hsc⟩ := scales hη hη1
    (slopeEnergy_nonneg ((Ioc (0:ℝ) 1).indicator (deriv density))) hA
  refine ⟨C, ?_⟩
  filter_upwards [hC (fun _ => 0) (by simp), hsc, eventually_gt_atTop 0] with n hCn
    ⟨δ, ω, d, hδ, hω, hv, hvδ, hηδ, hd, hE, hω2, hfin⟩ hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hfree : ∀ B ∈ treeMenu (fun _ => (F : Set ℝ)) 0, FreePartition B := by
    rintro _ ⟨t, h1, -, rfl⟩
    exact bins_free hη (h1.balanced fun _ p hp => hFη p hp)
  obtain ⟨fit, hfit, hmeas⟩ := nearly_choice
    (fun (X : Fin n → ℝ) B => Score.value .likelihood X B - price*B.card)
    (countable_menu hη hFη) ⟨leaf.bins 0 1, leaf, trivial, by simp [bins], rfl⟩
    fun B hB => (measurable_value .likelihood n (hfree B hB)).sub_const _
  have hbest : ∀ᵐ X ∂sampleLaw density n, NearBest .likelihood price (fun B => B.card) X
      (treeMenu (fun _ => (F : Set ℝ)) 0) (fit X) := by
    filter_upwards [(hpay F η A density n ω δ d density_h1 hF1 hn hω hE hω2 hq hq2).1,
      sample_unit density_h1 n] with X hX hX1
    refine hfit X ?_
    obtain ⟨C, hC⟩ := bounded (X := X) (δ := δ) (ν := fun l _ => rateAt (ext density) n ω l) hn hη hη1
      hFη ((le_max_right _ _).trans hpr)
      (fun l r _ => mul_pos hn' (by linarith [density_h1.dens.nonneg l])) d le_rfl zero_lt_one
      (by simpa using hd) hX.ne
    refine ⟨C, ?_⟩
    rintro _ ⟨t, h1, -, rfl⟩
    rw [value_term (bins_free hη (h1.balanced fun _ p hp => hFη p hp)) hn hX1]
    exact hC t h1
  obtain ⟨k1, k2, -⟩ := hCn (fun _ _ => (F : Set ℝ)) fit (fun _ _ => ⟨hF, subset_rfl⟩) (.best hbest)
    (hmeas (fun X B => histLoss density X B) fun B hB =>
      measurable_histLoss density_h1 n B (hfree B hB)).aestronglyMeasurable
    (hmeas (fun _ B => (B.card:ℝ)) fun _ _ => measurable_const).aestronglyMeasurable
  exact ⟨fit, hbest, k1, k2⟩

end OracleCount.NoFloor

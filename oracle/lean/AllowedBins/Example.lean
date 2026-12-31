module
public import AllowedBins.Menus
import Mathlib.Tactic

/-! # An example that meets every hypothesis

The density 1/2 + x, any finite menu of fractions, and bins of width at least log n / n. The best
tree exists, and it can be chosen as a measurable function of the sample. -/
open Set MeasureTheory Real Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open GeneralPilot SharpRisk Penalised CutTree
open scoped Classical

variable {n : ℕ} {F : Finset ℝ} {η w l r : ℝ}

/-- There are finitely many trees with fractions in a finite set and at most N leaves. -/
theorem finite_trees (F : Finset ℝ) (hη : 0 < η) (N : ℕ) :
    {t : CutTree | t.Balanced η ∧ (∃ l r, l < r ∧ t.Uses (fun _ => (F : Set ℝ)) l r ∧
      (t.bins l r).card ≤ N)}.Finite := by
  induction N with
  | zero =>
    refine Set.finite_empty.subset ?_
    rintro t ⟨-, l, r, -, -, h⟩
    exact absurd (card_pos (t := t) (l := l) (r := r)) (by omega)
  | succ N ih =>
    refine ((Set.finite_singleton leaf).union
      ((F.finite_toSet.prod (ih.prod ih)).image
        fun x : ℝ × CutTree × CutTree => CutTree.node x.1 x.2.1 x.2.2)).subset ?_
    rintro t ⟨hb, l, r, hlr, hu, hc⟩
    cases t with
    | leaf => exact .inl rfl
    | node p t u =>
      right
      obtain ⟨h1, h2⟩ := cut_in hη hb.1 hlr
      have hd : ((CutTree.node p t u).bins l r).card = (t.bins l (l+p*(r-l))).card + (u.bins (l+p*(r-l)) r).card :=
        Finset.card_union_of_disjoint (bins_disjoint hη hb hlr)
      have c1 := card_pos (t := t) (l := l) (r := l+p*(r-l))
      have c2 := card_pos (t := u) (l := l+p*(r-l)) (r := r)
      have c3 : (t.bins l (l+p*(r-l))).card ≤ N := by omega
      have c4 : (u.bins (l+p*(r-l)) r).card ≤ N := by omega
      exact ⟨(p, t, u), ⟨hu.1, ⟨hb.2.1, _, _, h1, hu.2.1, c3⟩, ⟨hb.2.2, _, _, h2, hu.2.2, c4⟩⟩, rfl⟩

theorem finite_treeMenu (hF : ∀ p ∈ F, η ≤ p ∧ η ≤ 1-p) (hη : 0 < η) (hw : 0 < w) :
    (treeMenu (fun _ => (F : Set ℝ)) w).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1/w)
  refine ((finite_trees F hη N).image fun t => t.bins 0 1).subset ?_
  rintro _ ⟨t, h1, h2, rfl⟩
  have hb : t.Balanced η := h1.balanced fun _ p hp => ⟨(hF p hp).1, by linarith [(hF p hp).2]⟩
  refine ⟨t, ⟨hb, 0, 1, zero_lt_one, h1, ?_⟩, rfl⟩
  have h3 := wide_card (bins_free hη hb) subset_rfl h2
  rw [← le_div_iff₀ hw] at h3
  exact_mod_cast h3.trans hN

/-- A best member of a finite family can be chosen measurably. -/
theorem measurable_choice {Ω : Type*} [MeasurableSpace Ω] (v : Ω → Bins → ℝ) (A : Finset Bins)
    (hA : A.Nonempty) (hv : ∀ B ∈ A, Measurable fun X => v X B) :
    ∃ fit : Ω → Bins, (∀ X, fit X ∈ A ∧ ∀ P ∈ A, v X P ≤ v X (fit X)) ∧
      ∀ G : Ω → Bins → ℝ, (∀ B ∈ A, Measurable fun X => G X B) → Measurable fun X => G X (fit X) := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton B =>
    exact ⟨fun _ => B, fun X => ⟨Finset.mem_singleton_self _, fun P hP => by
      rw [Finset.mem_singleton.1 hP]⟩, fun G hG => hG B (Finset.mem_singleton_self _)⟩
  | cons B A hB hA ih =>
    obtain ⟨fit, h1, h2⟩ := ih fun C hC => hv C (Finset.mem_cons_of_mem hC)
    have hs : MeasurableSet {X | v X (fit X) ≤ v X B} :=
      measurableSet_le (h2 v fun C hC => hv C (Finset.mem_cons_of_mem hC))
        (hv B (Finset.mem_cons_self _ _))
    refine ⟨fun X => if v X (fit X) ≤ v X B then B else fit X, fun X => ?_, fun G hG => ?_⟩
    · beta_reduce
      split_ifs with h
      · refine ⟨Finset.mem_cons_self _ _, fun P hP => ?_⟩
        rcases Finset.mem_cons.1 hP with rfl | hP
        · exact le_rfl
        · exact ((h1 X).2 P hP).trans h
      · refine ⟨Finset.mem_cons_of_mem (h1 X).1, fun P hP => ?_⟩
        rcases Finset.mem_cons.1 hP with rfl | hP
        · exact (not_le.1 h).le
        · exact (h1 X).2 P hP
    · have : (fun X => G X (if v X (fit X) ≤ v X B then B else fit X)) =
          fun X => if v X (fit X) ≤ v X B then G X B else G X (fit X) := by
        funext X; split_ifs <;> rfl
      rw [this]
      exact Measurable.ite hs (hG B (Finset.mem_cons_self _ _))
        (h2 G fun C hC => hG C (Finset.mem_cons_of_mem hC))

theorem measurable_value (s : Score) (n : ℕ) {B : Bins} (hB : FreePartition B) :
    Measurable fun X : Fin n → ℝ => s.value X B := by
  have h1 (l r : ℝ) : Measurable fun X : Fin n → ℝ => sampleHeight X l r :=
    (measurable_sampleMass n l r).div_const _
  cases s with
  | squares =>
    simp_rw [value_squares hB, energy]
    exact (Finset.measurable_sum _ fun e _ => ((h1 _ _).pow_const 2).const_mul _).const_mul _
  | likelihood =>
    refine (Finset.measurable_sum _ fun i _ => Real.measurable_log.comp ?_).const_mul _
    refine Finset.measurable_sum _ fun e _ => ?_
    have h2 : (fun X : Fin n → ℝ => (Ico e.1 e.2).indicator (fun _ => sampleHeight X e.1 e.2) (X i)) =
        ((fun X => X i) ⁻¹' Ico e.1 e.2).indicator fun X => sampleHeight X e.1 e.2 := by
      funext X; simp [indicator_apply]
    exact h2 ▸ (h1 _ _).indicator (measurable_pi_apply i measurableSet_Ico)

/-- **The example.** For the density 1/2 + x, a finite menu of fractions, either score and a price
per bin that is high enough, the best tree with bins of width at least log n / n exists for all
large n, can be chosen measurably, and has mean loss at most C n^(-2/3). -/
theorem linear_example (s : Score) (hF : F.Nonempty) (hF1 : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ fit : (Fin n → ℝ) → Bins,
        (∀ X, fit X ∈ treeMenu (fun _ => (F : Set ℝ)) (log n/n) ∧
          ∀ P ∈ treeMenu (fun _ => (F : Set ℝ)) (log n/n),
            s.value X P - price*P.card ≤ s.value X (fit X) - price*(fit X).card) ∧
        Integrable (fun X => histLoss density X (fit X)) (sampleLaw density n) ∧
        ∫ X, histLoss density X (fit X) ∂sampleLaw density n ≤ C*(n:ℝ)^(-(2/3):ℝ) := by
  obtain ⟨q, hq, hmin⟩ := F.exists_min_image (fun p => min p (1-p)) hF
  have h1 := hF1 q hq
  have hη : 0 < min q (1-q) := lt_min h1.1 (by linarith [h1.2])
  have hFη : ∀ p ∈ F, min q (1-q) ≤ p ∧ min q (1-q) ≤ 1-p := fun p hp =>
    ⟨(hmin p hp).trans (min_le_left _ _), (hmin p hp).trans (min_le_right _ _)⟩
  obtain ⟨p₀, hp₀, h⟩ := finite_menu_rate s hF hF1 (a := 1) (m := 1/2) (M := 3/2) one_pos
    (by norm_num) (by norm_num)
  refine ⟨p₀, hp₀, fun price hpr => ?_⟩
  have hsuit : Suits s (1/2) (3/2) density := by
    refine ⟨fun x hx => ?_, fun _ x hx => ?_⟩ <;> unfold density <;> linarith [hx.1, hx.2]
  obtain ⟨C, hC⟩ := h price hpr density density_h1 hsuit
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(log n/n)) atTop (𝓝 0) := by
    have h2 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h3 : (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ) = n := by rw [← rpow_add hn']; norm_num
    have h4 : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
    have h5 : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
    simp only [Function.comp_apply]
    rw [mul_div_assoc', div_eq_div_iff h4.ne' hn'.ne']
    calc _ = log n*((n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ)) := by rw [h3]
      _ = _ := by ring
  refine ⟨C, ?_⟩
  filter_upwards [hC (fun n => log n/n) (Eventually.of_forall fun n => by rw [one_mul]) hlim,
    eventually_ge_atTop 2] with n hn hn2
  have hn' : (1:ℝ) < n := by exact_mod_cast hn2
  have hw : 0 < log n/n := div_pos (log_pos hn') (by linarith)
  have hfin := finite_treeMenu hFη hη hw
  have hne : hfin.toFinset.Nonempty := by
    refine ⟨leaf.bins 0 1, hfin.mem_toFinset.2 ⟨leaf, trivial, fun e he => ?_, rfl⟩⟩
    simp only [bins, Finset.mem_singleton] at he
    subst he
    rw [sub_zero, div_le_one (by linarith)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)]
  have hfree : ∀ B ∈ hfin.toFinset, FreePartition B := by
    intro B hB
    obtain ⟨t, h1, -, rfl⟩ := hfin.mem_toFinset.1 hB
    exact bins_free hη (h1.balanced fun _ p hp => ⟨(hFη p hp).1, by linarith [(hFη p hp).2]⟩)
  obtain ⟨fit, hfit, hmeas⟩ := measurable_choice (fun (X : Fin n → ℝ) B => s.value X B - price*B.card)
    hfin.toFinset hne fun B hB => (measurable_value s n (hfree B hB)).sub_const _
  have hbest : ∀ X, fit X ∈ treeMenu (fun _ => (F : Set ℝ)) (log n/n) ∧
      ∀ P ∈ treeMenu (fun _ => (F : Set ℝ)) (log n/n),
        s.value X P - price*P.card ≤ s.value X (fit X) - price*(fit X).card := fun X =>
    ⟨hfin.mem_toFinset.1 (hfit X).1, fun P hP => (hfit X).2 P (hfin.mem_toFinset.2 hP)⟩
  obtain ⟨k1, k2, -⟩ := hn fit (.best fun X => ⟨(hbest X).1, fun P hP => by
      linarith [(hbest X).2 P hP]⟩)
    (hmeas (fun X B => histLoss density X B) fun B hB =>
      measurable_histLoss density_h1 n B (hfree B hB)).aestronglyMeasurable
    (hmeas (fun _ B => (B.card:ℝ)) fun _ _ => measurable_const).aestronglyMeasurable
  exact ⟨fit, hbest, k1, k2⟩

end OracleCount.AllowedBins

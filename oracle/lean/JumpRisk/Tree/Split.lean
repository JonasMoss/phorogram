module

public import JumpRisk.Tree.Pairs
public import GeneralPilot.Selection

/-! # The estimate for a known bound M

The first half of the sample gives the least squares lines on every tree of depth at most n,
clipped to [0,M]. The second half selects the tree. `est_risk`: the risk is at most three times
the squared error of any lines on any of these trees, plus 300 M/n for each piece of the tree. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- The first half of the sample. -/
def First (n : ℕ) (i : Fin n) : Prop := i.val < n / 2

instance : DecidablePred (First n) := fun _ => Nat.decLt _ _

abbrev half₁ (X : Fin n → ℝ) : {i // First n i} → ℝ := fun i => X i
abbrev half₂ (X : Fin n → ℝ) : {i // ¬ First n i} → ℝ := fun i => X i

theorem card₁ : Fintype.card {i // First n i} = n / 2 := by
  rw [Fintype.card_subtype]
  have := Fin.card_filter_val_lt (n := n) (m := n/2)
  simpa [First, Nat.div_le_self] using this

theorem card₂ : Fintype.card {i // ¬ First n i} = n - n / 2 := by
  rw [Fintype.card_subtype_compl, card₁, Fintype.card_fin]

/-- The score of a tree. -/
def treeScore (M : ℝ) (T : Tree) (X : Fin n → ℝ) : ℝ :=
  score M (cand M (half₁ X) T) T.leaves (half₂ X)

theorem measurable_treeScore (T : Tree) : Measurable (treeScore (n := n) M T) := by
  have h1 : Measurable (half₁ (n := n)) := by unfold half₁; fun_prop
  have h2 : Measurable (half₂ (n := n)) := by unfold half₂; fun_prop
  have h3 : Measurable (Function.uncurry fun X : Fin n → ℝ => cand M (half₁ X) T) :=
    measurable_cand h1 T
  unfold treeScore score
  refine Measurable.add_const (Measurable.sub ?_ ((measurable_emp h2 h3).const_mul 2)) _
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  exact measurable_int _ (h3.pow_const 2)

instance (n : ℕ) : Nonempty {T // T ∈ Tree.upTo n} := ⟨⟨_, Tree.leaf_mem n⟩⟩

theorem exists_pick (M : ℝ) (n : ℕ) : ∃ s : (Fin n → ℝ) → {T // T ∈ Tree.upTo n},
    (∀ j, MeasurableSet {X | s X = j}) ∧ ∀ X (j : {T // T ∈ Tree.upTo n}),
      treeScore M (s X).1 X ≤ treeScore M j.1 X :=
  exists_argmin (S := fun j : {T // T ∈ Tree.upTo n} => treeScore (n := n) M j.1)
    fun j => measurable_treeScore j.1

/-- The selected tree. -/
def pick (M : ℝ) (n : ℕ) : (Fin n → ℝ) → {T // T ∈ Tree.upTo n} := (exists_pick M n).choose

/-- **The estimate** for a known bound M. -/
def est (M : ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := cand M (half₁ X) (pick M n X).1

theorem measurable_est (M : ℝ) (n : ℕ) : Measurable (Function.uncurry (est M n)) := by
  let _ : MeasurableSpace {T // T ∈ Tree.upTo n} := ⊤
  have h1 : Measurable (half₁ (n := n)) := by unfold half₁; fun_prop
  have hp : Measurable (pick M n) := measurable_to_countable' (exists_pick M n).choose_spec.1
  have hF : Measurable fun p : {T // T ∈ Tree.upTo n} × (Fin n → ℝ) × ℝ =>
      cand M (half₁ p.2.1) p.1.1 p.2.2 := measurable_from_prod_countable_right fun T =>
    measurable_cand h1 T.1
  have h2 : ∀ F : {T // T ∈ Tree.upTo n} × (Fin n → ℝ) × ℝ → ℝ, Measurable F →
      Measurable fun q : (Fin n → ℝ) × ℝ => F (pick M n q.1, q) := fun F h => by fun_prop
  exact h2 _ hF

theorem est_cand (hM : 0 ≤ M) (X : Fin n → ℝ) : Cand M (est M n X) := cand_cand hM _ _

/-- **The risk of the estimate** for a known bound M. -/
theorem est_risk (h : Box M f) (hM : 0 < M) (hn : 2 ≤ n) {T₀ : Tree} (hT : T₀ ∈ Tree.upTo n)
    {e : ℝ} (hg : Good f T₀ 0 1 e) :
    ∫ X, sqDist (est M n X) f ∂sampleLaw f n ≤ 3 * e + 300 * M / n * T₀.leaves := by
  have := h.prob
  have : Nonempty {i // First n i} := Fintype.card_pos_iff.mp (by rw [card₁]; omega)
  have : Nonempty {i // ¬ First n i} := Fintype.card_pos_iff.mp (by rw [card₂]; omega)
  set c₁ : ℝ := (Fintype.card {i // First n i} : ℝ) with hc₁
  set c₂ : ℝ := (Fintype.card {i // ¬ First n i} : ℝ) with hc₂
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have k₁ : (n:ℝ) / 3 ≤ c₁ := by
    rw [div_le_iff₀ three_pos, hc₁, card₁]; exact_mod_cast (by omega : n ≤ n / 2 * 3)
  have k₂ : (n:ℝ) / 3 ≤ c₂ := by
    rw [div_le_iff₀ three_pos, hc₂, card₂]; exact_mod_cast (by omega : n ≤ (n - n / 2) * 3)
  have hL : (1:ℝ) ≤ T₀.leaves := by exact_mod_cast T₀.leaves_pos
  let R : ({i // First n i} → ℝ) × ({i // ¬ First n i} → ℝ) → ℝ := fun p =>
    3 * (∫ x in (0:ℝ)..(0+1), (pw (lineFit p.1) T₀ 0 1 x - f x) ^ 2) + 64 * M / c₂ * T₀.leaves +
      32 * M / c₂ * ∑ T ∈ Tree.upTo n, edev M f (cand M p.1 T) (cand M p.1 T₀) T.leaves p.2
  have hR : ∀ X, sqDist (est M n X) f ≤ R (half₁ X, half₂ X) := fun X => by
    have h1 := select_bound (κ := {i // ¬ First n i}) h hM (g := cand M (half₁ X))
      (cand_cand hM.le _) (pick M n X).2 (half₂ X) ((exists_pick M n).choose_spec.2 X ⟨T₀, hT⟩)
    have h2 := clip_error h (half₁ X) T₀
    dsimp only at h1
    rw [← hc₂] at h1
    exact h1.trans (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left h2 (by norm_num)) _) _)
  obtain ⟨i1, j1⟩ := fit_risk (ι := {i // First n i}) h T₀ one_pos hg
  have hE := fun T : Tree => edev_prod (ι := {i // First n i}) (κ := {i // ¬ First n i})
    h hM T T₀ T.leaves
  have i2 := integrable_finsetSum (Tree.upTo n) fun T _ => (hE T).1
  have i3 := (i1.comp_fst (Measure.pi fun _ : {i // ¬ First n i} => densLaw f)).const_mul 3
  have i4 := i3.add (integrable_const (64 * M / c₂ * T₀.leaves))
  have hi : Integrable R ((Measure.pi fun _ => densLaw f).prod (Measure.pi fun _ => densLaw f)) :=
    i4.add (i2.const_mul _)
  have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => densLaw f) (First n)
  have hs : ∑ T ∈ Tree.upTo n, Real.exp (-2) ^ T.leaves ≤ 1/2 := by
    have h4 : Real.exp (-2) ≤ 1/4 := by
      rw [Real.exp_neg, show (1:ℝ)/4 = 4⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num) ?_
      have h5 := Real.add_one_le_exp 1
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    exact (Tree.sum_leaves_le (Real.exp_pos _).le h4 n).trans (by linarith)
  calc ∫ X, sqDist (est M n X) f ∂sampleLaw f n
      ≤ ∫ X, R (half₁ X, half₂ X) ∂sampleLaw f n :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sqDist_nonneg _ _)
          (mp.integrable_comp_of_integrable hi) (ae_of_all _ hR)
    _ = ∫ p, R p ∂(Measure.pi fun _ => densLaw f).prod (Measure.pi fun _ => densLaw f) :=
        mp.integral_comp' (f :=
          MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (First n)) R
    _ ≤ 3 * (e + 2 * M / c₁ * T₀.leaves) + 64 * M / c₂ * T₀.leaves + 32 * M / c₂ * (1/2) := by
        have e1 := integral_add i4 (i2.const_mul (32 * M / c₂))
        have e2 := integral_add i3 (integrable_const (64 * M / c₂ * T₀.leaves))
        have e3 := integral_fun_fst (μ := Measure.pi fun _ : {i // First n i} => densLaw f)
          (ν := Measure.pi fun _ : {i // ¬ First n i} => densLaw f)
          fun Y => ∫ x in (0:ℝ)..(0+1), (pw (lineFit Y) T₀ 0 1 x - f x) ^ 2
        simp only [probReal_univ, one_smul] at e3
        simp only [Pi.add_apply] at e1
        simp only [R]
        rw [e1, e2, integral_const_mul (3:ℝ), integral_const_mul (32 * M / c₂),
          integral_finsetSum _ fun T _ => (hE T).1, e3]
        have h6 := (Finset.sum_le_sum fun T (_ : T ∈ Tree.upTo n) => (hE T).2).trans hs
        have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 32 * M / c₂)
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        linarith
    _ ≤ _ := by
        have hn3 : 0 < (n:ℝ) / 3 := by positivity
        have a1 : M / c₁ ≤ 3 * (M / n) := by
          refine (div_le_div_of_nonneg_left hM.le hn3 k₁).trans_eq ?_
          field_simp
        have a2 : M / c₂ ≤ 3 * (M / n) := by
          refine (div_le_div_of_nonneg_left hM.le hn3 k₂).trans_eq ?_
          field_simp
        have a0 : 0 < M / n := by positivity
        have b1 := mul_le_mul_of_nonneg_right a1 (zero_le_one.trans hL)
        have b2 := mul_le_mul_of_nonneg_right a2 (zero_le_one.trans hL)
        have b3 := mul_le_mul_of_nonneg_left hL a0.le
        have r1 : 2 * M / c₁ * T₀.leaves = 2 * (M / c₁ * T₀.leaves) := by ring
        have r2 : 64 * M / c₂ * T₀.leaves = 64 * (M / c₂ * T₀.leaves) := by ring
        have r3 : 32 * M / c₂ * (1/2) = 16 * (M / c₂) := by ring
        have r4 : 300 * M / n * T₀.leaves = 300 * (M / n * T₀.leaves) := by ring
        rw [r1, r2, r3, r4]
        nlinarith

end OracleCount.JumpRisk

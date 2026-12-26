module

public import JumpRisk.Tree.Clip
public import GeneralPilot.Selection

/-! # The estimate for a known height B

The first of two independent samples gives the least squares lines on every tree of depth at most
d, clipped to [0,B]. The second one selects the tree. `est_risk`: the risk is at most three times
the squared error of any lines on any of these trees, plus 86 B/m for each piece of the tree. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M B : ℝ} {P : Measure ℝ} {f : ℝ → ℝ} {m d : ℕ}

/-- The price of a unit at height B. -/
def price (B : ℝ) (m L : ℕ) : ℝ := 32 * B / m * L

/-- The score of a tree. -/
def treeScore (B : ℝ) (T : Tree) (p : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  score (cand B p.1 T) (price B m T.leaves) p.2

theorem measurable_score {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {G : Ω → ℝ → ℝ}
    {W : Ω → κ → ℝ} (hG : Measurable (Function.uncurry G)) (hW : Measurable W) (c : ℝ) :
    Measurable fun ω => score (G ω) c (W ω) := by
  unfold score
  refine Measurable.add_const (Measurable.sub ?_ ((measurable_emp hW hG).const_mul 2)) _
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  exact measurable_int _ (hG.pow_const 2)

instance (d : ℕ) : Nonempty {T // T ∈ Tree.upTo d} := ⟨⟨_, Tree.leaf_mem d⟩⟩

theorem exists_pick (B : ℝ) (m d : ℕ) :
    ∃ s : (Fin m → ℝ) × (Fin m → ℝ) → {T // T ∈ Tree.upTo d},
    (∀ j, MeasurableSet {p | s p = j}) ∧ ∀ p (j : {T // T ∈ Tree.upTo d}),
      treeScore B (s p).1 p ≤ treeScore B j.1 p :=
  exists_argmin (S := fun j : {T // T ∈ Tree.upTo d} => treeScore (m := m) B j.1)
    fun j => measurable_score (measurable_cand measurable_fst j.1) measurable_snd _

/-- The selected tree. -/
def pick (B : ℝ) (m d : ℕ) : (Fin m → ℝ) × (Fin m → ℝ) → {T // T ∈ Tree.upTo d} :=
  (exists_pick B m d).choose

/-- **The estimate** for a known height B. -/
def est (B : ℝ) (m d : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ → ℝ := cand B p.1 (pick B m d p).1

theorem measurable_est (B : ℝ) (m d : ℕ) : Measurable (Function.uncurry (est B m d)) := by
  let _ : MeasurableSpace {T // T ∈ Tree.upTo d} := ⊤
  have hp : Measurable (pick B m d) := measurable_to_countable' (exists_pick B m d).choose_spec.1
  have hF : Measurable fun q : {T // T ∈ Tree.upTo d} × ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ =>
      cand B q.2.1.1 q.1.1 q.2.2 := measurable_from_prod_countable_right fun T =>
    measurable_cand (Y := Prod.fst) measurable_fst T.1
  have h2 : ∀ F : {T // T ∈ Tree.upTo d} × ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ → ℝ, Measurable F →
      Measurable fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ => F (pick B m d q.1, q) :=
    fun F h => by fun_prop
  exact h2 _ hF

theorem est_cand (hB : 0 ≤ B) (p : (Fin m → ℝ) × (Fin m → ℝ)) : Cand B (est B m d p) :=
  cand_cand hB _ _

theorem sqDist_le {B : ℝ} {u g : ℝ → ℝ} (hu : Cand B u) (hg : Cand M g) :
    sqDist u g ≤ (B + M) ^ 2 := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := (B + M) ^ 2) (f := fun x => (u x - g x) ^ 2) fun x _ => by
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans ?_) 2
      exact add_le_add (hu.abs_le x) (hg.abs_le x)
  refine (le_abs_self _).trans (h1.trans_eq ?_)
  norm_num

/-- The loss of an estimate is measurable and bounded. -/
theorem loss_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ → ℝ} (hq : Measurable (Function.uncurry q)) (hB : ∀ ω, Cand B (q ω))
    (hf : Cand M f) : Integrable (fun ω => sqDist (q ω) f) μ := by
  refine integrable_bdd (B := (B + M) ^ 2) ?_ fun ω => ?_
  · have hf1 := hf.meas
    have h : Measurable fun p : Ω × ℝ => (Function.uncurry q p - f p.2) ^ 2 := by fun_prop
    simp only [sqDist_eq]
    exact measurable_int (G := fun ω x => (q ω x - f x) ^ 2) _ h
  · rw [abs_of_nonneg (sqDist_nonneg _ _)]
    exact sqDist_le (hB ω) hf

theorem exp_two_le : Real.exp (-2) ≤ 1/4 := by
  rw [Real.exp_neg, show (1:ℝ)/4 = 4⁻¹ by norm_num]
  refine inv_anti₀ (by norm_num) ?_
  have h := Real.add_one_le_exp 1
  rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

theorem exp_price (hB : 0 < B) (hm : 0 < m) (L : ℕ) :
    Real.exp (-((m:ℝ) / (16 * B) * price B m L)) = Real.exp (-2) ^ L := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_natCast_mul, price]
  congr 1; field_simp; ring

/-- **The risk of the estimate** for a known height B. -/
theorem est_risk (h : Box M P f) (hB : 0 < B) (hM : M ≤ B) (hm : 0 < m) {T₀ : Tree}
    (hT : T₀ ∈ Tree.upTo d) {e : ℝ} (hg : Good f T₀ 0 1 e) :
    ∫ p, sqDist (est B m d p) f ∂(Measure.pi fun _ => P).prod (Measure.pi fun _ => P) ≤
      3 * e + 86 * B / m * T₀.leaves := by
  have := h.prob
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [integral_prod _ (loss_integrable (measurable_est B m d) (fun p => est_cand hB.le p) h.cand)]
  obtain ⟨i1, j1⟩ := fit_risk (ι := Fin m) h T₀ le_rfl one_pos (by norm_num) hg
  have hS : ∀ Y : Fin m → ℝ, ∫ Z, sqDist (est B m d (Y, Z)) f ∂(Measure.pi fun _ => P) ≤
      3 * (∫ x in (0:ℝ)..(0+1), (pw (lineFit Y) T₀ 0 1 x - f x) ^ 2) +
        (2 * price B m T₀.leaves + 32 * B / m * (1/2)) := fun Y => by
    have h1 := select_risk (κ := Fin m) h (S := Tree.upTo d) (g := cand B Y) (B := fun _ => B)
      (D := fun _ => B) (c := fun T => price B m T.leaves) (fun T => cand_cand hB.le Y T)
      (i := T₀) (fun _ => ⟨hB, hM, le_rfl, le_rfl⟩) (s := fun Z => (pick B m d (Y, Z)).1)
      fun Z => ⟨(pick B m d (Y, Z)).2, (exists_pick B m d).choose_spec.2 (Y, Z) ⟨T₀, hT⟩⟩
    have e1 := fun T : Tree => exp_price hB hm T.leaves
    simp only [Fintype.card_fin, e1, ← Finset.mul_sum] at h1
    have h3 := Tree.sum_leaves_le (Real.exp_pos _).le exp_two_le d
    have h2 := mul_le_mul_of_nonneg_left (h3.trans (by linarith [exp_two_le] : _ ≤ (1/2:ℝ)))
      (by positivity : 0 ≤ 32 * B / m)
    rw [add_assoc] at h1
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (clip_error h hM Y T₀) three_pos.le)
      (add_le_add_right h2 _))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sqDist_nonneg _ _)
    ((i1.const_mul 3).add (integrable_const _)) (ae_of_all _ hS)).trans ?_
  have e1 := integral_add (i1.const_mul 3) (integrable_const (μ := Measure.pi fun _ : Fin m => P)
    (2 * price B m T₀.leaves + 32 * B / m * (1/2)))
  simp only [Pi.add_apply] at e1 ⊢
  rw [e1, integral_const_mul]
  have hL : (1:ℝ) ≤ T₀.leaves := by exact_mod_cast T₀.leaves_pos
  have a1 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ B / m)
  have a2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM hm'.le)
    (zero_le_one.trans hL)
  simp only [Fintype.card_fin, price, integral_const, probReal_univ, one_smul] at j1 ⊢
  have r1 : 2 * M / m * T₀.leaves = 2 * (M / m * T₀.leaves) := by ring
  have r2 : 32 * B / m * T₀.leaves = 32 * (B / m * T₀.leaves) := by ring
  have r3 : 86 * B / m * T₀.leaves = 86 * (B / m * T₀.leaves) := by ring
  have r4 : 32 * B / m * (1/2) = 16 * (B / m) := by ring
  rw [r1] at j1
  rw [r2, r3, r4]
  linarith

end OracleCount.JumpRisk

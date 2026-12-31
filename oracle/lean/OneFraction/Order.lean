import OneFraction.Counts
import PricedTree.GridLaw
import Mathlib.Tactic

/-! # From one cut to a whole tree

`gainY y t j` is the best total gain when the root pays y(Z) in place of Z². `best E t j` is the best
total gain when a cut of [l,r) into parts with a and b observations pays E l r a b. If each single cut
of a sample is below (above) y(Z) for every increasing convex test function, so is the best tree. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace OracleCount.OneFraction
open TwoNormal PricedTree PricedTree.Grid

local notation "γ" => gaussianReal 0 1

theorem convex_add {ψ : ℝ → ℝ} (h : Grid.Convex ψ) (s : ℝ) : Grid.Convex fun u => ψ (s + u) :=
  ⟨fun x y hxy => h.1 (by linarith), shift_lip h.2.1 s, by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := h.2.2.2 (mem_univ (s+x)) (mem_univ (s+y)) ha hb hab
    refine le_of_eq_of_le (congrArg ψ ?_) this
    simp only [smul_eq_mul]; linear_combination (-s)*hab⟩

theorem convex_cut {ψ : ℝ → ℝ} (h : Grid.Convex ψ) (t : ℝ) : Grid.Convex fun u => ψ (max 0 (u - t)) := by
  have := (convex_tests t).shift ψ h 0 le_rfl
  simpa using this

theorem convex_avg {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ψ : ℝ → ℝ}
    (h : Grid.Convex ψ) {X : Ω → ℝ} (hX : Integrable X μ) : Grid.Convex fun u => ∫ o, ψ (u + X o) ∂μ := by
  have i (u : ℝ) : Integrable (fun o => ψ (u + X o)) μ := lip_int (shift_lip h.2.1 u) hX
  refine ⟨fun x y hxy => integral_mono (i x) (i y) fun o => h.1 (by linarith), ?_, convex_univ,
    fun x _ y _ a b ha hb hab => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← integral_sub (i x) (i y)]
    refine (abs_integral_le_integral_abs).trans ?_
    have : ∫ _ : Ω, dist x y ∂μ = dist x y := by simp
    rw [← this]
    refine integral_mono ((i x).sub (i y)).abs (integrable_const _) fun o => ?_
    simpa [Real.dist_eq] using h.2.1.dist_le_mul (x + X o) (y + X o)
  · simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((i x).const_mul a) ((i y).const_mul b)]
    refine integral_mono (i _) (((i x).const_mul a).add ((i y).const_mul b)) fun o => ?_
    have := h.2.2.2 (mem_univ (x + X o)) (mem_univ (y + X o)) ha hb hab
    simp only [smul_eq_mul] at this
    refine le_of_eq_of_le (congrArg ψ ?_) this
    linear_combination -(X o)*hab

/-- The best total gain when a node pays y(Z). -/
def gainY (y : ℝ → ℝ) (t : ℝ) : ℕ → Field → ℝ
  | 0, _ => 0
  | j+1, Z => max 0 (y (Z []) - t + gainY y t j (child false Z) + gainY y t j (child true Z))

theorem gainY_sq (t : ℝ) (j : ℕ) (Z : Field) : gainY (fun x => x^2) t j Z = PricedTree.gain t j Z := by
  induction j generalizing Z with
  | zero => rfl
  | succ j ih => simp only [gainY, PricedTree.gain, ih]

variable {y : ℝ → ℝ} {t : ℝ}

theorem gainY_nonneg (j : ℕ) (Z : Field) : 0 ≤ gainY y t j Z := by
  cases j
  · exact le_rfl
  · exact le_max_left _ _

theorem gainY_meas (hy : Measurable y) (j : ℕ) : Measurable (gainY y t j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    change Measurable fun Z : Field => max 0 (y (Z []) - t + gainY y t j (child false Z) + gainY y t j (child true Z))
    fun_prop

theorem tri_int {g : Field → ℝ} {y : ℝ → ℝ} (hy : Integrable y γ) (hg : Integrable g noise) (a : ℝ) :
    Integrable (fun p : ℝ × Field × Field => y p.1 - a + g p.2.1 + g p.2.2) ((γ).prod (noise.prod noise)) :=
  ((((hy.comp_fst _).sub (integrable_const a))).add ((hg.comp_fst noise).comp_snd _)).add
    ((hg.comp_snd noise).comp_snd _)

theorem gainY_int (hm : Measurable y) (hy : Integrable y γ) (j : ℕ) : Integrable (gainY y t j) noise := by
  induction j with
  | zero => exact integrable_const _
  | succ j ih =>
    rw [← split.integrable_comp (gainY_meas hm (j+1)).aestronglyMeasurable]
    exact ((integrable_const (0:ℝ)).sup (tri_int hy ih t)).congr (ae_of_all _ fun p => rfl)

/-- The mean of ψ of the best gain, computed one variable after the other. -/
theorem gainY_step (hm : Measurable y) (hy : Integrable y γ) (j : ℕ) {ψ : ℝ → ℝ} (h : Grid.Convex ψ) :
    ∫ Z, ψ (gainY y t (j+1) Z) ∂noise =
      ∫ z, ∫ Z, ∫ W, ψ (max 0 (y z + gainY y t j Z + gainY y t j W - t)) ∂noise ∂noise ∂γ := by
  have g := gainY_int (t := t) hm hy j
  have hc := convex_cut h t
  have hs := integral_split (F := fun Z => ψ (gainY y t (j+1) Z)) (h.1.measurable.comp (gainY_meas hm (j+1)))
  rw [hs]
  have i : Integrable (fun p : ℝ × Field × Field => ψ (max 0 (y p.1 + gainY y t j p.2.1 + gainY y t j p.2.2 - t)))
      ((γ).prod (noise.prod noise)) := by
    refine lip_int (F := fun u => ψ (max 0 (u - t))) hc.2.1 (X := fun p : ℝ × Field × Field =>
      y p.1 + gainY y t j p.2.1 + gainY y t j p.2.2) ?_
    simpa using tri_int hy g 0
  have e : ∀ p : ℝ × Field × Field, ψ (gainY y t (j+1) (join p)) =
      ψ (max 0 (y p.1 + gainY y t j p.2.1 + gainY y t j p.2.2 - t)) := fun p => by
    simp only [gainY, join_root, join_false, join_true]
    congr 2; ring
  simp only [e]
  rw [integral_prod _ i]
  refine integral_congr_ae ?_
  filter_upwards [i.prod_right_ae] with z hz
  exact integral_prod _ hz

/-- The best total gain when a cut of [l,r) into parts with a and b observations pays E l r a b. -/
def best (F : ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℕ → ℕ → ℝ) (t : ℝ) : (j : ℕ) → ℝ → ℝ → CT j → ℝ
  | 0, _, _, _ => 0
  | j+1, l, r, (x, z) => max 0 (E l r (tot j x) (tot j z) - t + best F E t j l (cut F l r) x +
      best F E t j (cut F l r) r z)

variable {F q : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℕ → ℕ → ℝ}

theorem best_nonneg (j : ℕ) (l r : ℝ) (x : CT j) : 0 ≤ best F E t j l r x := by
  cases j
  · exact le_rfl
  · exact le_max_left _ _

theorem op_best (h0 : ∀ l r, 0 ≤ q l r ∧ q l r ≤ 1) (j : ℕ) (l r : ℝ) (N : ℕ) (ψ : ℝ → ℝ) :
    op F q (j+1) l r N (fun x => ψ (best F E t (j+1) l r x)) = binMean (q l r) N fun a =>
      op F q j l (cut F l r) a fun x => op F q j (cut F l r) r (N-a) fun z =>
        ψ (max 0 (E l r a (N-a) + best F E t j l (cut F l r) x + best F E t j (cut F l r) r z - t)) := by
  simp only [op]
  congr 1; funext a
  refine op_congr h0 _ _ _ _ fun x hx => op_congr h0 _ _ _ _ fun z hz => ?_
  simp only [best, hx, hz]
  congr 2; ring

/-- **Upper order.** -/
theorem best_le (h0 : ∀ l r, 0 ≤ q l r ∧ q l r ≤ 1) (hm : Measurable y) (hy : Integrable y γ)
    (h : ∀ l r N ψ, Grid.Convex ψ → binMean (q l r) N (fun a => ψ (E l r a (N-a))) ≤ ∫ z, ψ (y z) ∂γ)
    (j : ℕ) (l r : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : Grid.Convex ψ) :
    op F q j l r N (fun x => ψ (best F E t j l r x)) ≤ ∫ Z, ψ (gainY y t j Z) ∂noise := by
  induction j generalizing l r N ψ with
  | zero => simp [op, best, gainY]
  | succ j ih =>
    have g := gainY_int (t := t) hm hy j
    have c0 := convex_cut hψ t
    have c1 := convex_avg c0 g
    have c2 := convex_avg c1 g
    rw [op_best h0, gainY_step hm hy j hψ]
    refine le_trans ?_ (h l r N _ c2)
    refine binMean_mono (h0 l r).1 (h0 l r).2 N fun a ha => ?_
    refine le_trans ?_ (ih l (cut F l r) a (convex_add c1 (E l r a (N-a))))
    refine op_mono h0 _ _ _ _ fun x _ => ?_
    exact ih (cut F l r) r (N-a) (convex_add c0 (E l r a (N-a) + best F E t j l (cut F l r) x))

/-- **Lower order.** The bound needs good counts: G j l r is the set of good counts of [l,r) with j
generations to come. A bad cut may cost any fixed amount 2B, if B bounds the best gains. -/
theorem le_best (h0 : ∀ l r, 0 ≤ q l r ∧ q l r ≤ 1) (hm : Measurable y) (hy : Integrable y γ) {B : ℝ}
    (ht : 0 ≤ t) {J : ℕ} (hB : ∀ j < J, ∀ Z, gainY y t j Z ≤ B) (G : ℕ → ℝ → ℝ → Set ℕ)
    (h : ∀ j < J, ∀ l r, ∀ N ∈ G (j+1) l r, ∀ ψ, Grid.Convex ψ → ∃ e : ℕ → ℝ, (∀ a ≤ N,
      (a ∈ G j l (cut F l r) ∧ N-a ∈ G j (cut F l r) r ∧ e a ≤ E l r a (N-a)) ∨ e a ≤ -(2*B)) ∧
      ∫ z, ψ (y z) ∂γ ≤ binMean (q l r) N fun a => ψ (e a))
    {j : ℕ} (hj : j ≤ J) {l r : ℝ} {N : ℕ} (hN : N ∈ G j l r) {ψ : ℝ → ℝ} (hψ : Grid.Convex ψ) :
    ∫ Z, ψ (gainY y t j Z) ∂noise ≤ op F q j l r N fun x => ψ (best F E t j l r x) := by
  induction j generalizing l r N ψ with
  | zero => simp [op, best, gainY]
  | succ j ih =>
    have g := gainY_int (t := t) hm hy j
    have c0 := convex_cut hψ t
    have c1 := convex_avg c0 g
    have c2 := convex_avg c1 g
    have hj' : j < J := hj
    rw [op_best h0, gainY_step hm hy j hψ]
    obtain ⟨e, he, hle⟩ := h j hj' l r N hN _ c2
    refine hle.trans (binMean_mono (h0 l r).1 (h0 l r).2 N fun a ha => ?_)
    rcases he a ha with ⟨a1, a2, a3⟩ | a1
    · refine (c2.1 a3).trans ((ih hj'.le a1 (convex_add c1 (E l r a (N-a)))).trans ?_)
      refine op_mono h0 _ _ _ _ fun x _ => ?_
      exact ih hj'.le a2 (convex_add c0 (E l r a (N-a) + best F E t j l (cut F l r) x))
    · have : ∫ Z, ∫ W, ψ (max 0 (e a + gainY y t j Z + gainY y t j W - t)) ∂noise ∂noise = ψ 0 := by
        have k (Z W : Field) : ψ (max 0 (e a + gainY y t j Z + gainY y t j W - t)) = ψ 0 := by
          rw [max_eq_left (by linarith [hB j hj' Z, hB j hj' W])]
        simp [k]
      rw [this]
      calc ψ 0 = op F q j l (cut F l r) a fun _ => op F q j (cut F l r) r (N-a) fun _ => ψ 0 := by
            simp only [op_const]
        _ ≤ _ := op_mono h0 _ _ _ _ fun x _ => op_mono h0 _ _ _ _ fun z _ => hψ.1 (le_max_left _ _)

theorem gainY_bound {K : ℝ} (hK : ∀ z, y z ≤ K) (h0 : 0 ≤ K) (ht : 0 ≤ t) (j : ℕ) (Z : Field) :
    gainY y t j Z ≤ (2^j-1)*K := by
  induction j generalizing Z with
  | zero => simp [gainY]
  | succ j ih =>
    have p : (1:ℝ) ≤ 2^(j+1) := one_le_pow₀ one_le_two
    refine max_le (mul_nonneg (by linarith) h0) ?_
    have := ih (child false Z); have := ih (child true Z); have := hK (Z [])
    rw [pow_succ]; linarith

theorem tri_mean {g : Field → ℝ} {y : ℝ → ℝ} (hy : Integrable y γ) (hg : Integrable g noise) :
    ∫ p : ℝ × Field × Field, (y p.1 + (g p.2.1 + g p.2.2)) ∂(γ).prod (noise.prod noise) =
      ∫ z, y z ∂γ + 2*∫ Z, g Z ∂noise := by
  have i1 := hy.comp_fst (noise.prod noise)
  have i2 := (hg.comp_fst noise).comp_snd (γ)
  have i3 := (hg.comp_snd noise).comp_snd (γ)
  refine (integral_add i1 (i2.add i3)).trans ?_
  have e0 : ∫ p : ℝ × Field × Field, (g p.2.1 + g p.2.2) ∂(γ).prod (noise.prod noise) = _ := integral_add i2 i3
  have e1 := integral_fun_fst (μ := γ) (ν := noise.prod noise) y
  have e2 := integral_fun_snd (μ := γ) (ν := noise.prod noise) (fun p => g p.1)
  have e3 := integral_fun_snd (μ := γ) (ν := noise.prod noise) (fun p => g p.2)
  have e4 := integral_fun_fst (μ := noise) (ν := noise) g
  have e5 := integral_fun_snd (μ := noise) (ν := noise) g
  simp only [probReal_univ, one_smul] at e1 e2 e3 e4 e5
  refine (congrArg (_ + ·) e0).trans ?_
  rw [e1, e2, e3, e4, e5]; ring

theorem max_close (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have := abs_max_sub_max_le_max 0 a 0 b
  simpa using this

/-- The mean gain changes by at most 2^j-1 times the mean change of y. -/
theorem gainY_close (hm : Measurable y) (hy : Integrable y γ) (j : ℕ) :
    meanGain t j - (2^j-1) * ∫ z, |z^2 - y z| ∂γ ≤ ∫ Z, gainY y t j Z ∂noise := by
  set d := ∫ z, |z^2 - y z| ∂γ
  have hd : Integrable (fun z => |z^2 - y z|) γ := (sq_int.sub hy).abs
  have hi (j : ℕ) : Integrable (fun Z => |PricedTree.gain t j Z - gainY y t j Z|) noise :=
    ((gain_int t j).sub (gainY_int hm hy j)).abs
  have key : ∫ Z, |PricedTree.gain t j Z - gainY y t j Z| ∂noise ≤ (2^j-1)*d := by
    induction j with
    | zero => simp [gainY, PricedTree.gain]
    | succ j ih =>
      have hs := integral_split (F := fun Z => |PricedTree.gain t (j+1) Z - gainY y t (j+1) Z|)
        ((gain_meas t (j+1)).sub (gainY_meas hm (j+1))).abs
      have k := (hd.comp_fst (noise.prod noise)).add
        ((((hi j).comp_fst noise).comp_snd (γ)).add (((hi j).comp_snd noise).comp_snd (γ)))
      have h1 := integral_mono ((split.integrable_comp (hi (j+1)).1).mpr (hi (j+1))) k fun p => by
        simp only [Function.comp, PricedTree.gain, gainY, join_root, join_false, join_true, Pi.add_apply]
        refine (max_close _ _).trans ?_
        have a := abs_add_le (p.1^2 - y p.1) ((PricedTree.gain t j p.2.1 - gainY y t j p.2.1) +
          (PricedTree.gain t j p.2.2 - gainY y t j p.2.2))
        have b := abs_add_le (PricedTree.gain t j p.2.1 - gainY y t j p.2.1)
          (PricedTree.gain t j p.2.2 - gainY y t j p.2.2)
        refine le_trans (le_of_eq (congrArg abs ?_)) (a.trans (add_le_add le_rfl b))
        ring
      rw [hs]
      refine h1.trans ((tri_mean hd (hi j)).le.trans ?_)
      rw [pow_succ]; change d + _ ≤ _
      linarith
  have a := integral_mono ((gain_int t j).sub (gainY_int hm hy j)) (hi j) fun Z => le_abs_self _
  have b : ∫ Z, (PricedTree.gain t j Z - gainY y t j Z) ∂noise = meanGain t j - ∫ Z, gainY y t j Z ∂noise :=
    integral_sub (gain_int t j) (gainY_int hm hy j)
  have a' := b.symm.le.trans a
  linarith
end OracleCount.OneFraction

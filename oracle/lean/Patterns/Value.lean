module
public import Patterns.Prune
public import HaarRisk.GaussianClock
public import HaarRisk.OraclePerturb
import Mathlib.Tactic

/-! # The least cost over all pattern trees on an interval -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk AlmostSure SharpRisk

variable {ι : Type*} {S : ι → Pattern} {η a b d l r m : ℝ} {f g B C : ℝ → ℝ} {T U : PTree S}

/-- Least cost on the interval from l to r with signal f and noise primitive B. -/
def value (S : ι → Pattern) (f B : ℝ → ℝ) (m l r : ℝ) := ⨅ T : PTree S, cost f B m T l r

theorem cost_noise (f B : ℝ → ℝ) (m : ℝ) (T : PTree S) (h : l < r) :
    (B r-B l)^2/(r-l) ≤ cost f B m T l r := by
  obtain ⟨U,hv,-,hf⟩ := T.embed h
  exact (increment_le_fold B hv).trans_eq (hf _)

theorem cost_nonneg (f B : ℝ → ℝ) (m : ℝ) (T : PTree S) (h : l < r) : 0 ≤ cost f B m T l r :=
  (div_nonneg (sq_nonneg _) (sub_pos.mpr h).le).trans (cost_noise f B m T h)

theorem value_nonneg (S : ι → Pattern) (f B : ℝ → ℝ) (m : ℝ) (h : l < r) :
    0 ≤ value S f B m l r := le_ciInf fun T => cost_nonneg f B m T h

theorem value_le (f B : ℝ → ℝ) (m : ℝ) (T : PTree S) (h : l < r) :
    value S f B m l r ≤ cost f B m T l r :=
  ciInf_le ⟨0,forall_mem_range.mpr fun T => cost_nonneg f B m T h⟩ T

theorem cost_node (f B : ℝ → ℝ) (m : ℝ) (i : ι) (c : Fin (S i).k → PTree S) (l r : ℝ) :
    cost f B m (.node i c) l r =
      ∑ j, cost f B m (c j) ((S i).knot l r j) ((S i).knot l r (j+1)) := rfl

theorem value_cut (f B : ℝ → ℝ) (m : ℝ) (i : ι) (h : l < r) :
    value S f B m l r ≤
      ∑ j : Fin (S i).k, value S f B m ((S i).knot l r j) ((S i).knot l r (j+1)) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hk : 0 < ((S i).k:ℝ) := Nat.cast_pos.mpr (S i).kpos
  choose c hc using fun j : Fin (S i).k => exists_lt_of_ciInf_lt
    (show value S f B m ((S i).knot l r j) ((S i).knot l r (j+1)) < _ from
      lt_add_of_pos_right _ (div_pos hε hk))
  refine (value_le f B m (.node i c) h).trans ?_
  rw [cost_node]
  refine ((Finset.sum_le_sum fun j _ => (hc j).le).trans_eq ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hk.ne']

/-- Commit to the cuts of T and optimize inside its bins. -/
theorem value_graft (f B : ℝ → ℝ) (m : ℝ) (T : PTree S) (h : l < r) :
    value S f B m l r ≤ T.fold (value S f B m) l r := by
  induction T generalizing l r with
  | leaf => exact le_rfl
  | node i c ih =>
    exact (value_cut f B m i h).trans (Finset.sum_le_sum fun j _ => ih j ((S i).knot_lt h j))

theorem value_pre (f B : ℝ → ℝ) (m : ℝ) (hp : T.Pre U) (h : l < r) :
    T.fold (value S f B m) l r ≤ cost f B m U l r := by
  induction hp generalizing l r with
  | leaf T => exact value_le f B m T h
  | node i _ ih => exact Finset.sum_le_sum fun j _ => ih j ((S i).knot_lt h j)

/-- More forced cuts cost more. -/
theorem value_mono (f B : ℝ → ℝ) (m : ℝ) (hp : T.Pre U) (h : l < r) :
    T.fold (value S f B m) l r ≤ U.fold (value S f B m) l r := by
  induction hp generalizing l r with
  | leaf T => exact value_graft f B m T h
  | node i _ ih => exact Finset.sum_le_sum fun j _ => ih j ((S i).knot_lt h j)

/-! ### Pathwise comparison of two noise primitives -/

theorem Fine.approx [Finite ι] (h : Fine S η) (hD : SobolevSignal f g) (B : ℝ → ℝ) (m : ℝ)
    (hd : 0 < d) (hw : η*d ≤ 1) : ∃ U : PTree S, U.Wide (η*d) 0 1 ∧
      cost f B m U 0 1 ≤ value S f B m 0 1 + treeEnergy g m d 0 1 := by
  obtain ⟨U,hU,hu⟩ := Set.exists_min_image {T : PTree S | T.Wide (η*d) 0 1}
    (fun T => cost f B m T 0 1) (wide_finite S (mul_pos h.pos hd) zero_lt_one)
    ⟨.leaf,PTree.leaf_wide.mpr (by simpa using hw)⟩
  refine ⟨U,hU,sub_le_iff_le_add.mp (le_ciInf fun T => sub_le_iff_le_add.mpr ?_)⟩
  exact (hu _ (h.cutoff_wide hd.le T (by simpa using hw))).trans
    (cutoff_cost hD B m d T zero_lt_one)

theorem value_perturb [Finite ι] (h : Fine S η) (hD : SobolevSignal f g) (m : ℝ)
    (hd : 0 < d) (hw : η*d ≤ 1) {ε : ℝ} (he : ∀ x ∈ Icc (0:ℝ) 1, |B x-C x| ≤ ε) :
    |√(value S f B m 0 1) - √(value S f C m 0 1)| ≤ 2*ε/(η*d) + √(treeEnergy g m d 0 1) := by
  have one (P Q : ℝ → ℝ) (hh : ∀ x ∈ Icc (0:ℝ) 1, |P x-Q x| ≤ ε) :
      √(value S f P m 0 1) - √(value S f Q m 0 1) ≤ 2*ε/(η*d) + √(treeEnergy g m d 0 1) := by
    obtain ⟨U,hU,hu⟩ := h.approx hD Q m hd hw
    obtain ⟨V,hv,hb,hf⟩ := U.embed zero_lt_one
    have hp := (abs_le.mp (tree_perturb f m hv (mul_pos h.pos hd) (hb ▸ hU) hh)).2
    rw [hf,hf] at hp
    have h1 := Real.sqrt_le_sqrt (value_le f P m U zero_lt_one)
    have h2 := (Real.sqrt_le_sqrt hu).trans (root_add_le _ _)
    unfold cost at h1 h2
    linarith
  exact abs_sub_le_iff.mpr ⟨one B C he,one C B fun x hx => by rw [abs_sub_comm]; exact he x hx⟩

/-- A drift with square-integrable derivative moves the root of the value by at most its norm. -/
theorem value_shift (S : ι → Pattern) (f B : ℝ → ℝ) (m z : ℝ) {v : ℝ → ℝ} (hv : Continuous v) :
    |√(value S f (fun x => B x + z * prim v x) m 0 1) - √(value S f B m 0 1)| ≤
      |z| * √(∫ x in (0:ℝ)..1, v x ^ 2) := by
  let E := fun l r : ℝ => z^2 * ∫ x in l..r, v x ^ 2
  have hsq : Continuous (fun x => v x ^ 2) := hv.pow 2
  have hadd (l t r : ℝ) : E l t + E t r = E l r := by
    unfold E
    rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals
      (hsq.intervalIntegrable l t) (hsq.intervalIntegrable t r)]
  have tree (T : PTree S) : |√(cost f (fun x => B x + z * prim v x) m T 0 1) -
      √(cost f B m T 0 1)| ≤ |z| * √(∫ x in (0:ℝ)..1, v x ^ 2) := by
    obtain ⟨V,hV,hb,hf⟩ := T.embed zero_lt_one
    unfold cost
    rw [← hf,← hf]
    refine (tree_energy_perturb (B := fun x => B x + z * prim v x) (C := B)
      f m hV E hadd ?_).trans ?_
    · rintro ⟨l,r⟩ he
      have hw : l < r := (hV.bins_free.proper _ he).2.1
      have h := int_sq_split hw (hv.intervalIntegrable l r) (hsq.intervalIntegrable l r)
      have ha : (∫ x in l..r, v x)^2/(r-l) ≤ ∫ x in l..r, v x ^ 2 :=
        h.symm ▸ le_add_of_nonneg_right
          (intervalIntegral.integral_nonneg_of_forall hw.le fun _ => sq_nonneg _)
      dsimp only [E]
      rw [show B r + z * prim v r - (B l + z * prim v l) - (B r - B l) =
        z * (prim v r - prim v l) by ring, prim_sub hv, mul_pow,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    · unfold E
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  set K := |z| * √(∫ x in (0:ℝ)..1, v x ^ 2)
  have one (P Q : ℝ → ℝ) (hh : ∀ T : PTree S, √(cost f P m T 0 1) - √(cost f Q m T 0 1) ≤ K) :
      √(value S f P m 0 1) - √(value S f Q m 0 1) ≤ K := by
    rw [sub_le_comm]
    by_cases ht : √(value S f P m 0 1) - K ≤ 0
    · exact ht.trans (Real.sqrt_nonneg _)
    have hb : (√(value S f P m 0 1) - K)^2 ≤ value S f Q m 0 1 := by
      refine le_ciInf fun T => ?_
      have hw := Real.sqrt_le_sqrt (value_le f P m T zero_lt_one)
      exact (pow_le_pow_left₀ (not_le.mp ht).le
        (show √(value S f P m 0 1) - K ≤ √(cost f Q m T 0 1) by linarith [hh T]) 2).trans_eq
          (Real.sq_sqrt (cost_nonneg f Q m T zero_lt_one))
    exact (Real.sqrt_sq (not_le.mp ht).le).symm.le.trans (Real.sqrt_le_sqrt hb)
  exact abs_sub_le_iff.mpr ⟨one _ B fun T => (abs_sub_le_iff.mp (tree T)).1,
    one B _ fun T => (abs_sub_le_iff.mp (tree T)).2⟩

/-! ### Measurability -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ}

theorem cost_measurable (f : ℝ → ℝ) (m l r : ℝ) (hx : ∀ t, Measurable (X t)) (T : PTree S) :
    Measurable fun ω => cost f (fun t => X t ω) m T l r := by
  induction T generalizing l r with
  | leaf =>
    simp only [cost,PTree.fold,treeCost]
    exact measurable_const.add ((((hx r).sub (hx l)).pow_const 2).div_const _)
  | node i c ih =>
    simp only [cost,PTree.fold]
    exact Finset.measurable_fun_sum _ fun j _ => ih j _ _

theorem value_measurable [Finite ι] (S : ι → Pattern) (f : ℝ → ℝ) (m l r : ℝ)
    (hx : ∀ t, Measurable (X t)) : Measurable fun ω => value S f (fun t => X t ω) m l r :=
  Measurable.iInf fun T => cost_measurable f m l r hx T

theorem value_integrable [Finite ι] [IsFiniteMeasure μ] (S : ι → Pattern) (f : ℝ → ℝ) (m : ℝ)
    (h : l < r) (hx : ∀ t, Measurable (X t)) (hi : Integrable (fun ω => (X r ω-X l ω)^2) μ) :
    Integrable (fun ω => value S f (fun t => X t ω) m l r) μ := by
  refine ((integrable_const (m^2 * bias f l r)).add (hi.div_const (r-l))).mono'
    (value_measurable S f m l r hx).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (value_nonneg _ _ _ _ h)]
  exact value_le f (fun t => X t ω) m .leaf h

end OracleCount.Patterns

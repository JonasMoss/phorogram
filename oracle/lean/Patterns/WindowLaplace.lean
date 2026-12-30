module
public import Patterns.WindowScale
import Mathlib.Tactic

/-! # An exponential lower tail from recursive splitting

See oracle/notes/split-patterns.md, section 7.1. A small exponential
moment on one band of lengths propagates to every larger length.
Taking a sum over the possible root splits costs the size of the
menu. Each split contributes at least two independent factors.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open scoped NNReal Topology

variable {ι : Type} [Fintype ι] {S : ι → Pattern} {l r L A θ c : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure μ]

def tilt (θ L A l r z : ℝ) := exp (θ*L*(A*(r-l)-z))

def weight (S : ι → Pattern) (θ L A l r : ℝ) (w : ℝ → ℝ) :=
  tilt θ L A l r (localOpt S L l r w)

def product (S : ι → Pattern) (θ L A l r : ℝ) (i : ι) (w : ℝ → ℝ) :=
  ∏ j : Fin (S i).k, weight S θ L A ((S i).knot l r j) ((S i).knot l r (j+1)) w

theorem tilt_anti (hθ : 0 < θ) (hL : 0 < L) : Antitone (tilt θ L A l r) := by
  intro x y h
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h) (by positivity))

theorem weight_le (S : ι → Pattern) (hθ : 0 < θ) (hL : 0 < L)
    (hlr : l < r) (A : ℝ) (w : ℝ → ℝ) :
    weight S θ L A l r w ≤ tilt θ L A l r (L^2*(r-l)^3/12) +
      ∑ i, product S θ L A l r i w := by
  let Z := tilt θ L A l r (L^2*(r-l)^3/12) + ∑ i, product S θ L A l r i w
  have hn (i) : 0 ≤ product S θ L A l r i w :=
    Finset.prod_nonneg fun _ _ => (exp_pos _).le
  have hz : 0 < Z := add_pos_of_pos_of_nonneg (exp_pos _) (Finset.sum_nonneg fun i _ => hn i)
  have each (t : PTree S) : tilt θ L A l r (t.fold (bill L w) l r) ≤ Z := by
    cases t with
    | leaf =>
      refine (tilt_anti hθ hL ?_).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hn i))
      rw [PTree.fold,bill,abs_of_pos (sub_pos.mpr hlr)]
      have := sub_pos.mpr hlr
      exact le_add_of_nonneg_right (by positivity)
    | node i f =>
      refine le_trans (b := product S θ L A l r i w) ?_ (le_add_of_nonneg_of_le
        (exp_pos _).le (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)))
      have hsum := (S i).telescope (fun x => x) l r
      simp only [product,weight,tilt,← Real.exp_sum,← Finset.mul_sum,
        Finset.sum_sub_distrib,hsum,PTree.fold]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub le_rfl (Finset.sum_le_sum fun j _ => local_le hL (f j))) (by positivity))
  apply (le_log_iff_exp_le hz).mp
  rw [← le_div_iff₀' (mul_pos hθ hL),sub_le_comm]
  apply le_ciInf
  intro t
  rw [sub_le_comm,le_div_iff₀' (mul_pos hθ hL)]
  exact (le_log_iff_exp_le hz).mpr (each t)

omit [IsProbabilityMeasure μ] in
theorem local_ae (S : ι → Pattern) (hB : IsPreBrownianReal B μ)
    (L l r : ℝ) : AEMeasurable (fun ω => localOpt S L l r (path B ω)) μ := by
  let : Countable (PTree S) := trees_countable
  apply AEMeasurable.iInf
  intro t
  induction t generalizing l r with
  | leaf =>
    exact aemeasurable_const.add ((((hB.aemeasurable r.toNNReal).sub
      (hB.aemeasurable l.toNNReal)).pow_const 2).div_const _ |>.div_const _)
  | node i f ih =>
    simp only [PTree.fold]
    exact Finset.aemeasurable_fun_sum _ fun j _ => ih j _ _

omit [IsProbabilityMeasure μ] in
theorem weight_ae (S : ι → Pattern) (hB : IsPreBrownianReal B μ)
    (θ L A l r : ℝ) : AEMeasurable (fun ω => weight S θ L A l r (path B ω)) μ :=
  (measurable_const.mul (measurable_const.sub measurable_id)).exp.comp_aemeasurable
    (local_ae S hB L l r)

theorem weight_int (S : ι → Pattern) (hB : IsPreBrownianReal B μ)
    (hθ : 0 < θ) (hL : 0 < L) (A l r : ℝ) :
    Integrable (fun ω => weight S θ L A l r (path B ω)) μ := by
  apply (integrable_const (tilt θ L A l r 0)).mono'
    (weight_ae S hB θ L A l r).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_of_nonneg (show 0 ≤ weight S θ L A l r (path B ω) from (exp_pos _).le)]
  exact tilt_anti hθ hL (local_nonneg hL)

theorem product_int (S : ι → Pattern) (hB : IsPreBrownianReal B μ)
    (hθ : 0 < θ) (hL : 0 < L) (A l r : ℝ) (i : ι) :
    Integrable (fun ω => product S θ L A l r i (path B ω)) μ := by
  let Z := fun j : Fin (S i).k => tilt θ L A ((S i).knot l r j) ((S i).knot l r (j+1)) 0
  apply (integrable_const (∏ j, Z j)).mono'
  · exact (Finset.aemeasurable_fun_prod (Finset.univ : Finset (Fin (S i).k)) fun j _ =>
      weight_ae S hB θ L A ((S i).knot l r j) ((S i).knot l r (j+1))).aestronglyMeasurable
  filter_upwards with ω
  have hn : 0 ≤ product S θ L A l r i (path B ω) := Finset.prod_nonneg fun _ _ => (exp_pos _).le
  rw [Real.norm_of_nonneg hn]
  unfold product
  apply Finset.prod_le_prod₀
  · exact fun _ _ => (exp_pos _).le
  · exact fun _ _ => tilt_anti hθ hL (local_nonneg hL)

def moment (S : ι → Pattern) (B : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) (θ L A l r : ℝ) :=
  ∫ ω, weight S θ L A l r (path B ω) ∂μ

theorem product_mean (S : ι → Pattern) (hB : IsPreBrownianReal B μ)
    (θ L A : ℝ) (hlr : l < r) (i : ι) :
    (∫ ω, product S θ L A l r i (path B ω) ∂μ) =
      ∏ j : Fin (S i).k, moment S B μ θ L A ((S i).knot l r j) ((S i).knot l r (j+1)) := by
  let a := fun j : Fin (S i).k => (S i).knot l r j
  let b := fun j : Fin (S i).k => (S i).knot l r (j+1)
  have hi := optima_indep S L hB (a := a) (b := b) ((S i).knot_lt hlr)
    (fun _ _ h => (S i).knot_mono hlr.le h)
  have hi' := hi.comp (fun j => tilt θ L A (a j) (b j))
    (fun _ => by unfold tilt; fun_prop)
  exact hi'.integral_fun_prod_eq_prod_integral fun j =>
    (weight_ae S hB θ L A (a j) (b j)).aestronglyMeasurable

theorem contraction_step (hB : IsPreBrownianReal B μ)
    (hθ : 0 < θ) (hL : 0 < L) (hlr : l < r)
    (hc : 0 < c) (hc' : c ≤ 1) (hk : (Fintype.card ι : ℝ)*c ≤ 1/2)
    (stop : tilt θ L A l r (L^2*(r-l)^3/12) ≤ c/2)
    (step : ∀ i (j : Fin (S i).k),
      moment S B μ θ L A ((S i).knot l r j) ((S i).knot l r (j+1)) ≤ c) :
    moment S B μ θ L A l r ≤ c := by
  let z := tilt θ L A l r (L^2*(r-l)^3/12)
  have hi := product_int S hB hθ hL A l r
  have h := integral_mono (weight_int S hB hθ hL A l r)
    ((integrable_const z).add (integrable_finsetSum Finset.univ fun i _ => hi i))
    fun ω => weight_le S hθ hL hlr A (path B ω)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const z) (integrable_finsetSum _ fun i _ => hi i),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)] at h
  have hb (i) : (∫ ω, product S θ L A l r i (path B ω) ∂μ) ≤ c^2 := by
    rw [product_mean S hB θ L A hlr]
    refine (Finset.prod_le_prod₀ (g := fun _ : Fin (S i).k => c) ?_ (fun j _ => step i j)).trans ?_
    · exact fun _ _ => integral_nonneg fun _ => (exp_pos _).le
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_of_le_one hc.le hc' (S i).two
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  refine h.trans ((add_le_add stop hh).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hk hc.le]

/-- It is enough to start on one band [η M, M]. The induction counts
steps of size η M in physical length. -/
theorem propagate {η M : ℝ} {P : ℝ → ℝ}
    (hB : IsPreBrownianReal B μ) (hθ : 0 < θ) (hL : 0 < L)
    (hc : 0 < c) (hc' : c ≤ 1) (hk : (Fintype.card ι : ℝ)*c ≤ 1/2)
    (hm : 0 < M) (hη : 0 < η) (hf : ∀ i j, η ≤ (S i).p j)
    (hp : ∀ i j x, P (x + log ((S i).p j)) = P x)
    (base : ∀ x y, 0 ≤ x → x < y → η*M ≤ L*(y-x) → L*(y-x) ≤ M →
      moment S B μ θ L (P (log (L*(y-x)))) x y ≤ c)
    (stop : ∀ x y, x < y → M ≤ L*(y-x) →
      tilt θ L (P (log (L*(y-x)))) x y (L^2*(y-x)^3/12) ≤ c/2)
    (hl : 0 ≤ l) (hlr : l < r) (hd : η*M ≤ L*(r-l)) :
    moment S B μ θ L (P (log (L*(r-l)))) l r ≤ c := by
  obtain ⟨n,hn⟩ := exists_nat_gt (L*(r-l)/(η*M))
  replace hn := (div_lt_iff₀ (mul_pos hη hm)).mp hn
  induction n generalizing l r with
  | zero => simp only [Nat.cast_zero,zero_mul] at hn; linarith [mul_pos hη hm]
  | succ n ih =>
    rcases le_or_gt (L*(r-l)) M with h|h
    · exact base l r hl hlr hd h
    apply contraction_step hB hθ hL hlr hc hc' hk (stop l r hlr h.le)
    intro i j
    let x := (S i).knot l r j
    let y := (S i).knot l r (j+1)
    have eq : L*(y-x) = L*(r-l)*(S i).p j := by
      unfold x y
      rw [Pattern.knot_diff]
      ring
    have per : P (log (L*(y-x))) = P (log (L*(r-l))) := by
      rw [eq,log_mul (mul_pos hL (sub_pos.mpr hlr)).ne' ((S i).pos j).ne',hp]
    rw [← per]
    apply ih (hl.trans ((S i).le_knot hlr.le _)) ((S i).knot_lt hlr j)
    · rw [eq,mul_comm η]
      exact mul_le_mul h.le (hf i j) hη.le (hm.trans h).le
    · obtain ⟨k,_,hkj⟩ := (S i).other j
      push_cast at hn
      rw [eq]
      have hh : η*M ≤ L*(r-l) * (1-(S i).p j) := by
        rw [mul_comm η]
        exact mul_le_mul h.le (by linarith [hf i k]) hη.le (hm.trans h).le
      linarith

#print axioms propagate

end OracleCount.Patterns.Window

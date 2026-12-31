import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Pruning a binary tree of pure noise at a price per cut

Every node of the infinite binary tree carries an independent standard normal variable Z. A cut
at the node v gains Z(v)² and costs the price t. `gain t j` is the largest total gain of a pruned
tree with cuts at depths less than j. See section 3 of oracle/note/priced-trees.tex. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OracleCount.PricedTree

/-- One number at every node. A node is the list of left and right turns from the root. -/
abbrev Field := List Bool → ℝ

/-- Independent standard normal variables. -/
def noise : Measure Field := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure noise := by unfold noise; infer_instance

/-- The field seen from the left or right child of the root. -/
def child (b : Bool) (Z : Field) : Field := fun v => Z (b :: v)

@[fun_prop] theorem child_meas (b : Bool) : Measurable (child b) :=
  Measurable.of_eval fun v => measurable_pi_apply (b :: v)

/-- The best total gain with cuts at depths less than j. Stopping at the root gives 0. -/
def gain (t : ℝ) : ℕ → Field → ℝ
  | 0, _ => 0
  | j+1, Z => max 0 (Z [] ^ 2 - t + gain t j (child false Z) + gain t j (child true Z))

/-- A pruned tree: a finite set of cut nodes that contains all ancestors of its members. -/
def Pruned (A : Finset (List Bool)) : Prop := ∀ v ∈ A, ∀ u, u <+: v → u ∈ A

def total (t : ℝ) (Z : Field) (A : Finset (List Bool)) : ℝ := ∑ v ∈ A, (Z v ^ 2 - t)

/-- The nodes of A below one child of the root. -/
def below (b : Bool) (A : Finset (List Bool)) : Finset (List Bool) :=
  A.preimage (List.cons b) (List.cons_injective.injOn)

theorem mem_below {b : Bool} {A : Finset (List Bool)} {v : List Bool} :
    v ∈ below b A ↔ b :: v ∈ A := Finset.mem_preimage

theorem prod_split {M : Type*} [CommMonoid M] (A : Finset (List Bool)) (g : List Bool → M) :
    ∏ v ∈ A, g v = (if [] ∈ A then g [] else 1) *
      ((∏ v ∈ below false A, g (false :: v)) * ∏ v ∈ below true A, g (true :: v)) := by
  let g0 : List Bool → M := fun v => if v = [] then g [] else 1
  let gb (b : Bool) : List Bool → M := fun v => if v.head? = some b then g v else 1
  have h (v) : g v = g0 v * (gb false v * gb true v) := by
    rcases v with _ | ⟨b, v⟩
    · simp [g0, gb]
    · cases b <;> simp [g0, gb]
  have hb (b) : ∏ v ∈ A, gb b v = ∏ v ∈ below b A, g (b :: v) := by
    unfold below
    rw [← Finset.prod_preimage (List.cons b) A List.cons_injective.injOn (gb b)]
    · exact Finset.prod_congr rfl fun v _ => by simp [gb]
    · intro v _ hv
      rcases v with _ | ⟨c, v⟩
      · simp [gb]
      · have : c ≠ b := fun h => hv ⟨v, by rw [h]⟩
        simp [gb, this]
  calc _ = ∏ v ∈ A, g0 v * (gb false v * gb true v) := Finset.prod_congr rfl fun v _ => h v
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hb, hb]
      congr 1
      simp [g0, Finset.prod_ite_eq']

theorem sum_split (A : Finset (List Bool)) (g : List Bool → ℝ) :
    ∑ v ∈ A, g v = (if [] ∈ A then g [] else 0) +
      ((∑ v ∈ below false A, g (false :: v)) + ∑ v ∈ below true A, g (true :: v)) :=
  prod_split (M := Multiplicative ℝ) A g

theorem gain_nonneg (t : ℝ) (j : ℕ) (Z : Field) : 0 ≤ gain t j Z := by
  cases j
  · exact le_rfl
  · exact le_max_left _ _

/-- `gain t j` is the maximum over all pruned trees with cuts at depths less than j. -/
theorem gain_greatest (t : ℝ) (j : ℕ) (Z : Field) :
    IsGreatest {x | ∃ A, Pruned A ∧ (∀ v ∈ A, v.length < j) ∧ x = total t Z A} (gain t j Z) := by
  classical
  induction j generalizing Z with
  | zero =>
    refine ⟨⟨∅, by simp [Pruned], by simp, by simp [total, gain]⟩, ?_⟩
    rintro x ⟨A, _, hA, rfl⟩
    have : A = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => absurd (hA v hv) (by omega)
    simp [this, total, gain]
  | succ j ih =>
    constructor
    · rcases le_total (Z [] ^ 2 - t + gain t j (child false Z) + gain t j (child true Z)) 0 with h | h
      · exact ⟨∅, by simp [Pruned], by simp, by rw [gain, max_eq_left h]; simp [total]⟩
      · obtain ⟨A, a1, a2, a3⟩ := (ih (child false Z)).1
        obtain ⟨B, b1, b2, b3⟩ := (ih (child true Z)).1
        let C : Finset (List Bool) := insert [] (A.image (List.cons false) ∪ B.image (List.cons true))
        have c0 : below false C = A := by ext v; simp [mem_below, C]
        have c1 : below true C = B := by ext v; simp [mem_below, C]
        have hC : ∀ b v, b :: v ∈ C ↔ v ∈ below b C := fun b v => mem_below.symm
        refine ⟨C, ?_, ?_, ?_⟩
        · intro v hv u hu
          rcases u with _ | ⟨c, u⟩
          · simp [C]
          rcases v with _ | ⟨b, v⟩
          · simp at hu
          rw [List.cons_prefix_cons] at hu
          obtain ⟨rfl, hu⟩ := hu
          rw [hC] at hv ⊢
          cases c
          · rw [c0] at hv ⊢; exact a1 v hv u hu
          · rw [c1] at hv ⊢; exact b1 v hv u hu
        · intro v hv
          rcases v with _ | ⟨b, v⟩
          · simp
          rw [hC] at hv
          rw [List.length_cons]
          cases b
          · rw [c0] at hv; have := a2 v hv; omega
          · rw [c1] at hv; have := b2 v hv; omega
        · rw [gain, max_eq_right h, a3, b3, total, total, total, sum_split C, c0, c1,
            ite_eq_left (show [] ∈ C by simp [C])]
          simp only [child]; ring
    · rintro x ⟨A, h1, h2, rfl⟩
      by_cases h0 : [] ∈ A
      · have hb (b) : total t (child b Z) (below b A) ≤ gain t j (child b Z) := by
          refine (ih (child b Z)).2 ⟨below b A, ?_, ?_, rfl⟩
          · intro v hv u hu
            exact mem_below.mpr (h1 _ (mem_below.mp hv) _ (List.cons_prefix_cons.mpr ⟨rfl, hu⟩))
          · intro v hv
            have := h2 _ (mem_below.mp hv)
            rw [List.length_cons] at this; omega
        rw [total, sum_split, ite_eq_left h0, gain]
        refine le_max_of_le_right ?_
        have := hb false; have := hb true
        unfold total child at *
        linarith
      · have : A = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => h0 (h1 v hv _ (List.nil_prefix))
        rw [this, total, Finset.sum_empty]
        exact gain_nonneg _ _ _

/-- Put a root and two fields together. -/
def join (p : ℝ × Field × Field) : Field
  | [] => p.1
  | false :: v => p.2.1 v
  | true :: v => p.2.2 v

theorem join_meas : Measurable join := Measurable.of_eval fun v => by
  rcases v with _ | ⟨b, v⟩
  · exact measurable_fst
  · cases b
    · exact (measurable_pi_apply v).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply v).comp (measurable_snd.comp measurable_snd)

@[simp] theorem join_root (p) : join p [] = p.1 := rfl
@[simp] theorem join_false (p) : child false (join p) = p.2.1 := rfl
@[simp] theorem join_true (p) : child true (join p) = p.2.2 := rfl

/-- The root and the two subtrees are independent, and each subtree has the law of the whole. -/
theorem split : MeasurePreserving join ((gaussianReal 0 1).prod (noise.prod noise)) noise := by
  refine ⟨join_meas, ?_⟩
  unfold noise
  refine Measure.eq_infinitePi _ fun s u hu => ?_
  classical
  rw [Measure.map_apply join_meas (MeasurableSet.pi s.countable_toSet hu), prod_split s]
  have e : join ⁻¹' Set.pi s u = (if [] ∈ s then u [] else univ) ×ˢ
      (Set.pi (below false s) (fun v => u (false :: v)) ×ˢ
        Set.pi (below true s) (fun v => u (true :: v))) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, mem_below]
    constructor
    · intro h
      refine ⟨?_, fun v hv => h _ hv, fun v hv => h _ hv⟩
      split_ifs with h0
      · exact h _ h0
      · trivial
    · rintro ⟨h0, h1, h2⟩ v hv
      rcases v with _ | ⟨b, v⟩
      · rwa [ite_eq_left hv] at h0
      · cases b
        exacts [h1 v hv, h2 v hv]
  rw [e, Measure.prod_prod, Measure.prod_prod,
    Measure.infinitePi_pi _ fun v hv => hu _ (mem_below.mp hv),
    Measure.infinitePi_pi _ fun v hv => hu _ (mem_below.mp hv)]
  congr 1
  split_ifs <;> simp

theorem integral_split {F : Field → ℝ} (hF : Measurable F) :
    ∫ Z, F Z ∂noise = ∫ p, F (join p) ∂(gaussianReal 0 1).prod (noise.prod noise) := by
  have h := integral_map (μ := (gaussianReal 0 1).prod (noise.prod noise)) join_meas.aemeasurable
    hF.aestronglyMeasurable
  rwa [split.map_eq] at h

@[fun_prop] theorem gain_meas (t : ℝ) (j : ℕ) : Measurable (gain t j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    change Measurable fun Z : Field =>
      max 0 (Z [] ^ 2 - t + gain t j (child false Z) + gain t j (child true Z))
    fun_prop

theorem sq_int : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).integrable_sq

theorem sq_mean : ∫ x : ℝ, x^2 ∂gaussianReal 0 1 = 1 := by
  have := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at this
  simpa using this

theorem pair_int {g : Field → ℝ} (hg : Integrable g noise) (a : ℝ) :
    Integrable (fun p : ℝ × Field × Field => p.1^2 - a + g p.2.1 + g p.2.2)
      ((gaussianReal 0 1).prod (noise.prod noise)) :=
  ((((sq_int.comp_fst _).sub (integrable_const a))).add ((hg.comp_fst noise).comp_snd _)).add
    ((hg.comp_snd noise).comp_snd _)

theorem pair_mean {g : Field → ℝ} (hg : Integrable g noise) (a : ℝ) :
    ∫ p : ℝ × Field × Field, p.1^2 - a + g p.2.1 + g p.2.2
      ∂(gaussianReal 0 1).prod (noise.prod noise) = 1 - a + 2 * ∫ Z, g Z ∂noise := by
  have i1 := sq_int.comp_fst (noise.prod noise)
  have i2 := (hg.comp_fst noise).comp_snd (gaussianReal 0 1)
  have i3 := (hg.comp_snd noise).comp_snd (gaussianReal 0 1)
  have i0 := i1.sub (integrable_const a)
  have h1 := (integral_add (i0.add i2) i3).trans (congrArg (· + _) ((integral_add i0 i2).trans
    (congrArg (· + _) (integral_sub i1 (integrable_const a)))))
  refine h1.trans ?_
  have e1 := integral_fun_fst (μ := gaussianReal 0 1) (ν := noise.prod noise) (fun x : ℝ => x^2)
  have e2 := integral_fun_snd (μ := gaussianReal 0 1) (ν := noise.prod noise) (fun p => g p.1)
  have e3 := integral_fun_snd (μ := gaussianReal 0 1) (ν := noise.prod noise) (fun p => g p.2)
  have e4 := integral_fun_fst (μ := noise) (ν := noise) g
  have e5 := integral_fun_snd (μ := noise) (ν := noise) g
  simp only [probReal_univ, one_smul] at e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5, sq_mean]
  simp; ring

theorem gain_int (t : ℝ) (j : ℕ) : Integrable (gain t j) noise := by
  induction j with
  | zero => exact integrable_const _
  | succ j ih =>
    rw [← split.integrable_comp (gain_meas t (j+1)).aestronglyMeasurable]
    refine ((integrable_const (0:ℝ)).sup (pair_int ih t)).congr (ae_of_all _ fun p => ?_)
    rfl

/-- The expected best gain with cuts at depths less than j. -/
def meanGain (t : ℝ) (j : ℕ) : ℝ := ∫ Z, gain t j Z ∂noise

theorem mean_nonneg (t : ℝ) (j : ℕ) : 0 ≤ meanGain t j := integral_nonneg (gain_nonneg t j)

theorem mean_step (t : ℝ) (j : ℕ) : 1 - t + 2 * meanGain t j ≤ meanGain t (j+1) := by
  have h := integral_mono (pair_int (gain_int t j) t)
    ((split.integrable_comp (gain_meas t (j+1)).aestronglyMeasurable).mpr (gain_int t (j+1)))
    fun p => le_max_right 0 _
  rw [pair_mean (gain_int t j)] at h
  exact h.trans_eq (integral_split (gain_meas t (j+1))).symm

/-- A higher price gives a smaller gain, and the gain changes by at most 2^j per unit of price. -/
theorem gain_price {s t : ℝ} (h : s ≤ t) (j : ℕ) (Z : Field) :
    gain t j Z ≤ gain s j Z ∧ gain s j Z ≤ gain t j Z + (2^j-1) * (t-s) := by
  induction j generalizing Z with
  | zero => simp [gain]
  | succ j ih =>
    have a := ih (child false Z)
    have b := ih (child true Z)
    have c : (1:ℝ) ≤ 2^(j+1) := one_le_pow₀ one_le_two
    have d : 0 ≤ t - s := sub_nonneg.mpr h
    constructor
    · exact max_le_max le_rfl (by linarith [a.1, b.1])
    · have e : 0 ≤ ((2:ℝ)^(j+1)-1)*(t-s) := mul_nonneg (sub_nonneg.mpr c) d
      refine max_le (add_nonneg (gain_nonneg _ _ _) e) ?_
      have g : Z [] ^ 2 - t + gain t j (child false Z) + gain t j (child true Z) ≤ gain t (j+1) Z :=
        le_max_right _ _
      have k : ((2:ℝ)^(j+1)-1)*(t-s) = (t-s) + 2*((2^j-1)*(t-s)) := by ring
      linarith [a.2, b.2]

theorem mean_price {s t : ℝ} (h : s ≤ t) (j : ℕ) :
    meanGain t j ≤ meanGain s j ∧ meanGain s j ≤ meanGain t j + (2^j-1)*(t-s) := by
  refine ⟨integral_mono (gain_int t j) (gain_int s j) fun Z => (gain_price h j Z).1, ?_⟩
  have := integral_mono (gain_int s j) ((gain_int t j).add (integrable_const ((2^j-1)*(t-s))))
    fun Z => (gain_price h j Z).2
  refine this.trans_eq ((integral_add (gain_int t j) (integrable_const _)).trans ?_)
  simp [meanGain]

/-- The expected gain stays bounded when the depth grows. -/
def Bounded (t : ℝ) : Prop := BddAbove (range (meanGain t))

/-- The gain is bounded in the mean only if it is at most t - 1 at every depth. -/
theorem bounded_iff (t : ℝ) : Bounded t ↔ ∀ j, meanGain t j ≤ t - 1 := by
  refine ⟨fun ⟨M, hM⟩ j => ?_, fun h => ⟨t-1, by rintro _ ⟨j, rfl⟩; exact h j⟩⟩
  by_contra! hj
  have grow (k : ℕ) : t - 1 + 2^k * (meanGain t j - (t-1)) ≤ meanGain t (j+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := mean_step t (j+k)
      rw [← add_assoc, pow_succ]; linarith
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_gt_atTop
    ((M-(t-1))/(meanGain t j - (t-1))) |>.exists
  rw [div_lt_iff₀ (by linarith)] at hk
  linarith [grow k, hM ⟨j+k, rfl⟩]

theorem Bounded.mono {s t : ℝ} (h : Bounded s) (hst : s ≤ t) : Bounded t := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, by rintro _ ⟨j, rfl⟩; exact (mean_price hst j).1.trans (hM ⟨j, rfl⟩)⟩

/-- The critical price: the least price with bounded expected gain. -/
def critical : ℝ := sInf {t | Bounded t}

/-- A price bounds the expected gain exactly when it is at least the critical price. -/
theorem bounded_critical (hne : ∃ t, Bounded t) (t : ℝ) : Bounded t ↔ critical ≤ t := by
  have hb : BddBelow {t | Bounded t} :=
    ⟨1, fun t ht => by linarith [(bounded_iff t).mp ht 0, mean_nonneg t 0]⟩
  refine ⟨fun h => csInf_le hb h, fun h => (bounded_iff t).mpr fun j => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : (0:ℝ) < 2^j := by positivity
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt (show {t | Bounded t}.Nonempty from hne)
    (show critical < t + ε/2^j by linarith [div_pos hε hc])
  rcases le_total s t with h' | h'
  · linarith [(bounded_iff t).mp (Bounded.mono hs h') j]
  · have a := (mean_price h' j).2
    have b := (bounded_iff s).mp hs j
    have e : 2^j*(s-t) ≤ ε := by
      have := mul_le_mul_of_nonneg_left (show s - t ≤ ε/2^j by linarith) hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith

end OracleCount.PricedTree

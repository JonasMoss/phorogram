module

public import SharpCount.LocalFit
import Mathlib.Tactic

/-! # Rank gaps on a subinterval

On a sample with regular blocks, the knot ranks in [a₀,c₀] have nearly the renewal frequency of
each gap. Errors are charged to blocks on which the fitted curve moves, to blocks with a knot, and
to at most four blocks at the ends. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
variable {n b k : ℕ} {z : Fin n → ℝ} {B : ℝ → ℝ} {S : Finset ℤ} {y : ℤ → ℝ} {a₀ c₀ : ℝ}

/-- One block without movement inside the fitted range. -/
theorem LocalFit.quiet_block (h : LocalFit z B S y a₀ c₀) {η s : ℝ}
    (hg : GoodCounts z b k η s) (hk : 1 ≤ k)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hs : 2 ≤ s) (hb : 7 ≤ b) {j : ℕ} (hj : j < n / b)
    (hja : a₀ ≤ j * b) (hjc : (j * b : ℝ) + b ≤ c₀) (hq : ¬ Moves B b j) :
    |(setGaps k (S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b)) : ℝ) - borelMass k *
      (S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b)).card| ≤
      η * (S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b)).card + 10 * s := by
  have hb0 : (0 : ℝ) < b := by positivity
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast hb
  set d : ℝ := 1 / b
  have hd : 0 < d := by positivity
  have hd6 : 6 * d < 1 := by
    rw [mul_one_div, div_lt_one hb0]; linarith
  set z₀ : ℝ := j * b
  unfold Moves at hq
  push Not at hq
  -- the lattice level just below the value at the left end
  let c : ℝ := B z₀
  let r₀ : ℤ := ⌊c⌋
  let p : ℕ := ⌊Int.fract c * b⌋₊
  have hf0 := Int.fract_nonneg c
  have hf1 := Int.fract_lt_one c
  have hp : p < b := by
    rw [Nat.floor_lt (by positivity)]
    nlinarith
  have hp₁ : (p : ℝ) / b ≤ Int.fract c := by
    rw [div_le_iff₀ hb0]; exact Nat.floor_le (by positivity)
  have hp₂ : Int.fract c - d ≤ (p : ℝ) / b := by
    have := (Nat.lt_floor_add_one (Int.fract c * b)).le
    rw [le_div_iff₀ hb0, sub_mul, one_div_mul_cancel hb0.ne']
    simp only [p]; linarith
  have hc : (r₀ : ℝ) + Int.fract c = c := Int.floor_add_fract c
  have hlev : ∀ t ∈ Ioc z₀ (z₀ + b), |B t - t - (r₀ + (p : ℝ) / b - z₀)| ≤ 2 * d := by
    intro t ht
    have := abs_le.mp (hq t ⟨ht.1.le, ht.2⟩ z₀ ⟨le_rfl, by linarith⟩)
    rw [abs_le]
    change -d ≤ B t - t - (c - z₀) ∧ B t - t - (c - z₀) ≤ d at this
    constructor <;> linarith [this.1, this.2]
  have hcmp := h.block_compare (φ := (p : ℝ) / b) ⟨by positivity, hp₁.trans_lt hf1⟩ hd hd6 hja
    hjc hlev
  have hclose := hg.close j hj p hp
  have hdev := hits_deviation (r₀ := r₀) hη (by linarith) hk (hg.dev j hj p hp)
  set A := S.filter fun r => y r ∈ Ioc z₀ (z₀ + b)
  set H := hits z b z₀ ((p : ℝ) / b) r₀
  have hD : ((symmDiff A H).card : ℝ) ≤ s + 2 := by
    have : ((symmDiff A H).card : ℝ) ≤ (closeObs z b z₀ (p / b) (3 * d)).card + 2 := by
      exact_mod_cast hcmp
    linarith
  have hgap : |(setGaps k A : ℝ) - setGaps k H| ≤ 2 * (symmDiff A H).card := by
    exact_mod_cast setGaps_dist (k := k) A H
  have hcard₁ : (A.card : ℝ) ≤ H.card + (symmDiff A H).card := by
    have : A ⊆ H ∪ symmDiff A H := fun a ha => by
      by_cases h' : a ∈ H
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, h'⟩))
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hcard₂ : (H.card : ℝ) ≤ A.card + (symmDiff A H).card := by
    have : H ⊆ A ∪ symmDiff A H := fun a ha => by
      by_cases h' : a ∈ A
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨ha, h'⟩))
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hp0 := borelMass_nonneg k
  have hp1 : borelMass k ≤ 1 :=
    (Finset.single_le_sum (f := borelMass) (fun j _ => borelMass_nonneg j)
      (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans (borel_partial_le k)
  have g := abs_le.mp hgap
  have e := abs_le.mp hdev
  have hD0 : (0 : ℝ) ≤ (symmDiff A H).card := by positivity
  have m₁ := mul_le_mul_of_nonneg_left hcard₁ hp0
  have m₂ := mul_le_mul_of_nonneg_left hcard₂ hp0
  have m₃ := mul_le_mul_of_nonneg_left hcard₂ hη
  have m₄ := mul_le_mul_of_nonneg_right hp1 hD0
  have m₅ := mul_le_mul_of_nonneg_right hη1 hD0
  rw [abs_le]
  constructor <;> linarith [g.1, g.2, e.1, e.2]

open Classical in
/-- **Deviation of the rank gaps for one fit.** -/
theorem LocalFit.rank_deviation (h : LocalFit z B S y a₀ c₀) (ha0 : 0 ≤ a₀) (hcn : c₀ ≤ n)
    {η s : ℝ} (hg : GoodCounts z b k η s) (hk : 1 ≤ k)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hs : 2 ≤ s) (hb : 7 ≤ b) :
    |(setGaps k S : ℝ) - borelMass k * S.card| ≤ η * S.card + (9 * b + 8) +
      (3 * b + 2) * ((Finset.range (n / b)).filter (Moves B b)).card +
      11 * s * ((Finset.range (n / b)).filter
        fun j => ¬ Moves B b j ∧ Holds S y b j).card := by
  have hb0 : (0 : ℝ) < b := by positivity
  let φ : ℤ → ℕ := fun r => ⌈y r / b⌉₊
  let J := n / b
  have hφ : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → φ a ≤ φ c := fun a ha c hc hac =>
    Nat.ceil_mono (div_le_div_of_nonneg_right (h.order ha hc hac) hb0.le)
  have hJn : (n : ℝ) < (J + 1) * b := by
    have := Nat.lt_div_mul_add (a := n) (b := b) (by omega)
    have : n < (J + 1) * b := by simp only [J]; linarith
    exact_mod_cast this
  have hφJ : ∀ r ∈ S, φ r < J + 2 := by
    intro r hr
    have : y r / b ≤ (J + 1 : ℕ) := by
      rw [div_le_iff₀ hb0]; push_cast; linarith [(h.range r hr).2]
    exact Nat.lt_succ_of_le (Nat.ceil_le.mpr this)
  have hfull : S.filter (φ · < J + 2) = S := Finset.filter_true_of_mem hφJ
  have hcl := setGaps_classes (k := k) S φ hφ (J + 2)
  rw [hfull] at hcl
  let A : ℕ → Finset ℤ := fun q => S.filter (φ · = q)
  have hA0 : A 0 ⊆ {0} := by
    intro r hr
    obtain ⟨hrS, hr0⟩ := Finset.mem_filter.mp hr
    have hy0 : y r = 0 := by
      have h₁ : y r / b ≤ 0 := Nat.ceil_eq_zero.mp hr0
      have h₂ := ha0.trans (h.range r hrS).1
      rw [div_le_iff₀ hb0, zero_mul] at h₁
      linarith
    have hz : countLe z 0 = 0 := by
      unfold countLe
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ => (hg.pos i).not_ge
    have h₁ := h.lower r hrS
    have h₂ := h.upper r hrS
    rw [hy0] at h₁ h₂
    rw [hz] at h₂
    rw [Finset.mem_singleton]; omega
  have hAj (j : ℕ) : A (j + 1) = S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b) := by
    ext r
    simp only [A, φ, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel, lt_div_iff₀ hb0, div_le_iff₀ hb0, mem_Ioc]
    push_cast
    rw [add_mul, one_mul]
  have hsum : (S.card : ℝ) = ∑ q ∈ Finset.range (J + 2), ((A q).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := φ) (s := S) (t := Finset.range (J + 2))
      (fun r hr => by simpa using hφJ r hr)
    exact_mod_cast this
  have hmassj (j : ℕ) (hj : j ≤ J) : ((A (j + 1)).card : ℝ) ≤ 3 * b + 1 := by
    rw [hAj]
    have h₁ : ((S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b)).card : ℝ) ≤
      (obsIn z (j * b) (j * b + b)).card + 1 := by exact_mod_cast h.block_card _ _
    linarith [hg.mass j hj]
  -- total charge of one class
  obtain ⟨cost, hcost⟩ : ∃ cost : ℕ → ℝ, cost = fun q =>
    |(setGaps k (A q) : ℝ) - borelMass k * (A q).card| + if (A q).Nonempty then 1 else 0 :=
    ⟨_, rfl⟩
  have h0 : cost 0 ≤ 2 := by
    have h₁ := trivial_deviation hk (A 0)
    have h₂ : ((A 0).card : ℝ) ≤ 1 := by exact_mod_cast Finset.card_le_card hA0
    simp only [hcost]
    split_ifs <;> linarith
  have hbig (j : ℕ) (hj : j ≤ J) : cost (j + 1) ≤ 3 * b + 2 := by
    have h₁ := trivial_deviation hk (A (j + 1))
    simp only [hcost]
    split_ifs <;> linarith [hmassj j hj]
  let edge (e : ℝ) (j : ℕ) : Prop := e ∈ Ioc (j * b : ℝ) (j * b + b)
  have hedge (e : ℝ) : (((Finset.range J).filter (edge e)).card : ℝ) ≤ 1 := by
    have : ((Finset.range J).filter (edge e)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      have h₁ := (Finset.mem_filter.mp hi).2
      have h₂ := (Finset.mem_filter.mp hj).2
      have key {i j : ℕ} (h₁ : edge e i) (h₂ : edge e j) : i ≤ j := by
        have h₃ : (i : ℝ) * b < (j + 1) * b := by linarith [h₁.1, h₂.2]
        have h₄ : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h₃ hb0.le
        exact Nat.lt_succ_iff.mp (by exact_mod_cast h₄)
      exact le_antisymm (key h₁ h₂) (key h₂ h₁)
    exact_mod_cast this
  have hone (j : ℕ) (hj : j < J) : cost (j + 1) ≤ η * (A (j + 1)).card +
      (3 * b + 2) * (if Moves B b j then 1 else 0) +
      11 * s * (if ¬ Moves B b j ∧ Holds S y b j then 1 else 0) +
      ((3 * b + 2) * (if edge a₀ j then 1 else 0) +
        (3 * b + 2) * (if edge c₀ j then 1 else 0)) := by
    have hc : (0 : ℝ) ≤ η * (A (j + 1)).card := by positivity
    have i₁ : (0 : ℝ) ≤ if edge a₀ j then 1 else 0 := by split_ifs <;> norm_num
    have i₂ : (0 : ℝ) ≤ if edge c₀ j then 1 else 0 := by split_ifs <;> norm_num
    have i₃ : (0 : ℝ) ≤ if Moves B b j then 1 else 0 := by split_ifs <;> norm_num
    have i₄ : (0 : ℝ) ≤ if ¬ Moves B b j ∧ Holds S y b j then 1 else 0 := by
      split_ifs <;> norm_num
    have j₁ := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * b + 2) i₁
    have j₂ := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * b + 2) i₂
    have j₃ := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * b + 2) i₃
    have j₄ := mul_nonneg (by positivity : (0 : ℝ) ≤ 11 * s) i₄
    have hj' := hbig j hj.le
    by_cases hh : Holds S y b j
    swap
    · have : A (j + 1) = ∅ := by
        rw [hAj, Finset.filter_eq_empty_iff]
        exact fun r hr hy => hh ⟨r, hr, hy⟩
      have h₀ : cost (j + 1) = 0 := by simp [hcost, this, setGaps_empty]
      linarith
    by_cases he : edge a₀ j
    · rw [ite_eq_left he] at *; linarith
    by_cases he' : edge c₀ j
    · rw [ite_eq_left he'] at *; linarith
    by_cases hm : Moves B b j
    · rw [ite_eq_left hm] at *; linarith
    obtain ⟨r, hr, hy⟩ := hh
    have hin := h.range r hr
    have hja : a₀ ≤ j * b := by
      by_contra! h'; exact he ⟨h', hin.1.trans hy.2⟩
    have hjc : (j * b : ℝ) + b ≤ c₀ := by
      by_contra! h'; exact he' ⟨hy.1.trans_le hin.2, h'.le⟩
    have hq := h.quiet_block hg hk hη hη1 hs hb hj hja hjc hm
    rw [← hAj] at hq
    rw [ite_eq_left (⟨hm, r, hr, hy⟩ : ¬ Moves B b j ∧ Holds S y b j)]
    have h₁ : cost (j + 1) ≤ η * (A (j + 1)).card + 10 * s + 1 := by
      simp only [hcost]
      split_ifs <;> linarith
    linarith
  have htotal : |(setGaps k S : ℝ) - borelMass k * S.card| ≤
      ∑ q ∈ Finset.range (J + 2), cost q := by
    have h₁ : (∑ q ∈ Finset.range (J + 2), (setGaps k (A q) : ℝ)) ≤ setGaps k S := by
      exact_mod_cast hcl.1
    have h₂ : (setGaps k S : ℝ) ≤ ∑ q ∈ Finset.range (J + 2), (setGaps k (A q) : ℝ) +
        ∑ q ∈ Finset.range (J + 2), if (A q).Nonempty then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]; exact_mod_cast hcl.2
    have h₃ := Finset.abs_sum_le_sum_abs
      (fun q => (setGaps k (A q) : ℝ) - borelMass k * (A q).card) (Finset.range (J + 2))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hsum] at h₃
    simp only [hcost]
    rw [Finset.sum_add_distrib]
    have h₄ : (0 : ℝ) ≤ ∑ q ∈ Finset.range (J + 2), if (A q).Nonempty then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num
    have := abs_le.mp h₃
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  refine htotal.trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h₁ := Finset.sum_le_sum fun j (hj : j ∈ Finset.range J) => hone j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.sum_boole, Finset.sum_boole] at h₁
  have h₂ : ∑ j ∈ Finset.range J, ((A (j + 1)).card : ℝ) ≤ S.card := by
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ']
    have : (0 : ℝ) ≤ (A 0).card := by positivity
    have : (0 : ℝ) ≤ (A (J + 1)).card := by positivity
    linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ hη
  have h₄ := hbig J le_rfl
  have h₅ := mul_le_mul_of_nonneg_left (hedge a₀) (by positivity : (0 : ℝ) ≤ 3 * b + 2)
  have h₆ := mul_le_mul_of_nonneg_left (hedge c₀) (by positivity : (0 : ℝ) ≤ 3 * b + 2)
  linarith

end OracleCount.SharpCount

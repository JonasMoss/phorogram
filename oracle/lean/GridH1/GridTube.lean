module

public import GridH1.OccupationTree

/-! Charge separated grid sites to equal lengths of probability time.
The grid intervals and the dyadic leaves spend separate energy budgets. -/
open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {n N : ℕ} {w : Batch} {v : ℝ → ℝ} {H E δ : ℝ} {S : Finset ℕ} {s : ℕ → ℝ}

structure SeparatedTimes (S : Finset ℕ) (s : ℕ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  start : ∀ i ∈ S, 0 ≤ s i
  stop : ∀ i ∈ S, s i + δ ≤ 1
  gap : ∀ i ∈ S, ∀ j ∈ S, i < j → s i + δ ≤ s j

theorem before_inc (w : Batch) : Monotone (before w) := by
  intro a b h
  unfold before
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> first | norm_num1; done | linarith

private theorem counts_le (h : SeparatedTimes S s δ) (w : Batch) :
    ∑ i ∈ S, (before w (s i+δ) - before w (s i)) ≤ (w.1:ℝ) := by
  unfold before
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_) (by simp)
  intro j _
  by_cases a : ∃ i ∈ S, s i ≤ w.2 j ∧ w.2 j < s i + δ
  · obtain ⟨i,hi,lo,up⟩ := a
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [up,not_lt.mpr lo]
    intro k hk ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have b := (h.gap k hk i hi lt).trans lo
      simp [not_lt.mpr b,not_lt.mpr (show s k ≤ w.2 j by linarith [h.pos])]
    · have b := up.trans_le (h.gap i hi k hk gt)
      simp [b,show w.2 j < s k+δ by linarith [h.pos]]
  push Not at a
  refine le_trans (Finset.sum_nonpos fun i hi => ?_) zero_le_one
  split_ifs <;> first | norm_num1; done | exact (not_lt.mpr (a i hi (by linarith)) (by assumption)).elim

private theorem in_tube {a x : ℝ} (hh : 1 ≤ H) (mesh : (n:ℝ)*δ ≤ H)
    (hit : |before w a - n*a - √(n:ℝ)*v a| ≤ H)
    (cnt : before w (a+δ) - before w a ≤ H) (en : HasEnergyOn v a (a+δ) 1)
    (hx : x ∈ Ioc a (a+δ)) :
    |before w x - n*x - √(n:ℝ)*v x| ≤ 3*H := by
  have osc : |√(n:ℝ)*(v x-v a)| ≤ H := by
    have e := en.increment le_rfl hx.1 hx.2
    rw [abs_le]
    refine abs_le_of_sq_le_sq' ?_ (by linarith)
    rw [mul_pow,sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_left (show (v x-v a)^2 ≤ δ by linarith [hx.2])
      (Nat.cast_nonneg n)).trans (mesh.trans (by nlinarith))
  have a1 := before_inc w hx.1.le
  have a2 := before_inc w hx.2
  have a3 := mul_le_mul_of_nonneg_left hx.1.le (Nat.cast_nonneg n)
  have a4 := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n)
  rw [abs_le] at hit osc ⊢
  constructor <;> linarith

theorem SeparatedTimes.retain_budget (h : SeparatedTimes S s δ) (sz : w.1 = n)
    (hh : 1 ≤ H) (mesh : (n:ℝ)*δ ≤ H) (hv : HasEnergyOn v 0 1 E)
    (hit : ∀ i ∈ S, |before w (s i) - n*s i - √(n:ℝ)*v (s i)| ≤ H)
    {L : ℝ} (budget : (n:ℝ)/H ≤ L ∨ (0 ≤ L ∧ ∀ i ∈ S, before w (s i+δ) - before w (s i) ≤ H)) :
    ∃ R ⊆ S, (S.card:ℝ) ≤ R.card + E + L ∧
      ∀ i ∈ R, ∀ x ∈ Ioc (s i) (s i+δ), |before w x - n*x - √(n:ℝ)*v x| ≤ 3*H := by
  let c i := before w (s i+δ) - before w (s i)
  let U := S.filter fun i => c i ≤ H
  let B := S.filter fun i => ¬ c i ≤ H
  have bc : (B.card:ℝ) ≤ L := by
    rcases budget with hl|⟨hl,ok⟩
    case inr =>
      have eq : B = ∅ := Finset.filter_false_of_mem fun i hi hn => hn (ok i hi)
      simpa [eq] using hl
    refine le_trans ?_ hl
    rw [le_div_iff₀ (by linarith : 0 < H)]
    have t := counts_le h w
    rw [sz] at t
    calc
      _ = ∑ _i ∈ B, H := by simp
      _ ≤ ∑ i ∈ B, c i := Finset.sum_le_sum fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ S, c i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => sub_nonneg.mpr (before_inc w (by linarith [h.pos]))
      _ ≤ _ := t
  let p i := HasEnergyOn v (s i) (s i+δ) 1
  let F := U.filter fun i => ¬ p i
  have sub : F ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have d : DisjointIntervals 0 1 (fun i : F => s i) (fun i : F => s i+δ) := by
    refine ⟨fun i => h.start _ (sub i.prop),fun i => lt_add_of_pos_right _ h.pos,
      fun i => h.stop _ (sub i.prop),?_⟩
    intro i j ne
    rcases lt_or_gt_of_ne (Subtype.val_injective.ne ne) with a|a
    · exact Or.inl (h.gap _ (sub i.prop) _ (sub j.prop) a)
    · exact Or.inr (h.gap _ (sub j.prop) _ (sub i.prop) a)
  have ef := hv.failing_card d (fun i => (Finset.mem_filter.mp i.prop).2)
  rw [Fintype.card_coe] at ef
  refine ⟨U.filter p,(Finset.filter_subset _ _).trans (Finset.filter_subset _ _),?_,?_⟩
  · have e1 : U.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
    have e2 : (U.filter p).card + F.card = U.card := Finset.card_filter_add_card_filter_not _
    rw [← e1,← e2]
    push_cast
    linarith
  intro i hi x hx
  obtain ⟨hu,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hu
  exact in_tube hh mesh (hit i hs) hc he hx

/-- Discard at most E intervals for energy and n/H for excess counts. -/
theorem SeparatedTimes.retain (h : SeparatedTimes S s δ) (sz : w.1 = n)
    (hh : 1 ≤ H) (mesh : (n:ℝ)*δ ≤ H) (hv : HasEnergyOn v 0 1 E)
    (hit : ∀ i ∈ S, |before w (s i) - n*s i - √(n:ℝ)*v (s i)| ≤ H) :
    ∃ R ⊆ S, (S.card:ℝ) ≤ R.card + E + n/H ∧
      ∀ i ∈ R, ∀ x ∈ Ioc (s i) (s i+δ), |before w x - n*x - √(n:ℝ)*v x| ≤ 3*H := by
  exact h.retain_budget sz hh mesh hv hit (Or.inl le_rfl)

theorem SeparatedTimes.volume_budget (h : SeparatedTimes S s δ) (sz : w.1 = n)
    (hh : 1 ≤ H) (mesh : (n:ℝ)*δ ≤ H) (hv : HasEnergyOn v 0 1 E)
    (hit : ∀ i ∈ S, |before w (s i) - n*s i - √(n:ℝ)*v (s i)| ≤ H)
    {W : Finset ℕ} (valid : ∀ l ∈ W, l < 2^N)
    (cover : ∀ i ∈ S, ∀ x ∈ Ioc (s i) (s i+δ), cellOf N x ∈ W)
    {L : ℝ} (budget : (n:ℝ)/H ≤ L ∨ (0 ≤ L ∧ ∀ i ∈ S, before w (s i+δ) - before w (s i) ≤ H)) :
    (S.card:ℝ)*δ ≤ (∑ l ∈ W, tubeTime n w v (3*H) (left N l) (width N)) + (E+L)*δ := by
  obtain ⟨R,sub,card,tube⟩ := h.retain_budget sz hh mesh hv hit budget
  let I i := Ioc (s i) (s i+δ)
  let J l := Ioc (left N l) (left N l+width N) ∩
    {x | |before w x - n*x - √(n:ℝ)*v x| ≤ 3*H}
  have dis : (↑R : Set ℕ).PairwiseDisjoint I := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x xi xj
    rcases lt_or_gt_of_ne ne with a|a
    · exact (not_lt.mpr (xi.2.trans (h.gap i (sub hi) j (sub hj) a))) xj.1
    · exact (not_lt.mpr (xj.2.trans (h.gap j (sub hj) i (sub hi) a))) xi.1
  have bound : (⋃ i ∈ R, I i) ⊆ ⋃ l ∈ W, J l := by
    refine iUnion₂_subset fun i hi x hx => mem_iUnion₂.mpr
      ⟨cellOf N x,cover i (sub hi) x hx,?_,tube i hi x hx⟩
    rw [show left N (cellOf N x)+width N = right N (cellOf N x) by
      linarith [right_sub_left N (cellOf N x)]]
    exact cellOf_mem ((h.start i (sub hi)).trans_lt hx.1)
  have fin : (⋃ l ∈ W, J l) ⊆ Ioc (0:ℝ) 1 := by
    refine iUnion₂_subset fun l hl x hx => ⟨(left_nonneg N l).trans_lt hx.1.1,?_⟩
    exact hx.1.2.trans (by linarith [right_sub_left N l,right_le (valid l hl)])
  have total : (R.card:ℝ)*δ ≤ ∑ l ∈ W, tubeTime n w v (3*H) (left N l) (width N) := by
    refine le_trans ?_ ((measureReal_mono bound ((measure_mono fin).trans_lt
      measure_Ioc_lt_top).ne).trans (measureReal_biUnion_finset_le W J))
    rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ioc)
      (fun _ _ => measure_Ioc_lt_top.ne)]
    simp [I,Real.volume_real_Ioc_of_le (le_add_of_nonneg_right h.pos.le)]
  refine (mul_le_mul_of_nonneg_right card h.pos.le).trans ?_
  rw [show ((R.card:ℝ)+E+L)*δ = R.card*δ + (E+L)*δ by ring]
  exact add_le_add_left total _

/-- The short intervals may straddle leaf boundaries. Charge the entire
volume of each failed leaf once, even when it meets many short intervals. -/
theorem SeparatedTimes.volume_bound (h : SeparatedTimes S s δ) (sz : w.1 = n)
    (hh : 1 ≤ H) (mesh : (n:ℝ)*δ ≤ H) (hv : HasEnergyOn v 0 1 E)
    (hit : ∀ i ∈ S, |before w (s i) - n*s i - √(n:ℝ)*v (s i)| ≤ H)
    {W : Finset ℕ} (valid : ∀ l ∈ W, l < 2^N)
    (cover : ∀ i ∈ S, ∀ x ∈ Ioc (s i) (s i+δ), cellOf N x ∈ W) :
    ∃ A ⊆ W, (∀ l ∈ A, HasEnergyOn v (left N l) (right N l) 1) ∧
      (S.card:ℝ)*δ ≤ (∑ l ∈ A, tubeTime n w v (3*H) (left N l) (width N)) +
        E*width N + (E+n/H)*δ := by
  have total := h.volume_budget sz hh mesh hv hit valid cover (Or.inl le_rfl)
  let p l := HasEnergyOn v (left N l) (right N l) 1
  let A := W.filter p
  let F := W.filter fun l => ¬p l
  have ef := hv.failing_card (level_intervals F (fun l hl => valid l (Finset.mem_filter.mp hl).1))
    (fun i => (Finset.mem_filter.mp i.prop).2)
  rw [Fintype.card_coe] at ef
  refine ⟨A,Finset.filter_subset _ _,fun l hl => (Finset.mem_filter.mp hl).2,?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not W p] at total
  have bad : ∑ l ∈ F, tubeTime n w v (3*H) (left N l) (width N) ≤ E*width N := by
    refine (Finset.sum_le_card_nsmul _ _ (width N) (fun _ _ => tubeTime_le (width_pos N).le)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ef (width_pos N).le
  exact total.trans (add_le_add_left (add_le_add le_rfl bad) _)

end OracleCount.GridH1

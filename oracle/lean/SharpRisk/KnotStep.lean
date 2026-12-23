module

public import SharpRisk.GridRisk

/-! # Partitions with knots in an arbitrary fine set

The set S of allowed knots may be any subset of the line that leaves no gap longer than d in [0,1].
It may depend on the sample. The nodes of a fixed mesh are moved down to S. The bounds here hold for
all such sets at once, since the count errors are bounded over whole windows of length d. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f g : ℝ → ℝ} {n N m : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {d ε : ℝ}

/-- S contains 0 and 1, and every closed interval of length d in [0,1] meets S. -/
structure FineKnots (S : Set ℝ) (d : ℝ) : Prop where
  zero : (0:ℝ) ∈ S
  one : (1:ℝ) ∈ S
  meets : ∀ z, d ≤ z → z ≤ 1 → (S ∩ Icc (z-d) z).Nonempty

/-- The smallest loss at this sample over the partitions with knots in S. -/
def knotLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) : ℝ :=
  ⨅ C : {C : Bins // PartitionOn (· ∈ S) C}, histLoss f X C.val

theorem knotLoss_le (f : ℝ → ℝ) (X : Fin n → ℝ) {C : Bins} (h : PartitionOn (· ∈ S) C) :
    knotLoss f X S ≤ histLoss f X C :=
  ciInf_le (f := fun C : {C : Bins // PartitionOn (· ∈ S) C} => histLoss f X C.val)
    ⟨0, by rintro _ ⟨C, rfl⟩; exact histLoss_nonneg _ _ _⟩ ⟨C, h⟩

theorem FineKnots.unit (h : FineKnots S d) : PartitionOn (· ∈ S) {(0,1)} := by
  have hs := Patch.singleton (allowed := (· ∈ S)) zero_lt_one h.zero h.one
  exact ⟨hs.proper, hs.knots, hs.sep, hs.covers⟩

theorem FineKnots.oracle_le (h : FineKnots S d) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    oracleLoss f X ≤ knotLoss f X S := by
  have : Nonempty {C : Bins // PartitionOn (· ∈ S) C} := ⟨⟨_, h.unit⟩⟩
  exact le_ciInf fun C => oracleLoss_le f X C.2.free

/-- A choice of an allowed knot just below each point, which fixes 0 and 1. -/
theorem FineKnots.exists_down (h : FineKnots S d) (hd : 0 ≤ d) : ∃ ρ : ℝ → ℝ, ρ 0 = 0 ∧ ρ 1 = 1 ∧
    ∀ z ∈ Icc (0:ℝ) 1, ρ z ∈ S ∧ 0 ≤ ρ z ∧ ρ z ≤ z ∧ z - ρ z ≤ d := by
  have hex (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ∃ s, s ∈ S ∧ 0 ≤ s ∧ s ≤ z ∧ z - s ≤ d := by
    rcases le_total d z with h1 | h1
    · obtain ⟨s, hs, h2, h3⟩ := h.meets z h1 hz.2
      exact ⟨s, hs, by linarith, h3, by linarith⟩
    · exact ⟨0, h.zero, le_rfl, hz.1, by linarith⟩
  choose! σ hσ using hex
  refine ⟨fun z => if z = 1 then 1 else σ z, ?_, by simp, fun z hz => ?_⟩
  · have := hσ 0 ⟨le_rfl, zero_le_one⟩
    simp only [zero_ne_one, ite_false]
    linarith [this.2.1, this.2.2.1]
  · by_cases h1 : z = 1
    · subst h1; simp [h.one, hd]
    · simpa only [h1, ite_false] using hσ z hz

/-! ### Chains -/

/-- The scaled loss of the moved cells i, …, j-1 of block J in one bin. -/
def moveCost (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (ρ : ℝ → ℝ) (N m J i j : ℕ) : ℝ :=
  n * binLossOf f X (ρ (node N m J i)) (ρ (node N m J j))

variable {ρ : ℝ → ℝ}

/-- Different nodes stay different. -/
theorem move_node (hρ : ∀ z ∈ Icc (0:ℝ) 1, ρ z ∈ S ∧ 0 ≤ ρ z ∧ ρ z ≤ z ∧ z - ρ z ≤ d)
    (hN : 0 < N) (hm : 0 < m) (hd : d < 1/((N:ℝ)*m)) {J : ℕ} (hJ : J < N) {i j : ℕ} (h : i < j)
    (hj : j ≤ m) : ρ (node N m J i) < ρ (node N m J j) := by
  have h1 := (hρ _ ⟨node_nonneg N m J i, node_le_one hJ hm (h.le.trans hj)⟩).2.2.1
  have h2 := (hρ _ ⟨node_nonneg N m J j, node_le_one hJ hm hj⟩).2.2.2
  have h0 : (0:ℝ) < (N:ℝ)*m := by exact_mod_cast Nat.mul_pos hN hm
  have h3 : (1:ℝ) ≤ (j:ℝ)-i := by
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith
  have h4 : 1/((N:ℝ)*m) ≤ ((j:ℝ)-i)/((N:ℝ)*m) := div_le_div_of_nonneg_right h3 h0.le
  linarith [node_sub N m J i j]

/-- The moved optimal chain is a partition with knots in S. -/
theorem move_patch (f : ℝ → ℝ) (X : Fin n → ℝ)
    (hρ : ∀ z ∈ Icc (0:ℝ) 1, ρ z ∈ S ∧ 0 ≤ ρ z ∧ ρ z ≤ z ∧ z - ρ z ≤ d)
    (hN : 0 < N) (hm : 0 < m) (hd : d < 1/((N:ℝ)*m)) {J : ℕ} (hJ : J < N) (j : ℕ) (hj : j ≤ m) :
    ∃ C, Patch (· ∈ S) (ρ (node N m J 0)) (ρ (node N m J j)) C ∧
      n * lossOf f X C = opt (moveCost f X ρ N m J) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨∅, by constructor <;> simp, by simp [lossOf, opt_zero]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq (moveCost f X ρ N m J) hj0
      obtain ⟨C, hC, hl⟩ := ih i hi (hi.le.trans hj)
      have hmem (i : ℕ) (hi : i ≤ m) : ρ (node N m J i) ∈ S :=
        (hρ _ ⟨node_nonneg N m J i, node_le_one hJ hm hi⟩).1
      have hlt := move_node hρ hN hm hd hJ hi hj
      have hs := Patch.singleton (allowed := (· ∈ S)) hlt (hmem i (hi.le.trans hj)) (hmem j hj)
      have h0 : ρ (node N m J 0) ≤ ρ (node N m J i) := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact le_rfl
        · exact (move_node hρ hN hm hd hJ h (hi.le.trans hj)).le
      refine ⟨_, hC.append hs h0 hlt.le, ?_⟩
      rw [hC.lossOf_append hs, mul_add, hl, he, lossOf, Finset.sum_singleton, moveCost]

theorem move_blocks (f : ℝ → ℝ) (X : Fin n → ℝ) (h0 : ρ 0 = 0)
    (hρ : ∀ z ∈ Icc (0:ℝ) 1, ρ z ∈ S ∧ 0 ≤ ρ z ∧ ρ z ≤ z ∧ z - ρ z ≤ d)
    (hN : 0 < N) (hm : 0 < m) (hd : d < 1/((N:ℝ)*m)) (J : ℕ) (hJ : J ≤ N) :
    ∃ C, Patch (· ∈ S) 0 (ρ ((J:ℝ)/N)) C ∧
      n * lossOf f X C = ∑ i ∈ Finset.range J, opt (moveCost f X ρ N m i) m := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  induction J with
  | zero => exact ⟨∅, by simp only [Nat.cast_zero, zero_div, h0]; constructor <;> simp,
      by simp [lossOf]⟩
  | succ J ih =>
    obtain ⟨C, hC, hl⟩ := ih (Nat.le_of_succ_le hJ)
    obtain ⟨C', hC', hl'⟩ := move_patch f X hρ hN hm hd hJ m le_rfl
    have h1 := (move_node hρ hN hm hd hJ hm le_rfl).le
    rw [node_first, node_end N J hm] at hC' h1
    have h2 : (J:ℝ)/N ∈ Icc (0:ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hN').mpr ?_⟩
      exact_mod_cast Nat.le_of_succ_le hJ
    refine ⟨C ∪ C', by push_cast; exact hC.append hC' (hρ _ h2).2.1 h1, ?_⟩
    rw [hC.lossOf_append hC', mul_add, hl, hl', Finset.sum_range_succ]

theorem knotLoss_le_blocks (hD : Dens f g) (X : Fin n → ℝ) (h0 : ρ 0 = 0) (h1 : ρ 1 = 1)
    (hρ : ∀ z ∈ Icc (0:ℝ) 1, ρ z ∈ S ∧ 0 ≤ ρ z ∧ ρ z ≤ z ∧ z - ρ z ≤ d)
    (hN : 0 < N) (hm : 0 < m) (hd : d < 1/((N:ℝ)*m)) :
    n * knotLoss f X S ≤ ∑ J ∈ Finset.range N, opt (moveCost f X ρ N m J) m := by
  obtain ⟨C, hC, hl⟩ := move_blocks f X h0 hρ hN hm hd N le_rfl
  rw [div_self (by positivity : (N:ℝ) ≠ 0), h1] at hC
  have hP : PartitionOn (· ∈ S) C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  rw [← hl, ← hP.histLoss_cont X hD.cont]
  exact mul_le_mul_of_nonneg_left (knotLoss_le f X hP) (Nat.cast_nonneg n)

/-- **One block.** W i bounds the squared count error between node i and any knot just below it. -/
theorem move_block (hD : Dens f g) (X : Fin n → ℝ)
    (hρ : ∀ z ∈ Icc (0:ℝ) 1, ρ z ∈ S ∧ 0 ≤ ρ z ∧ ρ z ≤ z ∧ z - ρ z ≤ d)
    (hN : 0 < N) (hm : 0 < m) (hd0 : 0 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hd : d ≤ ε*(1/((N:ℝ)*m))) {J : ℕ} (hJ : J < N) {W : ℕ → ℝ}
    (hW : ∀ i ≤ m, massErr f X (ρ (node N m J i)) (node N m J i) ^ 2 ≤ W i) :
    opt (moveCost f X ρ N m J) m ≤ (1+3*ε) * blockOpt f X N m J +
      m * (2*n*d/N * (∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) +
        8*n*N*m/ε * ∑ i ∈ Finset.range (m+1), W i) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hW0 (i : ℕ) (hi : i ∈ Finset.range (m+1)) : 0 ≤ W i :=
    (sq_nonneg _).trans (hW i (Finset.mem_range_succ_iff.mp hi))
  have hS : 0 ≤ ∑ i ∈ Finset.range (m+1), W i := Finset.sum_nonneg hW0
  have hle : ((J:ℝ)-1)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
  have hI : 0 ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hle fun _ => sq_nonneg _
  have hD0 : 0 < 1/((N:ℝ)*m) := by positivity
  have hdN : d ≤ 1/N := by
    refine hd.trans ((mul_le_of_le_one_left hD0.le (by linarith)).trans ?_)
    exact one_div_le_one_div_of_le hN' (by nlinarith)
  refine opt_affine (by positivity) fun i j hij hj => ?_
  have hmem (i : ℕ) (hi : i ≤ m) :
      massErr f X (ρ (node N m J i)) (node N m J i) ^ 2 ≤ ∑ i ∈ Finset.range (m+1), W i :=
    (hW i hi).trans (Finset.single_le_sum hW0 (Finset.mem_range_succ_iff.mpr hi))
  have h1 : (1:ℝ) ≤ (j:ℝ)-i := by
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith
  have hlen : 1/((N:ℝ)*m) ≤ node N m J j - node N m J i := by
    rw [node_sub]; exact div_le_div_of_nonneg_right h1 (by positivity)
  obtain ⟨-, -, hl1, hl2⟩ := hρ _ ⟨node_nonneg N m J i, node_le_one hJ hm (hij.le.trans hj)⟩
  obtain ⟨-, -, hr1, hr2⟩ := hρ _ ⟨node_nonneg N m J j, node_le_one hJ hm hj⟩
  have hs := round_bin (X := X) hD hε hε1 hl1 hr1 hl2 hr2 hD0 hlen hd
  have hmi := hmem i (hij.le.trans hj)
  have hmj := hmem j hj
  have hr : node N m J j ≤ ((J:ℝ)+1)/N := node_le_last hm hj N J
  have hl : (J:ℝ)/N ≤ node N m J i := node_ge_first N m J i
  rw [moveCost, blockCost]
  set l := node N m J i
  set r := node N m J j
  have hl' : ((J:ℝ)-1)/N ≤ ρ l := by rw [sub_div]; linarith
  have hrl : r - ρ l ≤ 2/N := by
    have e : ((J:ℝ)+1)/N - ((J:ℝ)-1)/N = 2/N := by ring
    linarith
  have hlr : ρ l ≤ r := by linarith
  have hint : (∫ x in ρ l..r, g x ^ 2) ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2 :=
    intervalIntegral.integral_mono_interval hl' hlr hr
      (Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)
  have hint0 : 0 ≤ ∫ x in ρ l..r, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _
  have h2 : d*(r - ρ l)*(∫ x in ρ l..r, g x ^ 2) ≤
      d*(2/N)*(∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) := by gcongr
  have h3 : 4/(ε*(1/((N:ℝ)*m))) * (massErr f X (ρ l) l ^ 2 + massErr f X (ρ r) r ^ 2) ≤
      4/(ε*(1/((N:ℝ)*m))) * (2 * ∑ i ∈ Finset.range (m+1), W i) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (hs.trans (add_le_add (add_le_add le_rfl h2) h3)) hn'
  refine h4.trans_eq ?_
  field_simp
  ring

/-! ### Count errors -/

/-- **One variable bounds the count error between z and every point just below it.** -/
theorem knot_err : ∃ A : ℝ, 0 < A ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ d : ℝ, 0 ≤ d →
    (2 + ∫ x in (0:ℝ)..1, g x ^ 2) * d ≤ 1/2 → ∀ z ∈ Icc (0:ℝ) 1,
    ∃ W : (Fin n → ℝ) → ℝ, Integrable W (iidLaw (densLaw f) n) ∧
      (∫ X, W X ∂iidLaw (densLaw f) n) ≤ A * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2) * d + 1/n) / n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ s, 0 ≤ s → s ≤ z → z - s ≤ d → massErr f X s z ^ 2 ≤ W X := by
  obtain ⟨M, hM, h⟩ := window_pairs
  refine ⟨(M+1)/2, by linarith, fun f g hD n hn d hd hd2 z hz => ?_⟩
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set Q := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  have hQ : 0 ≤ Q := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one (α := ℝ))
      fun x => sq_nonneg (g x)
    linarith
  set p := max (z-d) 0
  have hp0 : 0 ≤ p := le_max_right _ _
  have hpz : p ≤ z := max_le (by linarith) hz.1
  have hp : prim f z - prim f p ≤ Q*d :=
    (dens_mass_le hD hp0 hpz hz.2).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_max_left (z-d) 0]) hQ)
  have hp1 : 0 ≤ prim f z - prim f p := sub_nonneg.mpr (hD.mono hpz)
  obtain ⟨K, -, hK0, hKi, hKe, hK⟩ := h f g hD n hn p z hp0 hpz hz.2 (hp.trans hd2)
  set v := n * (Q*d) + 1
  have hv : 0 < v := by positivity
  have hKe' : (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M*v^2 := by
    refine hKe.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2)
      (by linarith))
    have := mul_le_mul_of_nonneg_left hp hn'.le
    linarith
  refine ⟨fun X => (K X/v + v)/2/n^2, (((hKi.div_const v).add (integrable_const v)).div_const
    2).div_const _, ?_, ?_⟩
  · rw [integral_div, integral_div, integral_add (hKi.div_const v) (integrable_const v),
      integral_div, integral_const, probReal_univ, one_smul]
    have h1 : (∫ X, K X ∂iidLaw (densLaw f) n)/v ≤ M*v := by
      rw [div_le_iff₀ hv]; linarith
    calc _ ≤ (M*v+v)/2/n^2 := by gcongr
      _ = (M+1)/2 * (Q*d+1/n)/n := by simp only [v]; field_simp
  · filter_upwards [hK] with X hX s hs hsz hds
    have h1 := hX s z (max_le (by linarith) hs) hsz le_rfl
    rw [le_div_iff₀ (by positivity)]
    set e := n * massErr f X s z
    have h2 : massErr f X s z ^ 2 * n^2 = e^2 := by simp only [e]; ring
    have h3 : 2*e^2*v ≤ e^4 + v^2 := by nlinarith [sq_nonneg (e^2 - v)]
    rw [h2, le_div_iff₀ two_pos, ← sub_nonneg]
    have h4 : K X/v + v - e^2*2 = (K X + v^2 - 2*e^2*v)/v := by field_simp
    rw [h4]
    exact div_nonneg (by linarith) hv.le

end OracleCount.SharpRisk

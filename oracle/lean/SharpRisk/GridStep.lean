module

public import SharpRisk.Joining
public import SharpRisk.BlockLimit
public import SharpRisk.Squares

/-! # Rounding a mesh partition to a grid

The nodes of the mesh of a block are moved down to the grid with cells of width 1/G. The cost of
every bin changes by a small factor and a small error, if 1/G is small compared with a mesh cell.
The nodes are fixed in advance, so the errors only need the variance of a count. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f g : ℝ → ℝ} {n N m G : ℕ} {X : Fin n → ℝ}

/-- The largest grid point below x. -/
def down (G : ℕ) (x : ℝ) : ℝ := (⌊(G:ℝ) * x⌋₊ : ℝ) / G

theorem down_nonneg (G : ℕ) (x : ℝ) : 0 ≤ down G x := by unfold down; positivity

theorem down_le (hG : 0 < G) {x : ℝ} (hx : 0 ≤ x) : down G x ≤ x := by
  have h : (0:ℝ) < G := by exact_mod_cast hG
  rw [down, div_le_iff₀ h, mul_comm x]
  exact Nat.floor_le (by positivity)

theorem down_gt (hG : 0 < G) (x : ℝ) : x - down G x ≤ 1/G := by
  have h : (0:ℝ) < G := by exact_mod_cast hG
  have := (Nat.lt_floor_add_one ((G:ℝ) * x)).le
  rw [down, sub_le_iff_le_add, ← add_div, le_div_iff₀ h]
  linarith

theorem down_grid (_hG : 0 < G) {x : ℝ} (hx : x ≤ 1) : OnGrid G (down G x) := by
  refine ⟨⌊(G:ℝ) * x⌋₊, Nat.floor_le_of_le ?_, rfl⟩
  exact mul_le_of_le_one_right (Nat.cast_nonneg G) hx

theorem down_zero (G : ℕ) : down G 0 = 0 := by simp [down]

theorem down_one (hG : 0 < G) : down G 1 = 1 := by
  have h : (G:ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  simp [down, h]

theorem down_strict (hG : 0 < G) {x y : ℝ} (hx : 0 ≤ x) (h : x + 1/G ≤ y) :
    down G x < down G y := by
  have h0 : (0:ℝ) < G := by exact_mod_cast hG
  refine div_lt_div_of_pos_right ?_ h0
  rw [Nat.cast_lt, ← Nat.succ_le_iff]
  refine Nat.le_floor ?_
  have h1 := Nat.floor_le (by positivity : 0 ≤ (G:ℝ) * x)
  have h2 := mul_le_mul_of_nonneg_left h h0.le
  rw [mul_add, mul_one_div_cancel h0.ne'] at h2
  push_cast; linarith

/-! ### One bin -/

/-- A smaller interval has a smaller bias. -/
theorem bias_mono (hf : Continuous f) {l r r' : ℝ} (h1 : l ≤ r') (h2 : r' ≤ r) :
    bias f l r' ≤ bias f l r := by
  let c := (prim f r - prim f l)/(r-l)
  have hi (a b : ℝ) : IntervalIntegrable (fun x => (f x - c)^2) volume a b :=
    ((hf.sub continuous_const).pow 2).intervalIntegrable _ _
  refine (bias_le hf h1 c).trans ?_
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi l r') (hi r' r)
  have h4 : 0 ≤ ∫ x in r'..r, (f x - c)^2 :=
    intervalIntegral.integral_nonneg_of_forall h2 fun _ => sq_nonneg _
  have h5 : (∫ x in l..r', (c - f x)^2) = ∫ x in l..r', (f x - c)^2 := by
    congr 1; ext x; ring
  rw [h5, bias]
  change _ ≤ ∫ x in l..r, (f x - c)^2
  linarith

/-- Three numbers: the squared sum with a small weight on the last two. -/
theorem sq_three {a u v ε : ℝ} (hε : 0 < ε) :
    (u + a - v)^2 ≤ (1+ε)*a^2 + (1+1/ε)*(2*(u^2+v^2)) := by
  have h1 : 0 ≤ 1/ε * (ε*a - (u-v))^2 := by positivity
  have h2 : 1/ε * (ε*a - (u-v))^2 = ε*a^2 - 2*a*(u-v) + 1/ε*(u-v)^2 := by
    field_simp; ring
  have h3 : (1+1/ε)*(u-v)^2 ≤ (1+1/ε)*(2*(u^2+v^2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u+v)]) (by positivity)
  nlinarith

/-- **One bin.** Moving both ends down by at most h ≤ εD, where D bounds the length below. -/
theorem round_bin (hD : Dens f g) {l r l' r' h D ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hl : l' ≤ l) (hr : r' ≤ r) (hlh : l - l' ≤ h) (hrh : r - r' ≤ h) (hD0 : 0 < D)
    (hlr : D ≤ r - l) (hh : h ≤ ε*D) :
    binLossOf f X l' r' ≤ (1+3*ε) * binLossOf f X l r + h*(r-l')*(∫ x in l'..r, g x ^ 2) +
      4/(ε*D) * (massErr f X l' l ^ 2 + massErr f X r' r ^ 2) := by
  have h1 : ε*D ≤ 1/3*D := mul_le_mul_of_nonneg_right hε1 hD0.le
  have hl0 : l < r := by linarith
  have hlr' : l < r' := by linarith
  have hw : (1-ε)*(r-l) ≤ r'-l' := by nlinarith
  have hw0 : 0 < (1-ε)*(r-l) := mul_pos (by linarith) (by linarith)
  rw [binLossOf_bias hD.cont X (hl.trans_lt hlr'), binLossOf_bias hD.cont X hl0]
  have hb : bias f l' r' ≤ bias f l r + h*(r-l')*∫ x in l'..r, g x ^ 2 :=
    (bias_mono hD.cont (hl.trans hlr'.le) hr).trans (bias_trim hD hl hl0.le hlh)
  have hb0 : 0 ≤ bias f l r := bias_nonneg hl0.le
  have he : massErr f X l' r' = massErr f X l' l + massErr f X l r - massErr f X r' r := by
    have e1 := massErr_add f X hl hlr'.le
    have e2 := massErr_add f X hlr'.le hr
    linarith
  set a := massErr f X l r
  set u := massErr f X l' l
  set v := massErr f X r' r
  have hs := sq_three (a := a) (u := u) (v := v) hε
  rw [← he] at hs
  have hc : massErr f X l' r' ^ 2 / (r'-l') ≤
      ((1+ε)*a^2 + (1+1/ε)*(2*(u^2+v^2))) / ((1-ε)*(r-l)) :=
    div_le_div₀ (by positivity) hs hw0 hw
  have h2 : (1+ε)*a^2 / ((1-ε)*(r-l)) ≤ (1+3*ε)*(a^2/(r-l)) := by
    have : (1+ε)/(1-ε) ≤ 1+3*ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
    calc (1+ε)*a^2 / ((1-ε)*(r-l)) = (1+ε)/(1-ε) * (a^2/(r-l)) := mul_div_mul_comm _ _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right this (div_nonneg (sq_nonneg _) (by linarith))
  have h3 : (1+1/ε)*(2*(u^2+v^2)) / ((1-ε)*(r-l)) ≤ 4/(ε*D)*(u^2+v^2) := by
    have h4 : (1+1/ε)*2/((1-ε)*(r-l)) ≤ 4/(ε*D) := by
      have h5 : (1+1/ε)*2 = 2*(1+ε)/ε := by field_simp; ring
      rw [h5, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : 2*(1+ε) ≤ 4*(1-ε) := by linarith
      have h7 : (1-ε)*D ≤ (1-ε)*(r-l) := mul_le_mul_of_nonneg_left hlr (by linarith)
      calc 2*(1+ε)*(ε*D) ≤ 4*(1-ε)*(ε*D) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = 4*(ε*((1-ε)*D)) := by ring
        _ ≤ 4*(ε*((1-ε)*(r-l))) := by gcongr
    calc _ = (1+1/ε)*2/((1-ε)*(r-l)) * (u^2+v^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  rw [add_div] at hc
  nlinarith

/-! ### Chains -/

/-- A factor and a fixed error per step. -/
theorem opt_affine {c c' : ℕ → ℕ → ℝ} {m : ℕ} {a K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, i < j → j ≤ m → c' i j ≤ a * c i j + K) : opt c' m ≤ a * opt c m + m * K := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c hm
      have h1 := opt_le c' hi
      have h2 := ih i hi fun a b hab hb => h a b hab (hb.trans hi.le)
      have h3 := h i m hi le_rfl
      have h4 : ((i:ℝ)+1) * K ≤ m * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hK
      rw [he]; linarith

/-- The scaled loss of the rounded cells i, …, j-1 of block J in one bin. -/
def roundCost (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (G N m J i j : ℕ) : ℝ :=
  n * binLossOf f X (down G (node N m J i)) (down G (node N m J j))

/-- Different nodes stay different. -/
theorem down_node (hN : 0 < N) (hm : 0 < m) (hG : 0 < G) (hGm : N*m ≤ G) (J : ℕ) {i j : ℕ}
    (h : i < j) : down G (node N m J i) < down G (node N m J j) := by
  refine down_strict hG (node_nonneg _ _ _ _) ?_
  have h0 : (0:ℝ) < (N:ℝ)*m := by exact_mod_cast Nat.mul_pos hN hm
  have h1 : (1:ℝ) ≤ (j:ℝ)-i := by
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith
  have h2 : (1:ℝ)/G ≤ 1/((N:ℝ)*m) := one_div_le_one_div_of_le h0 (by exact_mod_cast hGm)
  have h3 : 1/((N:ℝ)*m) ≤ ((j:ℝ)-i)/((N:ℝ)*m) := div_le_div_of_nonneg_right h1 h0.le
  linarith [node_sub N m J i j]

/-- The rounded optimal chain is a grid partition. -/
theorem round_patch (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    (hGm : N*m ≤ G) {J : ℕ} (hJ : J < N) (j : ℕ) (hj : j ≤ m) :
    ∃ C, Patch (OnGrid G) (down G (node N m J 0)) (down G (node N m J j)) C ∧
      n * lossOf f X C = opt (roundCost f X G N m J) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨∅, by constructor <;> simp, by simp [lossOf, opt_zero]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq (roundCost f X G N m J) hj0
      obtain ⟨C, hC, hl⟩ := ih i hi (hi.le.trans hj)
      have hlt := down_node hN hm hG hGm J hi
      have hs := Patch.singleton hlt (down_grid hG (node_le_one hJ hm (hi.le.trans hj)))
        (down_grid hG (node_le_one hJ hm hj))
      have h0 : down G (node N m J 0) ≤ down G (node N m J i) := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact le_rfl
        · exact (down_node hN hm hG hGm J h).le
      refine ⟨_, hC.append hs h0 hlt.le, ?_⟩
      rw [hC.lossOf_append hs, mul_add, hl, he, lossOf, Finset.sum_singleton, roundCost]

/-- The rounded blocks together. -/
theorem round_blocks (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    (hGm : N*m ≤ G) (J : ℕ) (hJ : J ≤ N) :
    ∃ C, Patch (OnGrid G) 0 (down G ((J:ℝ)/N)) C ∧
      n * lossOf f X C = ∑ i ∈ Finset.range J, opt (roundCost f X G N m i) m := by
  induction J with
  | zero => exact ⟨∅, by simp only [Nat.cast_zero, zero_div, down_zero]; constructor <;> simp,
      by simp [lossOf]⟩
  | succ J ih =>
    obtain ⟨C, hC, hl⟩ := ih (Nat.le_of_succ_le hJ)
    obtain ⟨C', hC', hl'⟩ := round_patch f X hN hm hG hGm hJ m le_rfl
    have h1 := (down_node hN hm hG hGm J hm).le
    rw [node_first, node_end N J hm] at hC' h1
    refine ⟨C ∪ C', by push_cast; exact hC.append hC' (down_nonneg _ _) h1, ?_⟩
    rw [hC.lossOf_append hC', mul_add, hl, hl', Finset.sum_range_succ]

/-! ### The best histogram on a grid -/

/-- The smallest loss at this sample over the partitions with knots in {0, 1/G, …, 1}. -/
def gridLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) : ℝ :=
  ⨅ C : ↥(gridPartitions G), histLoss f X C.val

theorem gridLoss_le (f : ℝ → ℝ) (X : Fin n → ℝ) {C : Bins} (h : PartitionOn (OnGrid G) C) :
    gridLoss f X G ≤ histLoss f X C :=
  ciInf_le (f := fun C : ↥(gridPartitions G) => histLoss f X C.val)
    ⟨0, by rintro _ ⟨C, rfl⟩; exact histLoss_nonneg _ _ _⟩ ⟨C, mem_gridPartitions.mpr h⟩

theorem oracleLoss_le_grid (f : ℝ → ℝ) (X : Fin n → ℝ) (hG : 0 < G) :
    oracleLoss f X ≤ gridLoss f X G := by
  have : Nonempty ↥(gridPartitions G) := ⟨⟨_, mem_gridPartitions.mpr (unit_partition hG)⟩⟩
  exact le_ciInf fun C => oracleLoss_le f X (mem_gridPartitions.mp C.2).free

/-- The grid optimum is at most the sum of the rounded blocks. -/
theorem gridLoss_le_blocks (hD : Dens f g) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    (hGm : N*m ≤ G) :
    n * gridLoss f X G ≤ ∑ J ∈ Finset.range N, opt (roundCost f X G N m J) m := by
  obtain ⟨C, hC, hl⟩ := round_blocks f X hN hm hG hGm N le_rfl
  rw [div_self (by positivity : (N:ℝ) ≠ 0), down_one hG] at hC
  have hP : PartitionOn (OnGrid G) C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  rw [← hl, ← hP.histLoss_cont X hD.cont]
  exact mul_le_mul_of_nonneg_left (gridLoss_le f X hP) (Nat.cast_nonneg n)

end OracleCount.SharpRisk

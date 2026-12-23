module

public import GridH1.ZeroChain
public import GridH1.ChargeBound

/-! # Chains inside one interval

A chain in the grid cells from a₀ to b₀ is made a chain from 0 to G by two jumps: from 0 to its
first knot and from its last knot to G. A jump collects nothing. The first one has the weight
1/((G+1)(n+1)). So the sum over all chains, with all first and last knots and counts, still has
polynomial mean, and the two jumps cost a multiple of 1 + log n. Outside the interval nothing is
used, in particular no lower bound for f. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {c κ C : ℝ} {n G K a₀ b₀ : ℕ} {τ : ℕ → ℝ}
  {bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞}

/-- Chains in the cells from a₀ to b₀, with a jump at both ends. -/
def spotStep (f g : ℝ → ℝ) (c κ : ℝ) (n G K a₀ b₀ : ℕ)
    (bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞) : ChainStep where
  next P Q := (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter fun R => Q.1 < R.1 ∧
    (P.1 = 0 ∨ R = (G,n) ∨ ((a₀ ≤ P.1 ∧ R.1 ≤ b₀) ∧ Mergeable f n G P Q R))
  weight P _ R := if P.1 = 0 then ENNReal.ofReal (1/((G+1)*(n+1))) else
    if R.1 = G then ENNReal.ofReal (1/2) else
      ENNReal.ofReal (κ*(1/16:ℝ)^(locLev f g c n G K P.1 R.1))
  bin Q R w := if a₀ ≤ Q.1 ∧ R.1 ≤ b₀ then bin Q R w else 1

theorem spotStep_bounded (hD : Dens f g) (hn : 0 < n) (hG : 0 < G) (hb₀ : b₀ < G)
    (hC : 0 ≤ C) (hc : 0 < c) (hκ : 0 ≤ κ)
    (hb : κ*(8*(C*√c) + (1/16)^K*(G*(n+1))) ≤ 1/2)
    (hm : ∀ Q R, Measurable[regionField (Ico (τ Q.1) (τ R.1))] (bin Q R))
    (hω : ∀ Q R, Q.1 < R.1 → a₀ ≤ Q.1 → R.1 ≤ b₀ → ∫⁻ w, bin Q R w ∂poissonSample uniformTime n ≤
      ENNReal.ofReal (massAtom f C n G Q.1 R.1)) :
    BoundedOn (spotStep f g c κ n G K a₀ b₀ bin) τ G n fun Q R =>
      if a₀ ≤ Q.1 ∧ R.1 ≤ b₀ then ENNReal.ofReal (massAtom f C n G Q.1 R.1) else 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hω1 (Q R : ℕ × ℕ) : (if a₀ ≤ Q.1 ∧ R.1 ≤ b₀ then
      ENNReal.ofReal (massAtom f C n G Q.1 R.1) else 1) ≤ 1 := by
    split
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · exact le_rfl
  refine ⟨fun P Q R hR => ?_, fun Q R => ?_, fun Q R h1 h2 => ?_, fun P Q hP _ => ?_⟩
  · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hR
    exact ⟨h2, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)⟩
  · unfold spotStep
    dsimp only
    split
    · exact hm Q R
    · exact measurable_const
  · unfold spotStep
    dsimp only
    split
    · next h => exact hω Q R h1 h.1 h.2
    · simp
  unfold spotStep
  dsimp only
  by_cases h0 : P.1 = 0
  · simp only [h0, true_or, and_true, ite_true]
    set W : ℝ := (G+1)*(n+1) with hW
    have hW0 : 0 < W := by positivity
    calc _ ≤ ∑ _ ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter (fun R => Q.1 < R.1),
          ENNReal.ofReal (1/W) := by
          refine Finset.sum_le_sum fun R _ => ?_
          exact (mul_le_mul_right (hω1 Q R) _).trans (mul_one _).le
      _ ≤ ∑ _ ∈ Finset.range (G+1) ×ˢ Finset.range (n+1), ENNReal.ofReal (1/W) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
            ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_one]
          congr 1
          rw [nsmul_eq_mul, hW]; push_cast; field_simp
  · simp only [h0, false_or, ite_false]
    have h := mul_le_mul_of_nonneg_left (loc_step hD hn hG hC hc K P Q hP) hκ
    rw [Finset.mul_sum] at h
    set S := (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
      fun R => Q.1 < R.1 ∧ Mergeable f n G P Q R
    have hsub : (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter (fun R => Q.1 < R.1 ∧
        (R = (G,n) ∨ ((a₀ ≤ P.1 ∧ R.1 ≤ b₀) ∧ Mergeable f n G P Q R))) ⊆
        {(G,n)} ∪ S.filter fun R => a₀ ≤ P.1 ∧ R.1 ≤ b₀ := by
      intro R hR
      obtain ⟨h1, h2, h3 | h3⟩ := Finset.mem_filter.mp hR
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr h3)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨h1, h2, h3.2⟩, h3.1⟩)
    refine (Finset.sum_le_sum_of_subset hsub).trans ((le_self_add.trans
      (Finset.sum_union_inter (s₁ := {(G,n)})).le).trans ?_)
    have e : ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [Finset.sum_singleton]
    refine (add_le_add ?_ ?_).trans e.le
    · refine (mul_le_mul' (le_of_eq (ite_eq_left rfl)) (hω1 Q (G,n))).trans ?_
      rw [mul_one]
    · calc _ ≤ ∑ R ∈ S.filter (fun R => a₀ ≤ P.1 ∧ R.1 ≤ b₀), ENNReal.ofReal
            (κ*((1/16:ℝ)^(locLev f g c n G K P.1 R.1)*massAtom f C n G Q.1 R.1)) := by
            refine Finset.sum_le_sum fun R hR => ?_
            obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hR
            rw [ite_eq_right (show R.1 ≠ G by omega), ite_eq_left ⟨h2.trans hP.le, h3⟩, ← mul_assoc,
              ENNReal.ofReal_mul (show 0 ≤ κ*(1/16:ℝ)^(locLev f g c n G K P.1 R.1) by positivity)]
        _ ≤ ∑ R ∈ S, _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = _ := (ENNReal.ofReal_sum_of_nonneg fun R _ =>
            mul_nonneg hκ (mul_nonneg (by positivity) (massAtom_nonneg hC _ _))).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (h.trans hb)

/-- The knots of a chain in the interval, with the two jumps. -/
def withJumps (q : ℕ → ℕ × ℕ) (r G n : ℕ) (j : ℕ) : ℕ × ℕ :=
  if j = 0 then (0,0) else if j ≤ r+1 then q (j-1) else (G,n)

/-- One chain in the interval is one term of the sum. -/
theorem spot_chain (hb₀ : b₀ < G) (ha₀ : 0 < a₀) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {q : ℕ → ℕ × ℕ} {r : ℕ} (hq : ∀ i < r, (q i).1 < (q (i+1)).1) (h0 : a₀ ≤ (q 0).1)
    (hr : (q r).1 ≤ b₀) (hqn : ∀ i ≤ r, (q i).2 ≤ n)
    (hM : ∀ i, i+2 ≤ r → Mergeable f n G (q i) (q (i+1)) (q (i+2))) (w : Batch) :
    ENNReal.ofReal (1/((G+1)*(n+1))*(1/2)*κ^r*
        (1/16:ℝ)^(∑ j ∈ Finset.range (r-1), locLev f g c n G K (q j).1 (q (j+2)).1)) *
      ∏ j ∈ Finset.range r, bin (q j) (q (j+1)) w ≤
      chainTotal (spotStep f g c κ n G K a₀ b₀ bin) G n w := by
  have hlow (i) (hi : i ≤ r) : a₀+i ≤ (q i).1 := by
    induction i with
    | zero => simpa using h0
    | succ i ih => have := ih (by omega); have := hq i (by omega); omega
  have hup (i j) (hij : i ≤ j) (hj : j ≤ r) : (q i).1 ≤ (q j).1 := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hq j (by omega)).le
  let p := withJumps q r G n
  have p0 : p 0 = (0,0) := by simp [p, withJumps]
  have p1 (j) (hj : j ≤ r) : p (j+1) = q j := by
    simp only [p, withJumps]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have p2 : p (r+2) = (G,n) := by
    simp only [p, withJumps]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  let S := spotStep f g c κ n G K a₀ b₀ bin
  have hrG : r+2 ≤ G := by have := hlow r le_rfl; omega
  have hmem {R : ℕ × ℕ} (h1 : R.1 ≤ G) (h2 : R.2 ≤ n) :
      R ∈ Finset.range (G+1) ×ˢ Finset.range (n+1) :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have h1 := chain_le_total (c := S) (n := n) (p := p) (m := r+2) (by omega) hrG p0
    (by rw [p2]) (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [p0, p1 0 (by omega)]; have := hlow 0 (by omega); simp only; omega
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi0
      rw [show 0+i+1 = i+1 by ring]
      rcases (show i ≤ r by omega).eq_or_lt with h | h
      · rw [h, p1 r le_rfl, p2]; simp only; omega
      · rw [p1 i h.le, p1 (i+1) (by omega)]; exact hq i h)
    (by rw [p1 0 (by omega)]; exact hqn 0 (by omega)) (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [p0, p1 0 (by omega)]
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h
          refine Finset.mem_filter.mpr ⟨?_, ?_, .inl rfl⟩
          · rw [p2]; exact hmem le_rfl le_rfl
          · rw [p2]; simp only; omega
        · rw [p1 1 (by omega)]
          refine Finset.mem_filter.mpr ⟨hmem ?_ (hqn 1 (by omega)), hq 0 h, .inl rfl⟩
          have := hup 1 r (by omega) le_rfl; omega
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi0
      rw [show 0+i+1 = i+1 by ring, p1 i (by omega), p1 (i+1) (by omega)]
      rcases (show i+1 ≤ r by omega).eq_or_lt with h | h
      · rw [h, p2]
        refine Finset.mem_filter.mpr ⟨hmem le_rfl le_rfl, ?_, .inr (.inl rfl)⟩
        simp only; omega
      · rw [p1 (i+2) (by omega)]
        have h3 := hup (i+2) r (by omega) le_rfl
        exact Finset.mem_filter.mpr ⟨hmem (by omega) (hqn _ (by omega)), hq _ (by omega),
          .inr (.inr ⟨⟨by have := hlow i (by omega); omega, by omega⟩, hM i (by omega)⟩)⟩) w
  refine le_trans (mul_le_mul' ?_ (le_of_eq ?_)) h1
  · rw [show r+2-1 = r+1 by omega, Finset.prod_range_succ']
    have w0 : S.weight (p 0) (p (0+1)) (p (0+2)) = ENNReal.ofReal (1/((G+1)*(n+1))) := by
      rw [p0]; rfl
    rw [w0]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp only [Finset.range_zero, Finset.prod_empty, one_mul, pow_zero, Nat.zero_sub,
        Finset.sum_empty, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (0:ℝ) ≤ 1/((G+1)*(n+1)) := by positivity
      linarith
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp only [Nat.zero_add] at *
    rw [Finset.prod_range_succ]
    have w1 : S.weight (p (r+1)) (p (r+1+1)) (p (r+1+2)) = ENNReal.ofReal (1/2) := by
      have h2 := hlow r (by omega)
      rw [show r+1+2 = r+1+2 from rfl, p2, p1 r (by omega)]
      change (if (q r).1 = 0 then _ else if G = G then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_left rfl]
    have w2 : ∏ j ∈ Finset.range r, S.weight (p (j+1)) (p (j+1+1)) (p (j+1+2)) =
        ENNReal.ofReal (κ^r*(1/16:ℝ)^(∑ j ∈ Finset.range r,
          locLev f g c n G K (q j).1 (q (j+2)).1)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      rw [show κ^r = ∏ _j ∈ Finset.range r, κ by rw [Finset.prod_const, Finset.card_range],
        ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have h2 := hlow j (by omega)
      have h3 := hup (j+2) (r+1) (by omega) le_rfl
      rw [p1 j (by omega), show j+1+2 = (j+2)+1 by ring, p1 (j+2) (by omega)]
      change (if (q j).1 = 0 then _ else if (q (j+2)).1 = G then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [w1, w2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Nat.add_sub_cancel, pow_succ]
    set E := (1/16:ℝ)^(∑ j ∈ Finset.range r, locLev f g c n G K (q j).1 (q (j+2)).1)
    have hE : 0 ≤ 1/((G+1)*(n+1))*(1/2)*κ^r*E := by positivity
    calc _ = (1/((G+1)*(n+1))*(1/2)*κ^r*E)*κ := by ring
      _ ≤ (1/((G+1)*(n+1))*(1/2)*κ^r*E)*1 := mul_le_mul_of_nonneg_left hκ1 hE
      _ = _ := by ring
  · rw [Finset.prod_range_succ, Finset.prod_range_succ']
    have b0 : S.bin (p 0) (p (0+1)) w = 1 := by
      rw [p0]; exact ite_eq_right (by simp only; omega)
    have b1 : S.bin (p (r+1)) (p (r+1+1)) w = 1 := by
      rw [show r+1+1 = r+2 from rfl, p2]; exact ite_eq_right (by simp only; omega)
    rw [b0, b1, mul_one, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [p1 j (by omega), p1 (j+1) (by omega)]
    have h2 := hlow j (by omega)
    have h3 := hup (j+1) r (by omega) le_rfl
    exact (ite_eq_left ⟨by omega, by omega⟩).symm

end OracleCount.GridH1

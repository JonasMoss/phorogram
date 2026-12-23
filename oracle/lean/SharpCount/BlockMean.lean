module

public import SharpCount.Constants

/-! # Blocks of the chain

The chain is cut into blocks. In a closed block the chain can be cut at two pins, and the piece
between them is treated by `core_gap`. All other parts contribute at most η times their length over
a. `chain_blocks` adds the blocks up for one path, `block_case` gives the two cases for one block,
and `block_mean` takes the mean over one block. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-- Second difference for the path W. -/
abbrev gp (a δ η : ℝ) (W : ℕ → ℝ) (i j : ℕ) : ℝ := gapOf (cst δ W) (tub a δ W) η i j

/-- The trivial bound for a piece of the chain. -/
def len (a δ η : ℝ) (i j : ℕ) : ℝ := η * (wid δ i j/a)

theorem len_add (a δ η : ℝ) (i j k : ℕ) : len a δ η i j + len a δ η j k = len a δ η i k := by
  unfold len; rw [← wid_add δ i j k]; ring

/-- Adding up the blocks, for one path. Z j is a bound for block j. -/
theorem chain_blocks {a δ η : ℝ} {W : ℕ → ℝ} {B M m : ℕ} (ha : 0 < a) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hM : M*B ≤ m) {Z : ℕ → ℝ} (hZ : ∀ j < M, len a δ η (j*B) ((j+1)*B) ≤ Z j ∨
      ∃ Q ≤ (j+1)*B, ∀ s ≤ j*B, gp a δ η W s m ≤
        len a δ η s (j*B) + (Z j - len a δ η Q ((j+1)*B)) + gp a δ η W Q m) :
    gp a δ η W 0 m ≤ ∑ j ∈ Finset.range M, Z j + len a δ η (M*B) m := by
  have key : ∀ k j, j + k = M → ∀ s ≤ j*B, gp a δ η W s m ≤
      len a δ η s (j*B) + ∑ i ∈ Finset.Ico j M, Z i + len a δ η (M*B) m := by
    intro k
    induction k with
    | zero =>
      intro j hj s hs
      obtain rfl : j = M := by omega
      rw [Finset.Ico_self, Finset.sum_empty, add_zero, len_add]
      exact gapOf_le ha hδ hη (hs.trans hM)
    | succ k ih =>
      intro j hj s hs
      have h1 : j < M := by omega
      have h2 : j*B ≤ (j+1)*B := by gcongr; omega
      rw [Finset.sum_eq_sum_Ico_succ_bot h1]
      rcases hZ j h1 with h3 | ⟨Q, hQ, h3⟩
      · have h4 := ih (j+1) (by omega) s (hs.trans h2)
        rw [← len_add a δ η s (j*B)] at h4
        linarith
      · have h4 := ih (j+1) (by omega) Q hQ
        linarith [h3 s hs]
  have h := key M 0 (by omega) 0 (Nat.zero_le _)
  have h0 : len a δ η 0 (0*B) = 0 := by simp [len, wid]
  rw [h0, zero_add, ← Finset.range_eq_Ico] at h
  exact h

/-! ### Indicators of events that need not be measurable -/

/-- Indicator of a measurable set that contains A and has the same probability. -/
def ind (A : Set (ℕ → ℝ)) : (ℕ → ℝ) → ℝ := (toMeasurable gaussLaw A).indicator fun _ => 1

theorem ind_nonneg (A : Set (ℕ → ℝ)) (g : ℕ → ℝ) : 0 ≤ ind A g :=
  indicator_nonneg (fun _ _ => zero_le_one) g

theorem ind_mem {A : Set (ℕ → ℝ)} {g : ℕ → ℝ} (h : g ∈ A) : ind A g = 1 :=
  indicator_of_mem (subset_toMeasurable _ _ h) _

theorem ind_integrable (A : Set (ℕ → ℝ)) : Integrable (ind A) gaussLaw :=
  (integrable_const 1).indicator (measurableSet_toMeasurable _ _)

theorem ind_integral (A : Set (ℕ → ℝ)) : ∫ g, ind A g ∂gaussLaw = gaussLaw.real A := by
  unfold ind
  rw [integral_indicator_const _ (measurableSet_toMeasurable _ _), smul_eq_mul, mul_one,
    measureReal_def, measure_toMeasurable]; rfl

/-! ### One block -/

section
variable {a δ γ t ρ Y σ η κ : ℝ} {m b Λ N n H Nw : ℕ}

/-- End of the core of the block that starts at b. -/
def coreEnd (b Λ N n H Nw : ℕ) : ℕ := wst (b+2*N*Λ) n H Nw

/-- Bound for the block that starts at b. -/
def blockBound (a δ γ t ρ Y σ η κ : ℝ) (m b Λ N n H Nw : ℕ) (g : ℕ → ℝ) : ℝ :=
  2*(12*γ + 16*(η/a)) + η*(4*N*(Λ*δ)/a) + η*(Nw*κ) +
    ∑ i ∈ Finset.range Nw, η*(2*n*(H*δ)/a) * ind (BadWin δ t ρ Y σ m (wst (b+2*N*Λ) n H i) H n
      (pick δ γ Λ N b) (pick δ γ Λ N (coreEnd b Λ N n H Nw))) g +
    (len a δ η b (coreEnd b Λ N n H Nw + 2*N*Λ) * ind (Closed δ γ m Λ N b)ᶜ g +
      len a δ η b (coreEnd b Λ N n H Nw + 2*N*Λ) *
        ind (Closed δ γ m Λ N (coreEnd b Λ N n H Nw))ᶜ g)

/-- The two cases for a block. -/
theorem block_case {x s K : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1/64) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1/64) (hδγ : δ ≤ γ/2) (hη : 0 ≤ η) (hηa : η/a ≤ 1/10) (hY : 0 ≤ Y) (hH : 0 < H)
    (hN : 0 < N)
    (hL : 2 ≤ Λ*δ) (hm : coreEnd b Λ N n H Nw + 2*N*Λ ≤ m) (hK1 : 1 ≤ 2*n*(H*δ))
    (hK : 2*n*(H*δ) ≤ K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hηx : len a δ η b (coreEnd b Λ N n H Nw + 2*N*Λ) ≤ x) (hρ0 : 0 ≤ ρ) (hρ : 2*n^2*ρ ≤ 1)
    (ht : 0 < t) (hxt : 2*x ≤ t*ρ) (hs0 : 0 ≤ s) (hκ0 : 0 ≤ κ)
    (hs : σ + 4*n*ρ + 6*√(H*δ*energyBound Y K) ≤ s)
    (hκ : K * ((s + √(4*x*K + 4*s^2))/a^2) + 288*(1+Y)/a ≤ κ) (g : ℕ → ℝ) :
    len a δ η b (coreEnd b Λ N n H Nw + 2*N*Λ) ≤
        blockBound a δ γ t ρ Y σ η κ m b Λ N n H Nw g ∨
      ∃ Q ≤ coreEnd b Λ N n H Nw + 2*N*Λ, ∀ s ≤ b, gp a δ η (path δ g) s m ≤ len a δ η s b +
        (blockBound a δ γ t ρ Y σ η κ m b Λ N n H Nw g -
          len a δ η Q (coreEnd b Λ N n H Nw + 2*N*Λ)) + gp a δ η (path δ g) Q m := by
  have hu : b + 2*N*Λ ≤ coreEnd b Λ N n H Nw := Nat.le_add_right _ _
  set v := coreEnd b Λ N n H Nw with hv
  set P := pick δ γ Λ N b
  set Q := pick δ γ Λ N v
  have hbv : b ≤ v + 2*N*Λ := by omega
  have hl : 0 ≤ len a δ η b (v+2*N*Λ) :=
    mul_nonneg hη (div_nonneg (wid_nonneg hδ hbv) ha.le)
  have hηa0 : 0 ≤ η/a := by positivity
  have hsum : 0 ≤ ∑ i ∈ Finset.range Nw, η*(2*n*(H*δ)/a) *
      ind (BadWin δ t ρ Y σ m (wst (b+2*N*Λ) n H i) H n P Q) g :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (ind_nonneg _ _)
  have hc1 : 0 ≤ len a δ η b (v+2*N*Λ) * ind (Closed δ γ m Λ N b)ᶜ g :=
    mul_nonneg hl (ind_nonneg _ _)
  have hc2 : 0 ≤ len a δ η b (v+2*N*Λ) * ind (Closed δ γ m Λ N v)ᶜ g :=
    mul_nonneg hl (ind_nonneg _ _)
  have hside : 0 ≤ η*(4*N*(Λ*δ)/a) := by positivity
  have hcore : 0 ≤ η*(Nw*κ) := by positivity
  by_cases h1 : g ∈ Closed δ γ m Λ N b
  swap
  · left
    unfold blockBound
    rw [← hv]
    rw [ind_mem (show g ∈ (Closed δ γ m Λ N b)ᶜ from h1), mul_one] at hc1 ⊢
    linarith
  by_cases h2 : g ∈ Closed δ γ m Λ N v
  swap
  · left
    unfold blockBound
    rw [← hv]
    rw [ind_mem (show g ∈ (Closed δ γ m Λ N v)ᶜ from h2), mul_one] at hc2 ⊢
    linarith
  right
  have p1 : b + Λ ≤ P g := pick_ge g
  have p2 : P g + Λ ≤ b+2*N*Λ := pick_le hN g
  have q1 : v + Λ ≤ Q g := pick_ge g
  have q2 : Q g + Λ ≤ v+2*N*Λ := pick_le hN g
  have hΛ : 0 < Λ := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hL; linarith
  -- the guard
  obtain ⟨G, g1, g2⟩ : ∃ G : ℕ, γ/2 ≤ G*δ ∧ G*δ ≤ γ := by
    have e1 := Nat.floor_le (show 0 ≤ γ/δ by positivity)
    have e2 := (Nat.lt_floor_add_one (γ/δ)).le
    rw [le_div_iff₀ hδ] at e1
    rw [div_le_iff₀ hδ] at e2
    exact ⟨⌊γ/δ⌋₊, by linarith, e1⟩
  have hGΛ : G ≤ Λ := by
    have : (G:ℝ)*δ ≤ Λ*δ := by linarith
    exact Nat.cast_le.1 (le_of_mul_le_mul_right this hδ)
  have hcg := core_gap (W := path δ g) (m := m) (p := P g) (q := Q g) (u := b+2*N*Λ) (Nw := Nw)
    ha hδ (by linarith) hY hH hη (by omega) (show v < Q g by omega) (by omega) hK1 hK hx0 hx1
    (le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (wid_le hδ (by omega) (by omega)) ha.le) hη) hηx) hρ0 hρ ht hxt hs0 hs hκ
    (fun i => g ∈ BadWin δ t ρ Y σ m (wst (b+2*N*Λ) n H i) H n P Q) (fun i _ hi => by
      unfold BadWin at hi
      rw [mem_union, not_or] at hi
      refine ⟨not_not.1 hi.1, fun k hk => not_lt.1 fun h => hi.2 ?_⟩
      exact mem_biUnion (Finset.mem_range.2 hk) h)
  refine ⟨Q g, by omega, fun s hs => ?_⟩
  have c1 := pin_gap (W := path δ g) (s := s) (c := P g) (m := m) ha hδ hδ1 hγ hγ1 g1 g2 hη hηa
    (by omega) (by omega) fun x _ hx => closed_flat h1 hN hδ hL hx
  have c2 := pin_gap (W := path δ g) (s := P g) (c := Q g) (m := m) ha hδ hδ1 hγ hγ1 g1 g2 hη hηa
    (by omega) (by omega) fun x _ hx => closed_flat h2 hN hδ hL hx
  have c3 : gp a δ η (path δ g) s (P g) ≤ len a δ η s (P g) := gapOf_le ha hδ hη (by omega)
  have e1 := len_add a δ η s b (P g)
  have e2 : len a δ η b (P g) + η*((wid δ (P g) (b+2*N*Λ) + wid δ v (Q g))/a) +
      len a δ η (Q g) (v+2*N*Λ) = η*(4*N*(Λ*δ)/a) := by
    unfold len wid; push_cast; ring
  have e3 : η * ∑ i ∈ Finset.range Nw, (κ + if g ∈ BadWin δ t ρ Y σ m (wst (b+2*N*Λ) n H i) H n P Q
      then 2*n*(H*δ)/a else 0) ≤ η*(Nw*κ) + ∑ i ∈ Finset.range Nw, η*(2*n*(H*δ)/a) *
        ind (BadWin δ t ρ Y σ m (wst (b+2*N*Λ) n H i) H n P Q) g := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add,
      Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    split_ifs with h
    · rw [ind_mem h, mul_one]
    · rw [mul_zero]; exact mul_nonneg (by positivity) (ind_nonneg _ _)
  rw [mul_add, show wst (b+2*N*Λ) n H Nw = v from rfl] at hcg
  unfold blockBound
  rw [← hv]
  linarith

/-- The mean over one block. -/
theorem block_mean {ϑ : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hδ : 0 < δ)
    (hbad : ∀ i < Nw, gaussLaw.real (BadWin δ t ρ Y σ m (wst (b+2*N*Λ) n H i) H n
      (pick δ γ Λ N b) (pick δ γ Λ N (coreEnd b Λ N n H Nw))) ≤ 2*ϑ)
    (hc : ∀ c, gaussLaw.real (Closed δ γ m Λ N c)ᶜ ≤ ϑ) :
    Integrable (blockBound a δ γ t ρ Y σ η κ m b Λ N n H Nw) gaussLaw ∧
      ∫ g, blockBound a δ γ t ρ Y σ η κ m b Λ N n H Nw g ∂gaussLaw ≤
        2*(12*γ + 16*(η/a)) + η*(4*N*(Λ*δ)/a) + η*(Nw*κ) + Nw*(η*(2*n*(H*δ)/a)*(2*ϑ)) +
          2*(len a δ η b (coreEnd b Λ N n H Nw + 2*N*Λ)*ϑ) := by
  have hbv : b ≤ coreEnd b Λ N n H Nw + 2*N*Λ := by unfold coreEnd wst; omega
  have hl : 0 ≤ len a δ η b (coreEnd b Λ N n H Nw + 2*N*Λ) :=
    mul_nonneg hη (div_nonneg (wid_nonneg hδ hbv) ha.le)
  have i1 : ∀ i ∈ Finset.range Nw, Integrable (fun g => η*(2*n*(H*δ)/a) *
      ind (BadWin δ t ρ Y σ m (wst (b+2*N*Λ) n H i) H n (pick δ γ Λ N b)
        (pick δ γ Λ N (coreEnd b Λ N n H Nw))) g) gaussLaw :=
    fun i _ => (ind_integrable _).const_mul _
  have i2 := integrable_finsetSum _ i1
  have i3 := (ind_integrable (Closed δ γ m Λ N b)ᶜ).const_mul
    (len a δ η b (coreEnd b Λ N n H Nw + 2*N*Λ))
  have i4 := (ind_integrable (Closed δ γ m Λ N (coreEnd b Λ N n H Nw))ᶜ).const_mul
    (len a δ η b (coreEnd b Λ N n H Nw + 2*N*Λ))
  have i5 := (integrable_const (μ := gaussLaw)
    (2*(12*γ + 16*(η/a)) + η*(4*N*(Λ*δ)/a) + η*(Nw*κ))).add i2
  refine ⟨i5.add (i3.add i4), ?_⟩
  unfold blockBound
  refine (integral_add i5 (i3.add i4)).trans_le ?_
  refine add_le_add ((integral_add (integrable_const _) i2).trans_le (add_le_add ?_ ?_)) ?_
  · simp
  · rw [integral_finsetSum _ i1]
    calc _ ≤ ∑ _i ∈ Finset.range Nw, η*(2*n*(H*δ)/a)*(2*ϑ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [integral_const_mul, ind_integral]
          exact mul_le_mul_of_nonneg_left (hbad i (Finset.mem_range.1 hi)) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine (integral_add i3 i4).trans_le ?_
    rw [integral_const_mul, integral_const_mul, ind_integral, ind_integral]
    linarith [mul_le_mul_of_nonneg_left (hc b) hl,
      mul_le_mul_of_nonneg_left (hc (coreEnd b Λ N n H Nw)) hl]

end

end OracleCount.SharpCount.Mesh

module

public import GridH1.CurveCells
public import GridH1.StopCell

/-! # Cells that are not fine, inside a shell

A shell is an interval [u,v] of length at most ρ on which f is of order a and the integral of f'² is
at most of order a²/ρ. Here are the bounds for the number of dyadic cells of probability time that
hold two points of the shell whose interval does not satisfy
 l⁴ ∫ f'² ≤ κ₁ and l ≤ κ₂. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lo hi u v a ρ κ₁ κ₂ : ℝ} {N : ℕ}

/-- f is of order a on [u,v], and f' has the matching size in L². -/
structure Shell (f g : ℝ → ℝ) (lo hi u v a ρ : ℝ) : Prop where
  lo_pos : 0 < lo
  lo_one : lo ≤ 1
  hi_one : 1 ≤ hi
  a_pos : 0 < a
  rho_pos : 0 < ρ
  left : 0 ≤ u
  lt : u < v
  right : v ≤ 1
  len : v-u ≤ ρ
  small : a*ρ ≤ 1
  low : ∀ x ∈ Icc u v, lo*a ≤ f x
  high : ∀ x ∈ Icc u v, f x ≤ hi*a
  energy : ∫ x in u..v, g x ^ 2 ≤ hi*a^2/ρ

/-- Mass and length in a shell. -/
theorem Shell.mass (s : Shell f g lo hi u v a ρ) (hf : Dens f g) {p q : ℝ} (hp : u ≤ p)
    (hpq : p ≤ q) (hq : q ≤ v) :
    lo*a*(q-p) ≤ prim f q - prim f p ∧ prim f q - prim f p ≤ hi*a*(q-p) := by
  rw [prim_sub hf.cont]
  have hi1 := hf.cont.intervalIntegrable (μ := volume) p q
  constructor
  · have h1 := intervalIntegral.integral_mono_on (μ := volume) hpq
      (f := fun _ => lo*a) (g := f) intervalIntegrable_const hi1
      fun y hy => s.low y ⟨hp.trans hy.1, hy.2.trans hq⟩
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
  · have h1 := intervalIntegral.integral_mono_on (μ := volume) hpq
      (f := f) (g := fun _ => hi*a) hi1 intervalIntegrable_const
      fun y hy => s.high y ⟨hp.trans hy.1, hy.2.trans hq⟩
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (q-p)] at h1

/-- The interval [p,q] is not fine. -/
def Rough (g : ℝ → ℝ) (κ₁ κ₂ p q : ℝ) : Prop :=
  ¬ ((q-p)^4*∫ x in p..q, g x ^ 2 ≤ κ₁ ∧ q-p ≤ κ₂)

/-- Cells of depth N that hold an interval of [u,v] that is not fine. -/
def roughCells (f g : ℝ → ℝ) (κ₁ κ₂ u v : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range (2^N)).filter fun k => ∃ p q, u ≤ p ∧ p ≤ q ∧ q ≤ v ∧
    cellOf N (prim f p) = k ∧ cellOf N (prim f q) = k ∧ 0 < prim f p ∧ Rough g κ₁ κ₂ p q

/-- The cells of depth N that meet the shell. -/
def shellCells (f : ℝ → ℝ) (u v : ℝ) (N : ℕ) : Finset ℕ :=
  Finset.Icc (cellOf N (prim f u)) (cellOf N (prim f v))

theorem mem_shellCells (hf : Dens f g) {x : ℝ} (hu : u ≤ x) (hv : x ≤ v) (N : ℕ) :
    cellOf N (prim f x) ∈ shellCells f u v N :=
  Finset.mem_Icc.mpr ⟨cellOf_mono _ (hf.mono hu), cellOf_mono _ (hf.mono hv)⟩

theorem rough_sub (hf : Dens f g) : roughCells f g κ₁ κ₂ u v N ⊆ shellCells f u v N := by
  intro k hk
  obtain ⟨-, p, q, hp, hpq, hq, rfl, -⟩ := Finset.mem_filter.mp hk
  exact mem_shellCells hf hp (hpq.trans hq) N

theorem shellCells_card (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (N : ℕ) :
    ((shellCells f u v N).card:ℝ) ≤ hi*a*ρ*2^N + 2 := by
  have h1 := (s.mass hf le_rfl s.lt.le le_rfl).2
  have hv := s.mass hf le_rfl s.lt.le le_rfl
  have hu0 : 0 ≤ prim f u := by have := hf.mono s.left; rwa [prim_zero] at this
  have hlt : 0 < prim f v := by
    have : 0 < lo*a*(v-u) := mul_pos (mul_pos s.lo_pos s.a_pos) (sub_pos.mpr s.lt)
    linarith [hv.1]
  have h3 := (cellOf_spec (N := N) hlt).1
  have h4 : prim f u*2^N ≤ (cellOf N (prim f u):ℝ)+1 := by
    rcases hu0.eq_or_lt with h5 | h5
    · rw [← h5, zero_mul]; positivity
    · exact (cellOf_spec h5).2
  have h5 : (prim f v - prim f u)*2^N ≤ hi*a*ρ*2^N := by
    refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
    have := s.a_pos
    have := s.hi_one
    exact mul_le_mul_of_nonneg_left s.len (by positivity)
  have hm := cellOf_mono N (hf.mono s.lt.le)
  rw [shellCells, Nat.card_Icc, Nat.cast_sub (by omega)]
  push_cast
  linarith

/-- Few cells are not fine once the cells are short. -/
theorem rough_few (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hN : width N ≤ lo*a*κ₂) :
    ((roughCells f g κ₁ κ₂ u v N).card:ℝ)*κ₁ ≤ (width N/(lo*a))^4*(hi*a^2/ρ) := by
  have hla : 0 < lo*a := mul_pos s.lo_pos s.a_pos
  have hW := width_pos N
  set S := roughCells f g κ₁ κ₂ u v N
  have hex (k : ℕ) (hk : k ∈ S) : ∃ p q, u ≤ p ∧ p ≤ q ∧ q ≤ v ∧
      cellOf N (prim f p) = k ∧ cellOf N (prim f q) = k ∧ 0 < prim f p ∧ Rough g κ₁ κ₂ p q :=
    (Finset.mem_filter.mp hk).2
  choose! p q h1 h2 h3 h4 h5 h6 h7 using hex
  have hterm : ∀ k ∈ S, κ₁ ≤ (width N/(lo*a))^4*∫ x in Ioc (p k) (q k), g x ^ 2 := by
    intro k hk
    have m1 := (s.mass hf (h1 k hk) (h2 k hk) (h3 k hk)).1
    have c1 := cellOf_mem (N := N) (h6 k hk)
    have c2 := cellOf_mem (N := N) ((h6 k hk).trans_le (hf.mono (h2 k hk)))
    rw [h4 k hk] at c1
    rw [h5 k hk] at c2
    have hd := right_sub_left N k
    have hl : q k - p k ≤ width N/(lo*a) := by
      rw [le_div_iff₀ hla]; linarith [c1.1, c2.2]
    have hl2 : q k - p k ≤ κ₂ := hl.trans (by rw [div_le_iff₀ hla]; linarith)
    have hr := h7 k hk
    unfold Rough at hr
    have hE : 0 ≤ ∫ x in p k..q k, g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall (h2 k hk) fun _ => sq_nonneg _
    have hr' := not_le.mp fun h => hr ⟨h, hl2⟩
    rw [← intervalIntegral.integral_of_le (h2 k hk)]
    refine hr'.le.trans (mul_le_mul_of_nonneg_right ?_ hE)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (h2 k hk)) hl 4
  have hdis : (S : Set ℕ).PairwiseDisjoint fun k => Ioc (p k) (q k) := by
    have key {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
        Disjoint (Ioc (p i) (q i)) (Ioc (p j) (q j)) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      have := cellOf_mono N (hf.mono (hx'.1.le.trans hx.2))
      rw [h4 j hj, h5 i hi] at this
      omega
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key hi hj h
    · exact (key hj hi h).symm
  have hint : IntegrableOn (fun x => g x ^ 2) (Ioc u v) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le s.lt.le).mp (hf.sq u v)
  have hsub (k) (hk : k ∈ S) : Ioc (p k) (q k) ⊆ Ioc u v := Ioc_subset_Ioc (h1 k hk) (h3 k hk)
  have hsum : ∑ k ∈ S, ∫ x in Ioc (p k) (q k), g x ^ 2 ≤ hi*a^2/ρ := by
    rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hdis
      fun k hk => hint.mono_set (hsub k hk)]
    refine le_trans (setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (iUnion₂_subset hsub))) ?_
    rw [← intervalIntegral.integral_of_le s.lt.le]
    exact s.energy
  calc (S.card:ℝ)*κ₁ = ∑ k ∈ S, κ₁ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, (width N/(lo*a))^4*∫ x in Ioc (p k) (q k), g x ^ 2 := Finset.sum_le_sum hterm
    _ = (width N/(lo*a))^4*∑ k ∈ S, ∫ x in Ioc (p k) (q k), g x ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end OracleCount.GridH1

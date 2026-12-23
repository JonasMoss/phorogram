module

public import Budget.PriceCompare
import Mathlib.Tactic

/-! # The comparison with a price, for one block and for all blocks

The knots in the interior of a block are left ends of bins. So over all blocks they are at most as
many as the bins, and the price adds at most θ (|B| + 3N). -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ}

/-- Best scaled loss on block J with the price θ for each bin. -/
def blockP (θ : ℝ) (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N m J : ℕ) : ℝ :=
  SharpRisk.opt (fun i j => blockCost f X N m J i j + θ) m

/-- A knot inside [0,1) is the left end of a bin. -/
theorem knot_start {B : Bins} (hB : FreePartition B) {x : ℝ} (hx : SharpRisk.IsKnot B x)
    (hx1 : x < 1) : ∃ e ∈ B, e.1 = x := by
  obtain ⟨e, he, h | h⟩ := hx
  · exact ⟨e, he, h.symm⟩
  · have hp := hB.proper e he
    obtain ⟨d, hd, h1, h2⟩ := hB.covers x ⟨by linarith, hx1⟩
    rcases hB.sep e he d hd with rfl | h3 | h3
    · linarith
    · exact ⟨d, hd, by linarith⟩
    · linarith

theorem knots_card {B : Bins} (hB : FreePartition B) {K : Finset ℝ} {a b : ℝ} (hb : b ≤ 1)
    (hK : ∀ x ∈ K, SharpRisk.IsKnot B x ∧ a ≤ x ∧ x < b) :
    K.card ≤ (B.filter fun e => a ≤ e.1 ∧ e.1 < b).card := by
  classical
  refine (Finset.card_le_card fun x hx => ?_).trans
    (Finset.card_image_le (f := fun e : ℝ × ℝ => e.1))
  obtain ⟨h1, h2, h3⟩ := hK x hx
  obtain ⟨e, he, rfl⟩ := knot_start hB h1 (h3.trans_le hb)
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h2, h3⟩, rfl⟩

/-- **Block comparison with a price.** -/
theorem block_compareP {θ : ℝ} (hθ : 0 ≤ θ) (hD : Dens f g) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, 0 ≤ X i) {B : Bins} (hB : FreePartition B) {N T k J : ℕ} (hT : 5 ≤ T) (hk : 0 < k)
    (hJ : J < N) {ω R ε η : ℝ} (hb : BlockBounds f X N T k J ω R)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) :
    blockP θ f X N (T*k) J ≤
      (1+3*ε) * (n * ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2) +
      8*T/(ε*η^2)*ω + R + 2*η*n/((N:ℝ)^2*T) * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * ((∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), g x ^ 2) +
        ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, g x ^ 2) +
      θ*((B.filter fun e => (J:ℝ)/N ≤ e.1 ∧ e.1 < ((J:ℝ)+1)/N).card + 3) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hnode (i : ℕ) : node N (T*k) J i = pt ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) i := by
    rw [node, pt]; push_cast; ring
  have he : (J:ℝ)/N + T*(1/((N:ℝ)*T)) = ((J:ℝ)+1)/N := by field_simp
  have S : Setting f g X B T k ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) (1/((N:ℝ)*T)) ε η ω R :=
    { dens := hD, n_pos := hn, obs := hX, part := hB, k_pos := hk, five := hT
      D_pos := by positivity
      unit := by field_simp
      left := by positivity
      right := by
        rw [he, div_le_one hN]; exact_mod_cast hJ
      ε_pos := hε, ε_le := hε1, η_le := hη, fine := hkη
      cell := fun i hi y hy => by
        have h := hb.cell i hi y (by rwa [hnode, hnode])
        rw [hnode, div_le_iff₀ hn', ← le_div_iff₀ (by positivity)] at h
        exact h.trans_eq (by ring)
      base := fun i j hj hij h => by
        have hik : i ≤ T*k := by omega
        have h1 : ∃ b ∈ ({0, k, T*k-k, T*k} : Finset ℕ), i = b ∨ j = b := by
          rcases hij with h | h | h | h
          · exact ⟨_, by simp, Or.inl h⟩
          · exact ⟨k, by simp, Or.inl h⟩
          · exact ⟨T*k-k, by simp, Or.inr h⟩
          · exact ⟨T*k, by simp, Or.inr h⟩
        obtain ⟨b, hbm, h1⟩ := h1
        have h2 := hb.base b hbm i hik j hj h1 h
        have h3 : (0:ℝ) < (j:ℝ)-i := by
          rw [sub_pos]; exact_mod_cast (show i < j by omega)
        rw [hnode, hnode] at h2
        refine le_of_eq_of_le ?_ h2
        field_simp }
  let K := (finite_knots B).toFinset.filter
    fun x => (J:ℝ)/N + 1/((N:ℝ)*T) ≤ x ∧ x ≤ (J:ℝ)/N + T*(1/((N:ℝ)*T)) - 1/((N:ℝ)*T)
  have hK (x : ℝ) : x ∈ K ↔ SharpRisk.IsKnot B x ∧ (J:ℝ)/N + 1/((N:ℝ)*T) ≤ x ∧
      x ≤ (J:ℝ)/N + T*(1/((N:ℝ)*T)) - 1/((N:ℝ)*T) := by simp [K]
  have hu : 0 < 1/((N:ℝ)*T) := by positivity
  have hc : (K.card:ℝ) ≤ (B.filter fun e => (J:ℝ)/N ≤ e.1 ∧ e.1 < ((J:ℝ)+1)/N).card := by
    refine Nat.cast_le.mpr (knots_card hB (by
      rw [div_le_one hN]; exact_mod_cast hJ) fun x hx => ?_)
    obtain ⟨h1, h2, h3⟩ := (hK x).mp hx
    rw [he] at h3
    exact ⟨h1, by linarith, by linarith⟩
  have h := compareP S hθ K hK
  rw [he] at h
  have h1 : blockP θ f X N (T*k) J =
      SharpRisk.opt (cellP θ f X ((J:ℝ)/N) (1/((N:ℝ)*(T*k)))) (T*k) := by
    rw [blockP]; congr 1; ext i j
    rw [blockCost, hnode, hnode, cellP, cellCost]
  rw [h1]
  have e1 : 2*η*n*(1/((N:ℝ)*T))*(T*(1/((N:ℝ)*T))) = 2*η*n/((N:ℝ)^2*T) := by field_simp
  have e2 : 9*(n:ℝ)*(1/((N:ℝ)*T))^2 = 9*n/((N:ℝ)*T)^2 := by field_simp
  have e3 : 3*(1/((N:ℝ)*T)) = 3/((N:ℝ)*T) := by ring
  rw [e1, e2, e3] at h
  have h2 := mul_le_mul_of_nonneg_left hc hθ
  simp only [sqErr, en] at h
  linarith

/-- The block comparison summed over all blocks. The partition is arbitrary. -/
theorem compare_sumP {θ : ℝ} (hθ : 0 ≤ θ) (hD : Dens f g) {ς δ : ℝ}
    (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς)
    {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {N T k : ℕ} (hN : 0 < N)
    (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (hk : 0 < k) {ω R : ℕ → ℝ}
    (hb : ∀ J < N, BlockBounds f X N T k J (ω J) (R J)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) {B : Bins} (hB : FreePartition B) :
    ∑ J ∈ Finset.range N, blockP θ f X N (T*k) J ≤
      (1+3*ε) * (n * histLoss f X B) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) +
      (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * (2*ς) + θ*(B.card + 3*N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hw : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
    refine le_of_eq_of_le ?_ hTδ; field_simp
  have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hJ
  have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast hij
  have h1 := hδ N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by positivity, by
      have := hcell J hJ; rw [add_div] at this; linarith⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith
  have h2 := hδ N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                     rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
  simp only [sub_add_cancel] at h2
  have h3 := Finset.sum_le_sum fun J (hJ : J ∈ Finset.range N) =>
    block_compareP hθ hD hn hX hB hT hk (Finset.mem_range.mp hJ) (hb J (Finset.mem_range.mp hJ))
      hε hε1 hη hkη
  have h4 := sum_blocks hN (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl)
  have h5 := sum_blocks hN (hD.sq 0 1)
  have hstarts : (∑ J ∈ Finset.range N, ((B.filter fun e => (J:ℝ)/N ≤ e.1 ∧
      e.1 < ((J:ℝ)+1)/N).card : ℝ)) ≤ B.card := by
    have h := Threshold.sum_starts (z := fun J : ℕ => (J:ℝ)/N)
      (fun i j hij => by dsimp only; gcongr) N B
    push_cast at h
    exact_mod_cast h
  have hθs := mul_le_mul_of_nonneg_left hstarts hθ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h4, h5, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h3
  refine h3.trans ?_
  have h6 : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h6
  change _ ≤ (1+3*ε) * (n * ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) + _ + _ + _ + _ + _
  linarith

end OracleCount.Budget

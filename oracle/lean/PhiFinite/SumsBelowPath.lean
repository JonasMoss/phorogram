module

public import PhiFinite.SumsNeg
public import PhiFinite.WedgeMove
public import PhiFinite.MixPrice
public import PhiFinite.RoundSum
import Mathlib.Tactic

/-! # Refining one window, on one path

9.11 of `oracle/notes/phi-law-finite.md`, claim (3) of `window_sums`. The window c is coarse. Its
gain is the cost with the window minus the cost without it.

* `firmLen` is the length of the set of all u at which the window is firm.
* `lostGap` is firmLen times the gap, if the path is not quiet or the chain has no mild knot in the
  window.
* `refine_half`: if the path is quiet and has a mild knot in the window, then the gain is at least
  the main term of g and that of -g, up to a tax.
* `refine_path`: the same on every path, with the lost terms on the other side. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The length of the set of all u at which the window is firm. -/
def firmLen (δ e ρ s U Y h : ℝ) (S : Set ℕ) (a N M : ℕ) (g : ℕ → ℝ) : ℝ :=
  volume.real {u | u ∈ Ioo s U ∧ Firm δ e ρ Y h S a N M u g}

/-- The chain has a mild knot in the window. -/
def HasMild (δ e ρ Y : ℝ) (S : Set ℕ) (a N M : ℕ) (g : ℕ → ℝ) : Prop :=
  ∃ i p j, Mild δ ρ Y (chain δ e S M g) a N g i p j

/-- The part of the main term without a mild knot, or on a path that is not quiet. -/
def lostGap (δ e ρ s U Y h : ℝ) (S : Set ℕ) (a N M : ℕ) (g : ℕ → ℝ) : ℝ :=
  open scoped Classical in
  if Quiet δ Y a g ∧ HasMild δ e ρ Y S a N M g then 0 else firmLen δ e ρ s U Y h S a N M g *
    gap a N g

/-- Σ λ over the knots in the window c. -/
def winSpan (δ e : ℝ) (S : Set ℕ) (N M c : ℕ) (g : ℕ → ℝ) : ℝ :=
  knotSum (chain δ e S M g) fun i p j => if p / N = c then δ * ((j:ℝ) - i) else 0

variable {δ e ρ s U Y h x ε : ℝ} {S : Set ℕ} {a N M c : ℕ} {g : ℕ → ℝ}

theorem firmLen_nonneg : 0 ≤ firmLen δ e ρ s U Y h S a N M g := measureReal_nonneg

theorem firmLen_le (hsU : s ≤ U) (hs : 0 ≤ s) : firmLen δ e ρ s U Y h S a N M g ≤ U := by
  refine (measureReal_mono (s₂ := Ioo s U) (sep_subset _ _) (by simp)).trans ?_
  rw [Real.volume_real_Ioo_of_le hsU]; linarith

theorem firmGap_nonneg : 0 ≤ firmLen δ e ρ s U Y h S a N M g * gap a N g :=
  mul_nonneg firmLen_nonneg (loss_nonneg _ _ _ _)

theorem lostGap_nonneg : 0 ≤ lostGap δ e ρ s U Y h S a N M g := by
  unfold lostGap; split_ifs
  · exact le_rfl
  · exact firmGap_nonneg

theorem lostGap_eq (hc : ¬ (Quiet δ Y a g ∧ HasMild δ e ρ Y S a N M g)) :
    lostGap δ e ρ s U Y h S a N M g = firmLen δ e ρ s U Y h S a N M g * gap a N g := by
  rw [lostGap, ite_eq_right hc]

theorem winSpan_nonneg (hδ : 0 < δ) : 0 ≤ winSpan δ e S N M c g := by
  refine knotSum_nonneg fun i p j h1 h2 => ?_
  have h3 : (i:ℝ) ≤ j := Nat.cast_le.2 (h1.2.2.1.trans h2.2.2.1).le
  split_ifs
  · exact mul_nonneg hδ.le (by linarith)
  · exact le_rfl

theorem winSpan_neg : winSpan δ e S N M c (-g) = winSpan δ e S N M c g := by
  rw [winSpan, winSpan, chain_neg]

/-- One knot in the window. -/
theorem winSpan_ge (hδ : 0 < δ) (hN : 0 < N) {i p j : ℕ} (h1 : Next (chain δ e S M g) i p)
    (h2 : Next (chain δ e S M g) p j) (h3 : c*N < p) (h4 : p < c*N + N) :
    δ * ((j:ℝ) - i) ≤ winSpan δ e S N M c g := by
  classical
  have h5 : p / N = c := (Nat.div_eq_iff hN).2 ⟨h3.le, by omega⟩
  unfold winSpan knotSum
  refine le_trans (by simp [h5]) (Finset.single_le_sum (a := (i, p, j)) (fun y hy => ?_)
    (Finset.mem_filter.2 ⟨?_, h1, h2⟩))
  · obtain ⟨-, k1, k2⟩ := Finset.mem_filter.1 hy
    have h3 : (y.1:ℝ) ≤ y.2.2 := Nat.cast_le.2 (k1.2.2.1.trans k2.2.2.1).le
    dsimp only
    split_ifs
    · exact mul_nonneg hδ.le (by linarith)
    · exact le_rfl
  · exact Finset.mem_product.2 ⟨h1.1, Finset.mem_product.2 ⟨h1.2.1, h2.2.1⟩⟩

/-- All windows of T together. -/
theorem winSpan_sum (hδ : 0 < δ) (T : Finset ℕ) :
    ∑ c ∈ T, winSpan δ e S N M c g ≤ 2 * (δ * M) := by
  classical
  have h1 : ∑ c ∈ T, winSpan δ e S N M c g ≤
      knotSum (chain δ e S M g) fun i p j => δ * ((j:ℝ) - i) := by
    unfold winSpan knotSum
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨-, k1, k2⟩ := Finset.mem_filter.1 hy
    have h3 : (y.1:ℝ) ≤ y.2.2 := Nat.cast_le.2 (k1.2.2.1.trans k2.2.2.1).le
    have h4 : 0 ≤ δ * ((y.2.2:ℝ) - y.1) := mul_nonneg hδ.le (by linarith)
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact h4
  refine h1.trans ?_
  rw [knotSum_mul, chain, knotSum_pts]
  have := knotSum_length (finCost δ e (wall δ e S M g) g) M
  nlinarith

/-- There is no mild knot on both sides. -/
theorem mild_one_side (hδ : 0 < δ) (hNρ : δ*N < ρ) (h1 : HasMild δ e ρ Y S a N M g) :
    ¬ HasMild δ e ρ Y S a N M (-g) := by
  rintro ⟨i', p', j', k1, k2, k3, k4, k5, k6, -, -, -, k7⟩
  obtain ⟨i, p, j, h1, h2, h3, h4, h5, h6, -, -, -, h7⟩ := h1
  rw [chain_neg] at k1 k2
  rw [kink_neg] at k7
  have apart {q q' r : ℕ} (l1 : Next (chain δ e S M g) q r) (l2 : q' ∈ chain δ e S M g)
      (l3 : ρ ≤ δ * ((r:ℝ) - q)) (l4 : a < q) (l5 : q' < a + N) : q' ≤ q := by
    refine (l1.2.2.2 q' l2).resolve_right fun l6 => ?_
    have l7 : (r:ℝ) ≤ q + N := by exact_mod_cast (show r ≤ q + N by omega)
    nlinarith
  have hp : p = p' := le_antisymm (apart k2 h1.2.1 k6 k3 h4) (apart h2 k1.2.1 h6 h3 k4)
  subst hp
  rw [← h1.left_eq k1, ← h2.right_eq k2] at k7
  linarith

/-- The gain on a quiet path with a mild knot. -/
theorem refine_half (hδ : 0 < δ) (hN : 0 < N) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hx : 0 < x) (hx1 : x < 1) (hs : 0 < s) (hNρ : δ*N < ρ) {G : ℝ}
    (hG : ∀ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j →
      √δ * (2 * kink δ g i p j * gap (c*N) N g - √e * (δ * ((j:ℝ) - i)) - ε) ≤ G)
    (hK : LevelKnot δ e ρ s U Y h x S (c*N) N M g) (hm : HasMild δ e ρ Y S (c*N) N M g) :
    2*√δ*(1-x) * (firmLen δ e ρ s U Y h S (c*N) N M g * gap (c*N) N g +
        firmLen δ e ρ s U Y h S (c*N) N M (-g) * gap (c*N) N (-g)) ≤
      G + 2*√δ*(lostGap δ e ρ s U Y h S (c*N) N M g + lostGap δ e ρ s U Y h S (c*N) N M (-g)) +
        √δ*((√e + ε/ρ) * winSpan δ e S N M c g) := by
  have hm' := mild_one_side hδ hNρ hm
  rw [lostGap_eq (g := -g) fun h => hm' h.2]
  have b0 := lostGap_nonneg (δ := δ) (e := e) (ρ := ρ) (s := s) (U := U) (Y := Y) (h := h) (S := S)
    (a := c*N) (N := N) (M := M) (g := g)
  have b1 := firmGap_nonneg (δ := δ) (e := e) (ρ := ρ) (s := s) (U := U) (Y := Y) (h := h) (S := S)
    (a := c*N) (N := N) (M := M) (g := -g)
  obtain ⟨i, p, j, hp⟩ := hm
  have h1 := hG i p j hp
  have hκ : 0 < kink δ g i p j := hp.2.2.2.2.2.2.2.2.2
  have hx0 : 0 < 1 - x := by linarith
  -- the firm levels are below κ/(1-x)
  have h2 : (1-x) * firmLen δ e ρ s U Y h S (c*N) N M g ≤ kink δ g i p j := by
    have hz : 0 ≤ kink δ g i p j/(1-x) := by positivity
    have h3 : firmLen δ e ρ s U Y h S (c*N) N M g ≤ volume.real (Icc 0 (kink δ g i p j/(1-x))) := by
      refine measureReal_mono (fun u hu => ⟨by linarith [hu.1.1], ?_⟩) (by simp)
      rw [le_div_iff₀ hx0]
      linarith [(hK i p j hp u hu.1).2 hu.2]
    rw [Real.volume_real_Icc_of_le hz, sub_zero, le_div_iff₀ hx0] at h3
    linarith
  have h4 : 0 ≤ gap (c*N) N g := loss_nonneg _ _ _ _
  have h5 := mul_le_mul_of_nonneg_right h2 h4
  -- the tax
  have h6 : √e * (δ * ((j:ℝ) - i)) + ε ≤ (√e + ε/ρ) * winSpan δ e S N M c g := by
    have h7 := winSpan_ge hδ hN hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    have h8 : ρ ≤ δ * ((j:ℝ) - i) := by
      have k1 := hp.2.2.2.2.1
      have k2 : (p:ℝ) ≤ j := Nat.cast_le.2 hp.2.1.2.2.1.le
      nlinarith
    have h9 : ε = ε/ρ*ρ := by field_simp
    have h10 : 0 ≤ ε/ρ := by positivity
    calc _ ≤ √e * (δ * ((j:ℝ) - i)) + ε/ρ * (δ * ((j:ℝ) - i)) := by
          have := mul_le_mul_of_nonneg_left h8 h10
          linarith
      _ = (√e + ε/ρ) * (δ * ((j:ℝ) - i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  have hd : 0 < √δ := Real.sqrt_pos.2 hδ
  have h7 := mul_le_mul_of_nonneg_left h6 hd.le
  have h8 := mul_le_mul_of_nonneg_left h5 hd.le
  have h9 := mul_nonneg hd.le b0
  have h10 := mul_nonneg hx.le (mul_nonneg hd.le b1)
  linarith

/-- **The gain of one window on one path.** -/
theorem refine_path (hδ : 0 < δ) (hN : 0 < N) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hx : 0 < x) (hx1 : x < 1) (hs : 0 < s) (hNρ : δ*N < ρ) {G : (ℕ → ℝ) → ℝ}
    (hG0 : ∀ g, 0 ≤ G g) (hGn : ∀ g, G (-g) = G g)
    (hG : ∀ g i p j, Quiet δ Y (c*N) g → Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j →
      √δ * (2 * kink δ g i p j * gap (c*N) N g - √e * (δ * ((j:ℝ) - i)) - ε) ≤ G g)
    (hK : ∀ g, Quiet δ Y (c*N) g → LevelKnot δ e ρ s U Y h x S (c*N) N M g) (g : ℕ → ℝ) :
    2*√δ*(1-x) * (firmLen δ e ρ s U Y h S (c*N) N M g * gap (c*N) N g +
        firmLen δ e ρ s U Y h S (c*N) N M (-g) * gap (c*N) N (-g)) ≤
      G g + 2*√δ*(lostGap δ e ρ s U Y h S (c*N) N M g + lostGap δ e ρ s U Y h S (c*N) N M (-g)) +
        √δ*((√e + ε/ρ) * winSpan δ e S N M c g) := by
  by_cases h1 : Quiet δ Y (c*N) g ∧ HasMild δ e ρ Y S (c*N) N M g
  · exact refine_half hδ hN hρ hε hx hx1 hs hNρ (fun i p j => hG g i p j h1.1) (hK g h1.1) h1.2
  by_cases h2 : Quiet δ Y (c*N) (-g) ∧ HasMild δ e ρ Y S (c*N) N M (-g)
  · have h3 := refine_half hδ hN hρ hε hx hx1 hs hNρ (fun i p j => hG (-g) i p j h2.1)
      (hK (-g) h2.1) h2.2
    rw [neg_neg, winSpan_neg, hGn] at h3
    linarith
  rw [lostGap_eq h1, lostGap_eq h2]
  have b1 := firmGap_nonneg (δ := δ) (e := e) (ρ := ρ) (s := s) (U := U) (Y := Y) (h := h) (S := S)
    (a := c*N) (N := N) (M := M) (g := g)
  have b2 := firmGap_nonneg (δ := δ) (e := e) (ρ := ρ) (s := s) (U := U) (Y := Y) (h := h) (S := S)
    (a := c*N) (N := N) (M := M) (g := -g)
  have b3 := winSpan_nonneg (e := e) (S := S) (N := N) (M := M) (c := c) (g := g) hδ
  have b4 : 0 ≤ √δ*((√e + ε/ρ) * winSpan δ e S N M c g) := by positivity
  have b5 := mul_nonneg hx.le (mul_nonneg (Real.sqrt_nonneg δ) (add_nonneg b1 b2))
  linarith [hG0 g]

end OracleCount.PhiFinite

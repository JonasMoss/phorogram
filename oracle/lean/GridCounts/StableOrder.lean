module
public import GridCounts.StableOpenCross
import Mathlib.Tactic

/-! # Order along one bin without crossings

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Track the signed height difference from the left endpoint to
each intervening knot of the rival polygon and then to the right
endpoint. The sign convention reverses at changes of polygon.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def aboveAt (W : ℝ → ℝ) (h σ p : ℝ) (y : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ n < m, y n < p ∧ p < y (n+1) ∧ h < σ*(W p - splitChord W p (y n) (y (n+1)))

def aboveBin (W : ℝ → ℝ) (h σ a b : ℝ) (y : ℕ → ℝ) (m : ℕ) : Prop :=
  aboveAt W h σ a y m ∧ aboveAt W h σ b y m ∧
    ∀ n ≤ m, a < y n → y n < b → h < -σ*(W (y n) - splitChord W (y n) a b)

variable {S : Set ℝ} {l r a b h σ u v : ℝ} {W : ℝ → ℝ} {y : ℕ → ℝ} {m : ℕ}

private theorem order_same (hh : 0 < h) (hσ : |σ| = (1:ℝ)) (hu : h < σ*u)
    (hv : h < |v|) (hp : 0 < u*v) : h < σ*v := by
  have he : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have ht : 0 < σ*u*(σ*v) := by rw [mul_mul_mul_comm,← sq,he,one_mul]; exact hp
  have hpos := pos_of_mul_pos_right ht (hh.trans hu).le
  rwa [← abs_of_pos hpos,abs_mul,hσ,one_mul]

private theorem order_swap (hh : 0 < h) (hσ : |σ| = (1:ℝ)) (hu : h < σ*u)
    (hv : h < |v|) (hp : u*v < 0) : h < -σ*v := by
  rw [neg_mul,← mul_neg]
  exact order_same hh hσ hu (by rwa [abs_neg]) (by rw [mul_neg]; exact neg_pos.mpr hp)

theorem Route.aboveBin (hy : Route S l r y m) (hab : a < b) (hh : 0 < h) (hσ : |σ| = (1:ℝ))
    (ha : aboveAt W h σ a y m)
    (hb : ∃ k < m, y k < b ∧ b < y (k+1) ∧ h < |W b - splitChord W b (y k) (y (k+1))|)
    (hc : ∀ n < m, ¬ openCross W a b (y n) (y (n+1)))
    (hv : ∀ n ≤ m, a < y n → y n < b → h < |W (y n) - splitChord W (y n) a b|) :
    aboveBin W h σ a b y m := by
  refine ⟨ha,?_⟩
  obtain ⟨i,hi,hil,hir,hi'⟩ := ha
  have unique (n : ℕ) (hn : n < m) (hl : y n ≤ a) (hr : a < y (n+1)) : n = i := by
    have h₁ := (hy.mono.lt_iff_lt hn.le hi).mp (hl.trans_lt hir)
    have h₂ := (hy.mono.lt_iff_lt hi.le hn).mp (hil.trans hr)
    omega
  have hσ' : |-σ| = 1 := by rwa [abs_neg]
  have along : ∀ n ≤ m, a < y n → y n < b → h < -σ*(W (y n) - splitChord W (y n) a b) := by
    intro n
    induction n with
    | zero =>
      intro _ hl _
      exact (hl.not_ge ((hy.mono.monotoneOn (Nat.zero_le _) hi.le (Nat.zero_le i)).trans hil.le)).elim
    | succ n ih =>
      intro hn hl hr
      have hm := hv _ hn hl hr
      by_cases hna : a < y n
      · have hstep := hy.inc n hn
        have hs := ih (Nat.le_of_succ_le hn) hna (hstep.trans hr)
        exact order_same hh hσ' hs hm (lt_of_not_ge fun hp =>
          hc n hn (Or.inr (Or.inr (Or.inl ⟨hna,hstep,hr,hp⟩))))
      · obtain rfl := unique n hn (le_of_not_gt hna) hl
        exact order_swap hh hσ hi' hm (lt_of_not_ge fun hp =>
          hc _ hn (Or.inr (Or.inl ⟨hil,hir,hr,hp⟩)))
  refine ⟨?_,along⟩
  obtain ⟨k,hk,hkl,hkr,hk'⟩ := hb
  refine ⟨k,hk,hkl,hkr,?_⟩
  by_cases hka : a < y k
  · have hs := along k hk.le hka hkl
    rw [← neg_neg σ]
    exact order_swap hh hσ' hs hk' (lt_of_not_ge fun hp =>
      hc k hk (Or.inl ⟨hka,hkl,hkr,hp⟩))
  · obtain rfl := unique k hk (le_of_not_gt hka) (hab.trans hkr)
    exact order_same hh hσ hi' hk' (lt_of_not_ge fun hp =>
      hc _ hk (Or.inr (Or.inr (Or.inr ⟨hil,hab,hkr,hp⟩))))

end OracleCount.GridCone

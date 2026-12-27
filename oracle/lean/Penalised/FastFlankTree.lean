module
public import Penalised.FastFlankWave
import Mathlib.Tactic

/-! One constant and all dyadic midpoint innovations per cell, with exact mesh endpoints. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankTree
open Real Set RefreshFrame FlankWave
open scoped Classical

abbrev Node (K : ℕ) := Σ i : Fin K, Fin (2^i.val)
abbrev Label (n K : ℕ) := Fin n × Option (Node K)
def depth {n K : ℕ} (u : Label n K) := match u.2 with
  | none => 0
  | some v => v.1.val+1

variable {n K m : ℕ} (c : Fin n) (i : Fin K)

def width (i : Fin K) := 2^(K-i.val)
def half (i : Fin K) := 2^(K-i.val-1)
def base (K : ℕ) (c : Fin n) := c.val*2^K
def start (c : Fin n) (i : Fin K) (j : Fin (2^i.val)) := base K c + j.val*width i

theorem card (n K : ℕ) : Fintype.card (Label n K) = n * 2^K := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun a => 2^a) K]
  simpa using congrArg (fun x => n*x) (geom_sum_mul_add (1:ℕ) K)

theorem two : 2 * half i = width i := by
  unfold half width
  rw [← pow_succ',show K-i.val-1+1 = K-i.val by omega]

theorem divides : width i ∣ 2^K := pow_dvd_pow 2 (Nat.sub_le ..)

theorem tile : 2^i.val * width i = 2^K := by
  unfold width
  rw [← pow_add,Nat.add_sub_of_le i.isLt.le]

theorem finer {k : Fin K} (h : k < i) : width i ∣ half k := by
  have : k.val < i.val := h
  exact pow_dvd_pow 2 (by omega)

variable (j : Fin (2^i.val))

theorem aligned : width i ∣ start c i j :=
  dvd_add (dvd_mul_of_dvd_right (divides i) _) (dvd_mul_left _ _)

theorem cell_end (K : ℕ) (hm : m = n * 2^K) : base K c + 2^K ≤ m := by
  rw [hm,base,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ c.isLt

theorem fits : start c i j + width i ≤ base K c + 2^K := by
  rw [start,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ j.isLt).trans_eq (tile i)) _

theorem inside (hm : m = n * 2^K) : start c i j + 2*half i ≤ m := by
  rw [two]
  exact (fits c i j).trans (cell_end c K hm)

theorem begins : base K c ≤ start c i j := Nat.le_add_right _ _

theorem separated {d : Fin n} (h : c < d) (K : ℕ) : base K c + 2^K ≤ base K d := by
  rw [base,base,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem distinct {k : Fin (2^i.val)} (h : j < k) :
    start c i j + 2*half i ≤ start c i k := by
  rw [two,start,start,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def vector (m : ℕ) (u : Label n K) : Space m := match u.2 with
  | none => flat m (base K u.1) (2^K)
  | some ⟨a,b⟩ => wave m (start u.1 a b) (half a)

theorem support (m : ℕ) (u : Label n K) : On (vector m u) (base K u.1) (2^K) := by
  rcases u with ⟨c,_|⟨i,j⟩⟩
  · exact flat_on m (base K c) (2^K)
  intro k hk
  obtain ⟨h₁,h₂⟩ := wave_on m (start c i j) (half i) k hk
  rw [two] at h₂
  exact ⟨(begins c i j).trans h₁,h₂.trans_le (fits c i j)⟩

theorem nonzero (hm : m = n * 2^K) (u : Label n K) : vector m u ≠ 0 := by
  rcases u with ⟨c,_|⟨i,j⟩⟩
  · exact flat_ne (by positivity) (cell_end c K hm)
  exact wave_ne (show 0 < half i by unfold half; positivity) (inside c i j hm)

end OracleCount.Penalised.Extreme.Fast.FlankTree

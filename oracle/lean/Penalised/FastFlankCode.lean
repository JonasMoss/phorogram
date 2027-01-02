module
public import Penalised.FastFlankSite
import Mathlib.Tactic

/-! Each retained detail maps injectively to one counted site or one of the 2q untested slots. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankCode
open Real Set FlankTree FlankSite
open scoped Classical

variable {K J : ℕ}

def level (J : ℕ) : Option (Node K) → Option (Fin J)
  | none => none
  | some ⟨a,_⟩ => if h : height a < J then some ⟨height a,h⟩ else none

def index (J : ℕ) : Option (Node K) → ℕ
  | none => 0
  | some ⟨a,b⟩ => if height a < J then b.val else 2^a.val + b.val

theorem bound (a : Fin K) (b : Fin (2^a.val)) (ha : ¬ height a < J) :
    2^a.val + b.val < 2*2^(K-J) := by
  unfold height at ha
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show a.val ≤ K-J by omega)
  omega

theorem sites (hJ : J ≤ K) (a : Fin K) (ha : height a < J) :
    2^(K-J) * SurvivalDyadic.steps J (height a) = 2^a.val := by
  unfold SurvivalDyadic.steps
  rw [← pow_add]
  congr 1
  unfold height at *
  omega

theorem recover {u v : Option (Node K)} (he : level J u = level J v) (hi : index J u = index J v) :
    u = v := by
  rcases u with _|⟨a,b⟩ <;> rcases v with _|⟨c,d⟩
  · rfl
  · by_cases h : height c < J
    · simp [level,h] at he
    have hp : 0 < 2^c.val := by positivity
    simp only [index,h,ite_false] at hi
    omega
  · by_cases h : height a < J
    · simp [level,h] at he
    have hp : 0 < 2^a.val := by positivity
    simp only [index,h,ite_false] at hi
    omega
  have hac : a = c := by
    apply Fin.ext
    by_cases h : height a < J <;> by_cases h' : height c < J
    · simp [level,h,h'] at he
      unfold height at he
      omega
    · simp [level,h,h'] at he
    · simp [level,h,h'] at he
    simp only [index,h,h',ite_false] at hi
    rcases lt_trichotomy a.val c.val with hl|hl|hl
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hl)
      rw [pow_succ] at hh
      omega
    · exact hl
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hl)
    rw [pow_succ] at hh
    omega
  subst c
  have hbd : b = d := by
    apply Fin.ext
    simp only [index] at hi
    split_ifs at hi <;> omega
  rw [hbd]

end OracleCount.Penalised.Extreme.Fast.FlankCode

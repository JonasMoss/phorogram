module
public import Penalised.FastFlankRefresh
import Mathlib.Tactic

/-! Raw constant and midpoint columns on a finite mesh. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankWave
open Real Set RefreshFrame
open scoped Classical

variable {m s h a b q : ℕ}

def strip (s h i : ℕ) : ℝ := if s ≤ i ∧ i < s+h then 1 else 0

def flat (m s h : ℕ) : Space m := WithLp.toLp 2 fun i : Fin m => strip s h i.val
def wave (m s h : ℕ) : Space m := flat m s h - flat m (s+h) h

def On (v : Space m) (s h : ℕ) := ∀ i : Fin m, v i ≠ 0 → s ≤ i.val ∧ i.val < s+h

theorem strip_sum (he : s+h ≤ m) : ∑ i : Fin m, flat m s h i = h := by
  change ∑ i : Fin m, strip s h i.val = h
  rw [Fin.sum_univ_eq_sum_range (strip s h)]
  have heq : (Finset.range m).filter (fun i => s ≤ i ∧ i < s+h) = Finset.Ico s (s+h) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  unfold strip
  rw [← Finset.sum_filter,heq]
  simp

theorem total (he : s+2*h ≤ m) : ∑ i : Fin m, wave m s h i = 0 := by
  simp only [wave,WithLp.ofLp_sub,Pi.sub_apply,Finset.sum_sub_distrib]
  rw [strip_sum (by omega : s+h ≤ m),strip_sum (by omega : s+h+h ≤ m),sub_self]

theorem flat_on (m s h : ℕ) : On (flat m s h) s h := by
  intro i hi
  exact of_not_not fun hn => hi (ite_eq_right hn)

theorem wave_on (m s h : ℕ) : On (wave m s h) s (2*h) := by
  intro i hi
  by_contra hn
  have h₁ : flat m s h i = 0 := of_not_not fun hh => hn (by have := flat_on _ _ _ i hh; omega)
  have h₂ : flat m (s+h) h i = 0 := of_not_not fun hh => hn (by have := flat_on _ _ _ i hh; omega)
  exact hi (sub_eq_zero.mpr (h₁.trans h₂.symm))

theorem flat_ne (hh : 0 < h) (he : s+h ≤ m) : flat m s h ≠ 0 := by
  intro h'
  let i : Fin m := ⟨s,by omega⟩
  have hi : strip s h s = 0 := congrArg (fun v : Space m => v i) h'
  simp [strip,hh] at hi

theorem wave_ne (hh : 0 < h) (he : s+2*h ≤ m) : wave m s h ≠ 0 := by
  intro h'
  let i : Fin m := ⟨s,by omega⟩
  have hi : strip s h s - strip (s+h) h s = 0 := congrArg (fun v : Space m => v i) h'
  simp [strip,hh,Nat.not_le_of_lt (show s < s+h by omega)] at hi

theorem apart (hs : q ∣ s) (ha : q ∣ a) (hlt : s < a) : s+q ≤ a := by
  have he := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub ha hs)
  omega

theorem const (hs : q ∣ s) (ha : q ∣ a) (hb : q ∣ b)
    {i : ℕ} (hi : s ≤ i ∧ i < s+q) : strip a b i = strip a b s := by
  have h₁ := apart hs ha
  have h₂ := apart hs (dvd_add ha hb)
  unfold strip
  split_ifs <;> first | rfl | omega

theorem disjoint {v w : Space m} (hv : On v s h) (hw : On w a b)
    (he : s+h ≤ a ∨ a+b ≤ s) : inner ℝ v w = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : v i = 0
  · simp [hi]
  have hj : w i = 0 := of_not_not fun hn => by have := hv i hi; have := hw i hn; omega
  simp [hj]

theorem orthogonal {v : Space m} (he : s+2*h ≤ m) {c : ℝ}
    (hc : ∀ i : Fin m, s ≤ i.val ∧ i.val < s+2*h → v i = c) :
    inner ℝ (wave m s h) v = 0 := by
  rw [PiLp.inner_apply]
  refine Eq.trans (Finset.sum_congr rfl (g := fun i => c * wave m s h i) ?_) ?_
  · intro i _
    by_cases hi : wave m s h i = 0
    · simp [hi]
    rw [hc i (wave_on _ _ _ i hi)]
    simp
  rw [← Finset.mul_sum,total he,mul_zero]

end OracleCount.Penalised.Extreme.Fast.FlankWave

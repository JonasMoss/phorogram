module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Sums over the numbers of observations in the cells

`tot M r φ` is the sum of φ(c)/(c₁!…c_M!) over all lists c of M numbers with sum r. If r uniform
observations fall into M equal cells, the mean of φ of the cell counts is r!/M^r times `tot M r φ`.

* `tot_one`: the total weight is M^r/r!.
* `tot_split`, `tot_cut`: the first M cells and the others.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

/-- The sum of φ(c)/∏cᵢ! over the lists c of M numbers with sum r. -/
def tot : ℕ → ℕ → (List ℕ → ℝ) → ℝ
  | 0, r, φ => if r = 0 then φ [] else 0
  | M+1, r, φ => ∑ c ∈ range (r+1), 1/(c.factorial : ℝ) * tot M (r-c) fun l => φ (c :: l)

variable {M N r : ℕ} {φ ψ : List ℕ → ℝ}

theorem tot_congr (h : ∀ l : List ℕ, l.length = M → l.sum = r → φ l = ψ l) :
    tot M r φ = tot M r ψ := by
  induction M generalizing r φ ψ with
  | zero =>
    simp only [tot]; split_ifs with h0
    · exact h [] rfl (by simp [h0])
    · rfl
  | succ M ih =>
    refine sum_congr rfl fun c hc => ?_
    rw [ih fun l h1 h2 => h (c :: l) (by simp [h1]) ?_]
    have := mem_range.mp hc
    rw [List.sum_cons, h2]; omega

theorem tot_mono (h : ∀ l : List ℕ, l.length = M → l.sum = r → φ l ≤ ψ l) :
    tot M r φ ≤ tot M r ψ := by
  induction M generalizing r φ ψ with
  | zero =>
    simp only [tot]; split_ifs with h0
    · exact h [] rfl (by simp [h0])
    · rfl
  | succ M ih =>
    refine sum_le_sum fun c hc => ?_
    refine mul_le_mul_of_nonneg_left (ih fun l h1 h2 => h (c :: l) (by simp [h1]) ?_) (by positivity)
    have := mem_range.mp hc
    rw [List.sum_cons, h2]; omega

theorem tot_add : tot M r (fun l => φ l + ψ l) = tot M r φ + tot M r ψ := by
  induction M generalizing r φ ψ with
  | zero => simp only [tot]; split_ifs <;> simp
  | succ M ih => simp only [tot]; rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => by rw [ih, mul_add]

theorem tot_mul (a : ℝ) : tot M r (fun l => a * φ l) = a * tot M r φ := by
  induction M generalizing r φ with
  | zero => simp only [tot]; split_ifs <;> simp
  | succ M ih => simp only [tot]; rw [mul_sum]; exact sum_congr rfl fun c _ => by rw [ih]; ring

theorem tot_zero : tot M r (fun _ => 0) = 0 := by
  have := tot_mul (M := M) (r := r) (φ := fun _ => 0) 0
  simpa using this

theorem tot_sum {ι : Type*} (s : Finset ι) (φ : ι → List ℕ → ℝ) :
    tot M r (fun l => ∑ i ∈ s, φ i l) = ∑ i ∈ s, tot M r (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tot_zero]
  | insert a s ha ih => simp only [sum_insert ha]; rw [tot_add, ih]

theorem tot_sub : tot M r (fun l => φ l - ψ l) = tot M r φ - tot M r ψ := by
  have := tot_add (M := M) (r := r) (φ := fun l => φ l - ψ l) (ψ := ψ)
  simp only [sub_add_cancel] at this; linarith

theorem tot_nonneg (h : ∀ l, 0 ≤ φ l) : 0 ≤ tot M r φ := by
  rw [← tot_zero (M := M) (r := r)]; exact tot_mono fun l _ _ => h l

/-- The binomial theorem, divided by r!. -/
theorem binom_div (a b : ℝ) (r : ℕ) : ∑ c ∈ range (r+1),
    a^c/(c.factorial:ℝ) * (b^(r-c)/((r-c).factorial:ℝ)) = (a+b)^r/(r.factorial:ℝ) := by
  rw [add_pow, sum_div]
  refine sum_congr rfl fun c hc => ?_
  have hc' : c ≤ r := by have := mem_range.mp hc; omega
  have h1 : ((r.choose c : ℕ) : ℝ) = r.factorial/(c.factorial * (r-c).factorial) := by
    rw [Nat.choose_eq_factorial_div_factorial hc', Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hc')
      (by positivity)]; push_cast; rfl
  rw [h1]; have := r.factorial_pos; field_simp

theorem tot_one (M r : ℕ) : tot M r (fun _ => 1) = (M:ℝ)^r/r.factorial := by
  induction M generalizing r with
  | zero => simp only [tot]; split_ifs with h <;> simp [h]
  | succ M ih =>
    simp only [tot, ih]
    have := binom_div 1 M r
    simp only [one_pow] at this
    rw [this]; push_cast; ring

/-- The first M cells and the last N cells. -/
theorem tot_split (M N r : ℕ) (φ : List ℕ → ℝ) : tot (M+N) r φ =
    ∑ h ∈ range (r+1), tot M h fun l => tot N (r-h) fun l' => φ (l ++ l') := by
  induction M generalizing r φ with
  | zero =>
    rw [sum_eq_single 0]
    · simp [tot]
    · intro h _ h0; simp [tot, h0]
    · simp
  | succ M ih =>
    rw [show M+1+N = M+N+1 by ring]
    simp only [tot, ih, List.cons_append, mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun p => ⟨p.1+p.2, p.1⟩) (fun p => ⟨p.2, p.1-p.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
    · rintro ⟨a, b⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
    · rintro ⟨a, b⟩ h; simp
    · rintro ⟨a, b⟩ h; simp only [mem_sigma, mem_range] at h ⊢
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
    · rintro ⟨a, b⟩ h
      simp only [Nat.add_sub_cancel_left, Nat.sub_sub]

theorem tot_cut (M N r : ℕ) (φ ψ : List ℕ → ℝ) :
    tot (M+N) r (fun l => φ (l.take M) * ψ (l.drop M)) =
      ∑ h ∈ range (r+1), tot M h φ * tot N (r-h) ψ := by
  rw [tot_split]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_comm, ← tot_mul]
  refine tot_congr fun l h1 _ => ?_
  rw [← h1, mul_comm, ← tot_mul]
  exact tot_congr fun l' _ _ => by simp

end OracleCount.WeakTrend

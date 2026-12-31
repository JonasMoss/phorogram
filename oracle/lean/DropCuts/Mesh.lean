module
public import DropCuts.Basic
public import SharpRisk.Basic
import Mathlib.Tactic

/-! Deterministic part: chains on a mesh are followed by cuts near the mesh, and pieces are put together. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.DropCuts
open Penalised.Local BestWidth SharpRisk

variable {W : Path} {S : Set ℝ} {F : Bin → ℝ}

/-- Put pieces between neighbouring good places together. -/
theorem stitch {pos Z : ℕ → ℝ} {P : ℕ → Prop} (h0 : P 0) (hZ : ∀ j, 0 ≤ Z j) (N : ℕ)
    (step : ∀ j i, j < i → i ≤ N → P j → P i → (∀ a, j < a → a < i → ¬P a) →
      ∃ l, On S (pos j) (pos i) l ∧ total F l ≤ Z j) :
    ∀ i ≤ N, P i → ∃ l, On S (pos 0) (pos i) l ∧ total F l ≤ ∑ j ∈ Finset.range i, Z j := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hP
    rcases Nat.eq_zero_or_pos i with rfl|hpos
    · exact ⟨[],.nil _,by simp [total]⟩
    set j := Nat.findGreatest P (i-1)
    have hj : j ≤ i-1 := Nat.findGreatest_le _
    have hPj : P j := Nat.findGreatest_spec (P := P) (Nat.zero_le _) h0
    have hn (a : ℕ) (h1 : j < a) (h2 : a < i) : ¬P a := Nat.findGreatest_is_greatest h1 (by omega)
    obtain ⟨l,g1,g2⟩ := ih j (by omega) (by omega) hPj
    obtain ⟨m,k1,k2⟩ := step j i (by omega) hi hPj hP hn
    refine ⟨l++m,g1.append k1,?_⟩
    rw [total_append]
    have : ∑ a ∈ Finset.range (j+1), Z a ≤ ∑ a ∈ Finset.range i, Z a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun a _ _ => hZ a
    rw [Finset.sum_range_succ] at this
    linarith

theorem follow {σ : ℕ → ℝ} {m : ℕ} (hσ : ∀ a b, a < b → b ≤ m → σ a < σ b) (hS : ∀ a, 1 ≤ a → a ≤ m → σ a ∈ S) :
    ∀ n ≤ m, ∃ l, On S (σ 0) (σ n) l ∧ total F l = opt (fun a b => F (σ a,σ b)) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl|hpos
    · exact ⟨[],.nil _,by simp [total,opt_zero]⟩
    obtain ⟨i,hi,he⟩ := opt_eq (fun a b => F (σ a,σ b)) hpos
    obtain ⟨l,g1,g2⟩ := ih i hi (by omega)
    refine ⟨l++[(σ i,σ n)],g1.append (.single (hσ i n hi hn) (hS n hpos hn)),?_⟩
    rw [total_append,he,g2]; simp [total]

theorem opt_affine (c : ℕ → ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    opt (fun a b => A*c a b+B) n ≤ A*opt c n+n*B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hpos
    · simp [opt_zero]
    obtain ⟨i,hi,he⟩ := opt_eq c hpos
    have h1 := opt_le (fun a b => A*c a b+B) hi
    have h2 := ih i hi
    have h3 : ((i:ℝ)+1)*B ≤ n*B := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hB
    rw [he]; nlinarith

/-- Moving both ends of a bin a little changes its risk a little. -/
theorem risk_near {a b x y h D ω θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (hh : 0 < h) (hD : D ≤ θ*h)
    (hω : 4*ω^2*(1+1/θ) ≤ θ*((1-θ)*h)) (hω0 : 0 ≤ ω)
    (hab : a+h ≤ b) (hx : a ≤ x) (hx' : x ≤ a+D) (hy : b ≤ y) (hy' : y ≤ b+D)
    (hW : |W x-W a| ≤ ω) (hW' : |W y-W b| ≤ ω) :
    risk W 1 (x,y) ≤ (1+4*θ)*risk W 1 (a,b)+θ := by
  have hg : 0 < b-a := by linarith
  have hgh : θ*h ≤ θ*(b-a) := by gcongr; linarith
  have l1 : y-x ≤ (1+θ)*(b-a) := by linarith
  have l2 : (1-θ)*(b-a) ≤ y-x := by linarith
  have l0 : 0 < (1-θ)*(b-a) := mul_pos (by linarith) hg
  obtain ⟨w1,w2⟩ := abs_le.mp hW
  obtain ⟨w3,w4⟩ := abs_le.mp hW'
  set e := (W y-W b)-(W x-W a)
  have he : e^2 ≤ 4*ω^2 := by
    have : |e| ≤ 2*ω := abs_le.mpr ⟨by simp only [e]; linarith,by simp only [e]; linarith⟩
    calc e^2 = |e|^2 := (sq_abs e).symm
      _ ≤ (2*ω)^2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by ring
  have c1 : (y-x)^3 ≤ (1+4*θ)*(b-a)^3 := by
    calc (y-x)^3 ≤ ((1+θ)*(b-a))^3 := pow_le_pow_left₀ (by linarith) l1 3
      _ = (1+θ)^3*(b-a)^3 := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg θ,mul_pos hθ hθ]
  have c2 : (W y-W x)^2 ≤ (1+θ)*(W b-W a)^2+(1+1/θ)*(4*ω^2) := by
    have s1 : W y-W x = (W b-W a)+e := by simp only [e]; ring
    have s2 : 0 ≤ (θ*(W b-W a)-e)^2/θ := by positivity
    have s3 : (θ*(W b-W a)-e)^2/θ = θ*(W b-W a)^2-2*(W b-W a)*e+e^2/θ := by field_simp; ring
    have s4 : (1+1/θ)*e^2 ≤ (1+1/θ)*(4*ω^2) := by gcongr
    have s5 : (1+1/θ)*e^2 = e^2+e^2/θ := by ring
    rw [s1]; nlinarith
  have c3 : (W y-W x)^2/(y-x) ≤ (1+4*θ)*((W b-W a)^2/(b-a))+θ := by
    calc (W y-W x)^2/(y-x) ≤ ((1+θ)*(W b-W a)^2+(1+1/θ)*(4*ω^2))/((1-θ)*(b-a)) := by gcongr
      _ = (1+θ)/(1-θ)*((W b-W a)^2/(b-a))+(1+1/θ)*(4*ω^2)/((1-θ)*(b-a)) := by
          have : (1-θ) ≠ 0 := by linarith
          field_simp
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_
          · rw [div_le_iff₀ (by linarith)]; nlinarith
          · rw [div_le_iff₀ l0]
            have : θ*((1-θ)*h) ≤ θ*((1-θ)*(b-a)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hθ.le
            linarith
  simp only [risk,Penalised.Local.bias,noise,one_pow,one_mul]
  linarith

/-- The risks between the points a₀+ah, a₀+bh. -/
def meshRisk (W : Path) (h a₀ : ℝ) (a b : ℕ) : ℝ := risk W 1 (a₀+a*h,a₀+b*h)

/-- **A good block.** With a cut near each mesh point the best chain on the mesh can be followed. -/
theorem good_block {h D ω θ a₀ : ℝ} {m : ℕ} {σ : ℕ → ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (hh : 0 < h) (hD : D ≤ θ*h)
    (hω : 4*ω^2*(1+1/θ) ≤ θ*((1-θ)*h)) (hω0 : 0 ≤ ω)
    (h1 : ∀ a ≤ m, a₀+a*h ≤ σ a ∧ σ a ≤ a₀+a*h+D ∧ |W (σ a)-W (a₀+a*h)| ≤ ω)
    (hS : ∀ a, 1 ≤ a → a ≤ m → σ a ∈ S) :
    ∃ l, On S (σ 0) (σ m) l ∧ total (risk W 1) l ≤ (1+4*θ)*opt (meshRisk W h a₀) m+m*θ := by
  have gap (a b : ℕ) (hab : a < b) : a₀+a*h+h ≤ a₀+b*h := by
    have : ((a:ℝ)+1)*h ≤ b*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh.le
    linarith
  obtain ⟨l,g1,g2⟩ := follow (F := risk W 1) (S := S) (σ := σ) (m := m) (fun a b hab hb => by
    have := gap a b hab
    have := (h1 a (by omega)).2.1
    have := (h1 b hb).1
    nlinarith) hS m le_rfl
  refine ⟨l,g1,g2.trans_le ((opt_mono fun a b hab hb => ?_).trans (opt_affine (meshRisk W h a₀) (by linarith) hθ.le m))⟩
  obtain ⟨p1,p2,p3⟩ := h1 a (by omega)
  obtain ⟨q1,q2,q3⟩ := h1 b hb
  exact risk_near hθ hθ' hh hD hω hω0 (gap a b hab) p1 p2 q1 q2 p3 q3

end OracleCount.DropCuts

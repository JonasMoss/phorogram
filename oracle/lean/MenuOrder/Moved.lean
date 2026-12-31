import MenuOrder.Knots
import MenuOrder.Cells
import SharpRisk.KnotStep

/-! # Chains of grid points moved to allowed knots

A chain of points of the grid with N cells is moved by a map ρ, so that ρ(k)/N is an allowed knot.
This bounds the least loss with allowed knots (`menu_chain`). Lengths are in units of cells: `noiAt`,
`levAt` and `sqAt` are the sums of `noi`, of `lev` and n ∫ f² up to the place p/N. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {c : ℕ → ℕ → ℝ} {a b p : ℝ}

def noiAt (f : ℝ → ℝ) (X : Fin n → ℝ) (N : ℕ) (p : ℝ) : ℝ := dev f X 0 (p/N) / nu n N
def levAt (f : ℝ → ℝ) (n N : ℕ) (p : ℝ) : ℝ := nu n N * (N * prim f (p/N))
def sqAt (f : ℝ → ℝ) (n N : ℕ) (p : ℝ) : ℝ := n * ∫ x in (0:ℝ)..p/N, f x ^ 2

theorem noiAt_nat (f : ℝ → ℝ) (X : Fin n → ℝ) (N k : ℕ) : noiAt f X N k = psum (noi f X N) k :=
  (psum_noi X N k).symm

theorem levAt_nat (f : ℝ → ℝ) (n N k : ℕ) : levAt f n N k = psum (lev f n N) k :=
  (psum_lev f n N k).symm

theorem sqAt_nat (f : ℝ → ℝ) (n N k : ℕ) :
    sqAt f n N k = psum (fun l => lev f n N l ^ 2) k + rest f n N k := by
  unfold sqAt rest gp; ring

theorem noiAt_sub (hab : a ≤ b) (ha : 0 ≤ a) (X : Fin n → ℝ) (N : ℕ) :
    noiAt f X N b - noiAt f X N a = dev f X (a/N) (b/N) / nu n N := by
  unfold noiAt
  rw [dev_add X (t := a/N) (r := b/N) (by positivity) (by gcongr)]; ring

/-- The cost of one bin. -/
def binAt (f : ℝ → ℝ) (X : Fin n → ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  (sqAt f n N b - sqAt f n N a) +
    ((noiAt f X N b - noiAt f X N a)^2 - (levAt f n N b - levAt f n N a)^2)/(b-a)

theorem cost_at (hf : Continuous f) (hn : 0 < n) (hN : 0 < N) (X : Fin n → ℝ) (ha : 0 ≤ a)
    (hab : a < b) : n * binLossOf f X (a/N) (b/N) = binAt f X N a b := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hlt : a/N < b/N := by gcongr
  have hν := nu_pos hn hN
  have hν2 := nu_sq n N
  have hd : 0 < b - a := sub_pos.2 hab
  have hc : Continuous fun x => f x ^ 2 := by fun_prop
  have e1 : (∫ x in (0:ℝ)..b/N, f x ^ 2) - (∫ x in (0:ℝ)..a/N, f x ^ 2) = ∫ x in a/N..b/N, f x ^ 2 :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have e2 : b/N - a/N = (b-a)/N := by ring
  rw [binAt, noiAt_sub hab.le ha, binLossOf_bias hf X hlt, bias_expand hf hlt, e2, ← e1]
  unfold sqAt levAt dev
  set D := massErr f X (a/N) (b/N)
  set P := prim f (b/N)
  set Q := prim f (a/N)
  have e3 : (n * D / nu n N)^2 = n*N*D^2 := by rw [div_pow, hν2]; field_simp
  have e4 : (nu n N * (N*P) - nu n N * (N*Q))^2 = n*N*(P-Q)^2 := by
    rw [← mul_sub, mul_pow, hν2]; field_simp
  rw [e3, e4]
  field_simp
  ring

/-- **A moved chain.** -/
theorem menu_chain (hf : Continuous f) (hn : 0 < n) (hN : 0 < N) (X : Fin n → ℝ) {ρ : ℕ → ℝ}
    (h0 : ρ 0 = 0) (h1 : ρ N = N) (hρ : ∀ j, On c N j → 0 < j → ρ (prev c j) ≤ ρ j)
    (hS : ∀ q, On c N q → ρ q / N ∈ S) :
    n * knotLoss f X S ≤ binSum c (fun i j => if ρ i = ρ j then 0 else binAt f X N (ρ i) (ρ j)) N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have key : ∀ M, On c N M → 0 ≤ ρ M ∧ ∃ C, Patch (· ∈ S) 0 (ρ M / N) C ∧ n * lossOf f X C =
      binSum c (fun i j => if ρ i = ρ j then 0 else binAt f X N (ρ i) (ρ j)) M := by
    intro M
    induction M using chain_ind c with
    | h0 => exact fun _ => ⟨h0.ge, ∅, by rw [h0, zero_div]; constructor <;> simp, by simp [lossOf, binSum_zero]⟩
    | hs M hM ih =>
      intro hO
      have hO' := hO.step hM
      obtain ⟨a0, C, hC, hl⟩ := ih hO'
      have hle := hρ M hO hM
      refine ⟨a0.trans hle, ?_⟩
      rw [binSum_pos _ _ hM]
      by_cases e : ρ (prev c M) = ρ M
      · rw [ite_eq_left e, add_zero, ← e]; exact ⟨C, hC, hl⟩
      · have hlt := lt_of_le_of_ne hle e
        have hlt' : ρ (prev c M) / N < ρ M / N := by gcongr
        have hs := Patch.singleton (allowed := (· ∈ S)) hlt' (hS _ hO') (hS _ hO)
        refine ⟨_, hC.append hs (by positivity) hlt'.le, ?_⟩
        rw [hC.lossOf_append hs, mul_add, hl, ite_eq_right e, lossOf, Finset.sum_singleton,
          cost_at hf hn hN X a0 hlt]
  obtain ⟨-, C, hC, hl⟩ := key N On.top
  rw [h1, div_self hN'.ne'] at hC
  have hP : PartitionOn (· ∈ S) C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  rw [← hl, ← hP.histLoss_cont X hf]
  exact mul_le_mul_of_nonneg_left (knotLoss_le f X hP) n.cast_nonneg

/-! ### The cost of a moved bin against the old bin -/

/-- First order cost at a point k that is moved by u and changes the sums of g, α, α² by x, y, z,
if α has the mean a and g the mean s. -/
def first (a s u x y z : ℝ) : ℝ := z + (2*(s*x) - s^2*u) - (2*(a*y) - a^2*u)

theorem moved_eq {L v P Q x y : ℝ} (hL : 0 < L) (hv : 0 < L + v) :
    ((Q+x)^2 - (P+y)^2)/(L+v) = (Q^2 - P^2)/L + (2*(Q/L*x) - (Q/L)^2*v) - (2*(P/L*y) - (P/L)^2*v) +
      (x - Q/L*v)^2/(L+v) - (y - P/L*v)^2/(L+v) := by
  field_simp; ring

/-- One moved bin. -/
theorem binAt_le {ρ : ℕ → ℝ} {i j : ℕ} (hij : i < j) (hρ : ρ i < ρ j) (X : Fin n → ℝ) :
    binAt f X N (ρ i) (ρ j) ≤ base (lev f n N) (noi f X N) i j +
      (first (MeshExcess.slope (lev f n N) i j) (MeshExcess.slope (noi f X N) i j) (ρ j - j)
        (noiAt f X N (ρ j) - noiAt f X N j) (levAt f n N (ρ j) - levAt f n N j)
        (sqAt f n N (ρ j) - psum (fun l => lev f n N l ^ 2) j) -
       first (MeshExcess.slope (lev f n N) i j) (MeshExcess.slope (noi f X N) i j) (ρ i - i)
        (noiAt f X N (ρ i) - noiAt f X N i) (levAt f n N (ρ i) - levAt f n N i)
        (sqAt f n N (ρ i) - psum (fun l => lev f n N l ^ 2) i)) +
      ((noiAt f X N (ρ j) - noiAt f X N j) - (noiAt f X N (ρ i) - noiAt f X N i) -
        MeshExcess.slope (noi f X N) i j * ((ρ j - j) - (ρ i - i)))^2/(ρ j - ρ i) := by
  have hL := len_pos hij
  have e : ρ j - ρ i = ((j:ℝ) - i) + ((ρ j - j) - (ρ i - i)) := by ring
  have hv : 0 < ((j:ℝ) - i) + ((ρ j - j) - (ρ i - i)) := by rw [← e]; linarith
  have h := moved_eq (P := psum (lev f n N) j - psum (lev f n N) i)
    (Q := psum (noi f X N) j - psum (noi f X N) i)
    (x := (noiAt f X N (ρ j) - noiAt f X N j) - (noiAt f X N (ρ i) - noiAt f X N i))
    (y := (levAt f n N (ρ j) - levAt f n N j) - (levAt f n N (ρ i) - levAt f n N i)) hL hv
  have e1 : psum (noi f X N) j - psum (noi f X N) i +
      ((noiAt f X N (ρ j) - noiAt f X N j) - (noiAt f X N (ρ i) - noiAt f X N i)) =
      noiAt f X N (ρ j) - noiAt f X N (ρ i) := by rw [← noiAt_nat, ← noiAt_nat]; ring
  have e2 : psum (lev f n N) j - psum (lev f n N) i +
      ((levAt f n N (ρ j) - levAt f n N j) - (levAt f n N (ρ i) - levAt f n N i)) =
      levAt f n N (ρ j) - levAt f n N (ρ i) := by rw [← levAt_nat, ← levAt_nat]; ring
  rw [e1, e2] at h
  rw [binAt, e, h, ← e]
  unfold base first MeshExcess.slope
  have : 0 ≤ ((levAt f n N (ρ j) - levAt f n N j) - (levAt f n N (ρ i) - levAt f n N i) -
      (psum (lev f n N) j - psum (lev f n N) i)/((j:ℝ) - i) * ((ρ j - j) - (ρ i - i)))^2/(ρ j - ρ i) :=
    div_nonneg (sq_nonneg _) (by linarith)
  linarith

end OracleCount.MenuOrder

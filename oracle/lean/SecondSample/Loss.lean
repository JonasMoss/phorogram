module
public import SecondSample.Basic
import Mathlib.Tactic

/-! One path: if some partition from the given cuts has much more noise than bias, then for every number of bins
the best fit has a large loss. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.SecondSample
open Penalised.Local BestWidth DropCuts BestCount

variable {W : Path} {S : Set ℝ} {u h L K : ℝ} {k l : List Bin} {n : ℕ}

theorem loss_low (hu : 100 ≤ u) (h1 : 2*u ≤ h) (h2 : h ≤ 2*u+1) (n1 : n*h+1 < L) (n2 : L ≤ (n+1)*h+1)
    (hL : 400*u ≤ L) (hK : K ≤ u^2/50) (hk : On S 0 L k)
    (hb : ∀ j, On S 0 L j → j.length = k.length → total (cost W 1 0 0) k ≤ total (cost W 1 0 0) j)
    (hl : On S 0 L l) (hn : l.length ≤ 2*n+1)
    (hB : total (Penalised.Local.bias 1) l ≤ (1+1/100)*((n+1)*((h+1)^3/12))+n)
    (hN : u^3*(n-3/100*(n+1)) ≤ total (noise W) l)
    (hX : ∀ j, On S 0 L j → |2*total (cross W 1) j| ≤ 1/100*total (Penalised.Local.bias 1) j+K*L) :
    u^2*L/16 ≤ total (risk W 1) k := by
  have L0 : 0 < L := by linarith
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  set P := u^2*L with hP
  have P0 : 0 < P := by positivity
  have a1 : u^3 ≤ P/400 := by
    have := mul_le_mul_of_nonneg_left hL (sq_nonneg u)
    rw [hP]; linarith
  have a2 : u^2 ≤ P/400 := by
    have : u^2*1 ≤ u^2*u := by gcongr; linarith
    linarith
  have a3 : L ≤ P/10000 := by
    have : 100^2*L ≤ u^2*L := by gcongr
    rw [hP]; linarith
  have f1 : u^3*(n+1) ≤ 5025/10000*P := by
    have : (n:ℝ)*(2*u) ≤ L := by nlinarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg u)
    rw [hP] at *; linarith
  have f3 : 4962/10000*P ≤ u^3*(n+1) := by
    have e1 : (n+1:ℝ)*h ≤ (n+1)*(201/100*u) := by gcongr; linarith
    have := mul_le_mul_of_nonneg_left (show L-1 ≤ (n+1)*(201/100*u) by linarith) (sq_nonneg u)
    rw [hP] at *; linarith
  have f2 : (n+1)*((h+1)^3/12) ≤ 6869/10000*(u^3*(n+1)) := by
    have : (h+1)^3 ≤ (202/100*u)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ (n+1)/12 by positivity)
    have : 0 ≤ u^3*(n+1) := by positivity
    linarith
  have f4 : (n:ℝ) ≤ L := by nlinarith
  have N0 := on_noise (W := W) hk
  have B0 := on_bias hk
  rw [risk_parts]
  rcases le_total k.length (2*n+1) with c|c
  · have g := jensen hk (show 0 ≤ u by linarith)
    have c' : (k.length:ℝ) ≤ 2*n+1 := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_left c' (show 0 ≤ u^3/6 by positivity)
    rw [sub_zero] at g
    have : u^2/4*L = P/4 := by rw [hP]; ring
    have : 0 ≤ u^3 := by positivity
    linarith
  · obtain ⟨l',g1,g2,g3⟩ := on_refine W L0 hk (k.length-l.length) hl (by omega)
    have g4 := (hb l' g1 g2).trans g3
    rw [cost_parts,cost_parts] at g4
    have x1 := abs_le.mp (hX k hk)
    have x2 := abs_le.mp (hX l hl)
    have : K*L ≤ P/50 := by
      have := mul_le_mul_of_nonneg_right hK L0.le
      rw [hP]; linarith
    linarith

end OracleCount.SecondSample

module

public import PseudoRegular.WindowRows
import Mathlib.Tactic

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {k a b w u : ℕ}

private theorem bin_exact (hak : a ≤ k) (w : ℕ) :
    lagEnergy k (lagBin w a) = (1+2*(a:ℝ))/(w:ℝ)^2 := by
  have h := lag_energy_sub hak w (fun _ => 0)
  simpa [lagEnergy] using h

theorem lag_bin_energy (hak : a ≤ k) (haw : a < w) :
    lagEnergy k (lagBin w a) ≤ 2/(w:ℝ) := by
  have hw := Nat.zero_lt_of_lt haw
  have h : (a:ℝ)+1 ≤ w := by exact_mod_cast haw
  rw [bin_exact hak]
  field_simp
  linarith

private theorem ordered_diff (hak : a ≤ k) (hbk : b ≤ k) (haw : a < w) (hbu : b < u)
    (hab : a ≤ b) :
    lagEnergy k (fun d => lagBin w a d - lagBin u b d) ≤
      4*|(w:ℝ)⁻¹ - (u:ℝ)⁻¹| + 2*|(a:ℝ)/w - (b:ℝ)/u| * ((w:ℝ)⁻¹+(u:ℝ)⁻¹) := by
  have hw : (1:ℝ) ≤ w := by exact_mod_cast Nat.zero_lt_of_lt haw
  have hu : (1:ℝ) ≤ u := by exact_mod_cast Nat.zero_lt_of_lt hbu
  have hs : ∑ d ∈ range b, lagBin w a (d+1) = (a:ℝ)*(w:ℝ)⁻¹ := by
    simpa [div_eq_mul_inv] using lag_prefix hab w (fun _ => 1)
  let p := (w:ℝ)⁻¹
  let q := (u:ℝ)⁻¹
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hp' : p ≤ 1 := inv_le_one_of_one_le₀ hw
  have hq' : q ≤ 1 := inv_le_one_of_one_le₀ hu
  have hap : a*p ≤ 1 := by
    rw [show p = (w:ℝ)⁻¹ from rfl,← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by exact_mod_cast haw.le) (by positivity)
  have ht : |p-q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : (p-q)^2 ≤ |p-q| := by
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  have h2 : a*p*(p-q) ≤ |p-q| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (Nat.cast_nonneg _) hp)).trans
      (mul_le_of_le_one_left (abs_nonneg _) hap)
  have h3 : (b*q-a*p)*q ≤ |a*p-b*q| *(p+q) :=
    mul_le_mul (by linarith [neg_le_abs (a*p-b*q)]) (by linarith) hq (abs_nonneg _)
  rw [lag_energy_sub hbk,bin_exact hak,hs,show lagBin w a 0 = p by simp [lagBin,p]]
  simp only [div_eq_mul_inv,← inv_pow]
  change (1+2*(a:ℝ))*p^2 + (1+2*(b:ℝ))*q^2 - 2*q*(p+2*(a*p)) ≤
    4*|p-q| + 2*|a*p-b*q| *(p+q)
  linarith [abs_nonneg (p-q)]

theorem lag_bin_diff (hak : a ≤ k) (hbk : b ≤ k) (haw : a < w) (hbu : b < u) :
    lagEnergy k (fun d => lagBin w a d - lagBin u b d) ≤
      4*|(w:ℝ)⁻¹ - (u:ℝ)⁻¹| + 2*|(a:ℝ)/w - (b:ℝ)/u| * ((w:ℝ)⁻¹+(u:ℝ)⁻¹) := by
  rcases le_total a b with h|h
  · exact ordered_diff hak hbk haw hbu h
  have hh := ordered_diff hbk hak hbu haw h
  rw [abs_sub_comm,abs_sub_comm ((b:ℝ)/u), add_comm (u:ℝ)⁻¹] at hh
  unfold lagEnergy at hh ⊢
  simp_rw [sub_sq_comm (lagBin w a _) (lagBin u b _)]
  exact hh

end OracleCount.PseudoRegular

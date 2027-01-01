import FloorTame.Above
import TameRisk.Shape.Power

/-! # What the floor costs at the pole (1-β) x^(-β)

It is at most a multiple of t^((1-2β)/(1-β)), where t = log n / n is the mass that is not seen. -/

open MeasureTheory Set Filter
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRisk

variable {β t : ℝ}

theorem peak_pole (h0 : 0 < β) (h1 : β < 1/2) (ht : 0 < t) :
    peak (Shape.pow β) t ≤ (2/(1-2*β)+1) * t^((1-2*β)/(1-β)) := by
  have hb : 0 < 1-β := by linarith
  have hb2 : 0 < 1-2*β := by linarith
  have h := Shape.pow_dens h1
  set H := t^(-(β/(1-β))) with hH
  set δ := t^(1/(1-β)) with hδ
  have hδ0 : 0 < δ := by positivity
  have a1 := above_le (H := H) (a := 1) (δ := δ) (q := -(2*β)) h {0} zero_le_one hδ0.le (by linarith)
    fun x hx _ hHx => ?_
  · have a2 := peak_le_height h ht.le (show 0 ≤ H by positivity)
    have e1 : δ^(-(2*β)+1) = t^((1-2*β)/(1-β)) := by
      rw [hδ, ← Real.rpow_mul ht.le]; congr 1; field_simp; ring
    have e2 : H*t = t^((1-2*β)/(1-β)) := by
      rw [hH]; nth_rewrite 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; congr 1; field_simp; ring
    rw [e1, Finset.card_singleton, Nat.cast_one, one_mul, one_mul] at a1
    rw [e2] at a2
    refine (a2.trans (add_le_add a1 le_rfl)).trans_eq ?_
    rw [show -(2*β)+1 = 1-2*β by ring]; ring
  · have hx0 := hx.1
    have hx1 : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hp : 0 < x^(-β) := by positivity
    have h2 : Shape.pow β x ≤ x^(-β) := by
      rw [Shape.pow_eq hx1]; exact mul_le_of_le_one_left hp.le (by linarith)
    refine ⟨0, Finset.mem_singleton_self _, ?_, ?_⟩
    · rw [sub_zero, abs_of_pos hx0]
      by_contra! hc
      have a3 : x^(-β) ≤ δ^(-β) := Real.rpow_le_rpow_of_nonpos hδ0 hc.le (by linarith)
      have e : δ^(-β) = H := by rw [hδ, hH, ← Real.rpow_mul ht.le]; congr 1; field_simp
      linarith
    · rw [sub_zero, abs_of_pos hx0, one_mul]
      calc _ ≤ (x^(-β))^2 := pow_le_pow_left₀ (h.nonneg x) h2 2
        _ = _ := by rw [← Real.rpow_mul_natCast hx0.le]; congr 1; push_cast; ring

/-- For β < 1/4 this is at most a multiple of n^(-2/3). -/
theorem floor_weak (h1 : β < 1/4) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (Real.log n/n)^((1-2*β)/(1-β)) ≤ C*(n:ℝ)^(-(2/3):ℝ) := by
  set e := (1-2*β)/(1-β) with he
  have hb : 0 < 1-β := by linarith
  have h2 : 2/3 < e := by rw [he, lt_div_iff₀ hb]; linarith
  have he0 : 0 < e := by linarith
  set ε := (e-2/3)/e with hε
  have hε0 : 0 < ε := div_pos (by linarith) he0
  refine ⟨(1/ε)^e, by positivity, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h3 := Real.log_le_rpow_div hn0.le hε0
  have h4 := Real.log_natCast_nonneg n
  calc _ ≤ ((n:ℝ)^ε/ε/n)^e := by gcongr
    _ = (1/ε)^e*((n:ℝ)^(ε-1))^e := by
        rw [← Real.mul_rpow (by positivity) (by positivity), Real.rpow_sub_one hn0.ne']; congr 1; ring
    _ = _ := by
        rw [← Real.rpow_mul hn0.le]; congr 2; rw [hε]; field_simp; ring

end OracleCount.PrunedTree.FloorTame

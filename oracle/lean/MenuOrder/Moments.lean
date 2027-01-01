import MenuOrder.Cells
import MenuOrder.Point
import SharpRisk.Errors

/-! # Moments of the noise of the cells

For at most n cells. The sum of the noise over w cells has moments of order 2p at most a constant
times w^p (`noi_pow`), and for small densities the bound is smaller (`noi_pow_fine`). -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {i j k L : ℕ}

/-- Upper bound for f. -/
def top (f' : ℝ → ℝ) : ℝ := 2 + ∫ x in (0:ℝ)..1, f' x ^ 2

theorem energy_nonneg (f' : ℝ → ℝ) : 0 ≤ ∫ x in (0:ℝ)..1, f' x ^ 2 :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

theorem top_ge (f' : ℝ → ℝ) : 2 ≤ top f' := by have := energy_nonneg f'; unfold top; linarith

/-- The mean of f on the cells i, …, j-1. -/
def cmean (f : ℝ → ℝ) (N i j : ℕ) : ℝ :=
  N * (prim f (gp N j) - prim f (gp N i)) / ((j:ℝ) - i)

theorem cmean_nonneg (hD : Dens f f') (h : i < j) : 0 ≤ cmean f N i j := by
  have := len_pos h
  have := sub_nonneg.2 (hD.mono (gp_mono N h.le))
  unfold cmean; positivity

theorem cmean_le (hD : Dens f f') (hN : 0 < N) (h : i < j) (hj : j ≤ N) :
    cmean f N i j ≤ top f' := by
  have h1 := dens_mass_le hD (gp_nonneg N i) (gp_mono N h.le) ((gp_le_one hN).2 hj)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e : gp N j - gp N i = ((j:ℝ) - i)/N := by unfold gp; ring
  rw [cmean, div_le_iff₀ (len_pos h), top]
  rw [e] at h1
  calc _ ≤ N * ((2 + ∫ x in (0:ℝ)..1, f' x ^ 2) * (((j:ℝ) - i)/N)) := by gcongr
    _ = _ := by field_simp

/-- The grid has at most `wid σ` times n cells. -/
def wid (σ : ℝ) : ℝ := 1 + σ^2

theorem wid_ge (σ : ℝ) : 1 ≤ wid σ := by unfold wid; nlinarith [sq_nonneg σ]

theorem pos_of_wid (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have : (0:ℝ) < N := by exact_mod_cast hN
    simp at hNn; linarith
  · exact h

/-- Constant for the moment of order 2p. -/
def cmo (f' : ℝ → ℝ) (σ : ℝ) (p : ℕ) : ℝ := (2*p).factorial * Real.exp (top f') * wid σ ^ p

theorem cmo_pos (f' : ℝ → ℝ) (σ : ℝ) (p : ℕ) : 0 < cmo f' σ p := by
  have := wid_ge σ; unfold cmo; positivity

theorem noi_tame (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (h : i ≤ j) (hj : j ≤ N) :
    Tame (iidLaw (densLaw f) n) (fun X => dev f X (gp N i) (gp N j))
      (n * (prim f (gp N j) - prim f (gp N i))) :=
  dev_tame hD hn (gp_nonneg N i) (gp_mono N h) ((gp_le_one hN).2 hj)

theorem noi_int (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (h : i ≤ j) (hj : j ≤ N) (m : ℕ) :
    Integrable (fun X => (psum (noi f X N) j - psum (noi f X N) i)^m) (iidLaw (densLaw f) n) := by
  have := hD.prob
  simp only [psum_noi_sub _ N h]
  exact (noi_tame hD hn hN h hj).int (φ := fun y => (y/nu n N)^m) (by fun_prop)

theorem nu_wide (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) : 1 ≤ nu n N ^ 2 * wid σ := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [nu_sq, div_mul_eq_mul_div, one_le_div hN']; linarith

theorem noi_pow_fine (hD : Dens f f') (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) (h : i < j) (hj : j ≤ N)
    {p : ℕ} (hp : p ≠ 0) :
    ∫ X, (psum (noi f X N) j - psum (noi f X N) i)^(2*p) ∂iidLaw (densLaw f) n ≤
      cmo f' σ p * cmean f N i j * ((j:ℝ) - i)^p := by
  have := hD.prob
  have hn := pos_of_wid hN hNn
  have hν := nu_pos hn hN
  have hν1 := nu_wide hN hNn
  have hν2 := nu_sq n N
  have hq := wid_ge σ
  set q := wid σ with hqd
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hw := len_pos h
  have hw1 : 1 ≤ (j:ℝ) - i := by
    have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  set w := (j:ℝ) - i with hwdef
  set a := cmean f N i j with ha
  have ha0 : 0 ≤ a := cmean_nonneg hD h
  have hs : 0 < √(q*w) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(q*w) ^ 2 = q*w := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ nu n N * √(q*w) := by
    refine (one_le_sq_iff₀ (by positivity)).1 ?_
    rw [mul_pow, hs2, ← mul_assoc]; exact one_le_mul_of_one_le_of_one_le hν1 hw1
  have hs1 : 1/(nu n N * √(q*w)) ≤ 1 := (div_le_one (by positivity)).2 h1
  have ev : (n * (prim f (gp N j) - prim f (gp N i))) * (1/(nu n N * √(q*w)))^2 = a/q := by
    rw [div_pow, mul_pow, hs2, hν2, ha, cmean, ← hwdef]
    field_simp
  have haq : a/q ≤ a := div_le_self ha0 hq
  have hm := sub_nonneg.2 (hD.mono (gp_mono N h.le))
  have h2 := (noi_tame hD hn hN h.le hj).pow_le (s := 1/(nu n N * √(q*w))) (c := top f') (by positivity)
    hs1 (by positivity) (by rw [ev]; exact haq.trans (cmean_le hD hN h hj)) hp
  rw [ev] at h2
  simp only [psum_noi_sub _ N h.le, div_pow, integral_div]
  rw [div_le_iff₀ (by positivity)]
  have e : (1/(nu n N * √(q*w)))^(2*p) = 1/(nu n N^(2*p) * (q*w)^p) := by
    rw [div_pow, one_pow, mul_pow, pow_mul (√(q*w)), hs2]
  rw [e, div_div_eq_mul_div, div_one] at h2
  refine h2.trans ?_
  rw [cmo, ← hqd]
  calc _ ≤ (2*p).factorial * (Real.exp (top f') * a) * (nu n N^(2*p) * (q*w)^p) := by gcongr
    _ = _ := by rw [mul_pow q w]; ring

theorem noi_pow (hD : Dens f f') (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) (h : i < j) (hj : j ≤ N) {p : ℕ}
    (hp : p ≠ 0) : ∫ X, (psum (noi f X N) j - psum (noi f X N) i)^(2*p) ∂iidLaw (densLaw f) n ≤
      cmo f' σ p * top f' * ((j:ℝ) - i)^p := by
  have := cmo_pos f' σ p
  have := len_pos h
  refine (noi_pow_fine hD hN hNn h hj hp).trans ?_
  gcongr
  exact cmean_le hD hN h hj

/-- One cell. -/
theorem cell_eq (X : Fin n → ℝ) (N l : ℕ) :
    noi f X N l = psum (noi f X N) (l+1) - psum (noi f X N) l := by rw [psum_succ]; ring

theorem cell_int (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) {l : ℕ} (hl : l < N) (m : ℕ) :
    Integrable (fun X => noi f X N l ^ m) (iidLaw (densLaw f) n) := by
  simp only [cell_eq]
  exact noi_int hD hn hN l.le_succ hl m

theorem cell_mean (hν : 0 < nu n N) (l : ℕ) : cmean f N l (l+1) = lev f n N l / nu n N := by
  unfold cmean lev; push_cast; field_simp; ring

theorem cell_pow_fine (hD : Dens f f') (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) {l : ℕ} (hl : l < N) {p : ℕ}
    (hp : p ≠ 0) : ∫ X, noi f X N l ^ (2*p) ∂iidLaw (densLaw f) n ≤
      cmo f' σ p * (lev f n N l / nu n N) := by
  have h := noi_pow_fine hD hN hNn (l.lt_succ_self) hl hp
  simp only [cell_eq]
  rw [← cell_mean (nu_pos (pos_of_wid hN hNn) hN)]
  refine h.trans (le_of_eq ?_)
  push_cast; simp

theorem cell_pow (hD : Dens f f') (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) {l : ℕ} (hl : l < N) {p : ℕ}
    (hp : p ≠ 0) : ∫ X, noi f X N l ^ (2*p) ∂iidLaw (densLaw f) n ≤ cmo f' σ p * top f' := by
  have h := noi_pow hD hN hNn (l.lt_succ_self) hl hp
  simp only [cell_eq]
  refine h.trans (le_of_eq ?_)
  push_cast; simp

end OracleCount.MenuOrder

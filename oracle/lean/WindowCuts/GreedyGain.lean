import WindowCuts.Spread
import WindowCuts.GreedyAll

/-! # The greedy tree gains order √ε at the first cut -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l : ℝ}

/-- The gain at the first cut, for a fixed path outside. -/
theorem spared_low (h0 : 0 < ε) (h1 : 256*ε ≤ 1) (hl : 0 < l) (W : Path) :
    √(l^3)/4/8*dens (√(l^3)/4)*(√(l^3)/4/4*|spread ε l W| - 5*(√(l^3)/4)^2*(4*ε) - 4*move ε 0 l (4*ε*l) W^2) ≤
      spared ε 0 l (4*ε*l) 0 l (1/2+ε) W := by
  have H := (Close.start (ε := ε) hl.le).near h0 (by linarith) (by nlinarith) hl
  have N := H.node W
  rw [sub_zero] at N
  have q0 : 0 < √(l^3)/4 := by positivity
  set h := √(l^3)/4
  set A := move ε 0 l (4*ε*l) W
  have d0 : 0 ≤ dens h := gaussianPDFReal_nonneg _ _ _
  have e : spared ε 0 l (4*ε*l) 0 l (1/2+ε) W = ∫ z, save (scl l (4*ε*l) 0 l) h (4*ε) (off 0 l (4*ε*l) 0 l W (1/2))
      (off 0 l (4*ε*l) 0 l W (1/2+ε)) (kap (1/2+ε)) z ∂nor := by unfold spared; rw [sub_zero]
  rw [e]
  rcases le_total A (h/8) with hA | hA
  · have k := N.save_low (k := 1/2) (j := 1/2+ε) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ q0 hA
    refine le_trans ?_ k
    have : |spread ε l W| = |off 0 l (4*ε*l) 0 l W (1/2) - off 0 l (4*ε*l) 0 l W (1/2+ε)| := abs_sub_comm _ _
    rw [this]
    refine mul_le_mul_of_nonneg_left (by linarith [sq_nonneg A]) (by positivity)
  · refine le_trans ?_ (integral_nonneg fun z => (save_mem q0.le (by positivity) _ _ _ z).1)
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have k := spread_le h0 h1 hl W
    have k1 : h/4*|spread ε l W| ≤ h/4*(2*A) := by gcongr
    have : 0 ≤ 5*h^2*(4*ε) := by positivity
    have : 0 < A := by linarith
    nlinarith

/-- **The greedy tree gets cheaper by order √ε.** -/
theorem greedy_gain (hl : 0 < l) : ∃ c > 0, ∃ C > 0, ∀ ε > 0, ∀ d : ℕ, 256*ε*2^(d+1) ≤ 1 →
    ∫ W : Path, slim ε W (d+1) 0 l ∂wiener ≤ restMean (d+1) l - c*√ε + C*(2^(d+2)*ε) := by
  set h := √(l^3)/4
  have q0 : 0 < h := by simp only [h]; positivity
  have d0 : 0 < dens h := gaussianPDFReal_pos _ _ _ one_ne_zero
  have m0 := absNor_pos
  have mp := mov_pos
  have K0 := con_pos hl
  refine ⟨h/8*dens h*(h/4*absNor), by positivity, con l + h/8*dens h*(20*h^2+4*mov), by positivity, fun ε h0 d hd => ?_⟩
  have pw : (1:ℝ) ≤ 2^(d+1) := one_le_pow₀ (by norm_num)
  have h2 : 256*ε ≤ 1 := by nlinarith
  have h1 : ε ≤ 1/8 := by linarith
  have hr0 : 256*ε*l ≤ l := by nlinarith
  have H := Frame.whole (ε := ε) hl
  have E : Factor 0 l (4*ε*l) fun _ => 1 := ⟨measurable_const, fun _ _ _ => rfl, fun _ => zero_le_one, fun _ => le_rfl⟩
  have K := H.gkids h0 h1 hr0 hl
  have M := E.made h0 h1 hr0 hl H
  have R := restMean_mem (by positivity : 0 ≤ l/2) d
  have hr1 : 256*ε*l*2^d ≤ l/2 := by
    have : 256*ε*2^(d+1)*l ≤ 1*l := by gcongr
    rw [pow_succ] at this; linarith
  have i1 := (greedy_all h0 h1 hl d hr1 (by linarith) le_rfl K.1 M.1).1
  have i2 := (greedy_all h0 h1 hl d hr1 (by linarith) (by linarith) K.2 M.2).1
  have sp := spread_mean h0 h1 hl
  have mv := move_sq (s := 0) (r := l) h0.le (by linarith) le_rfl le_rfl rfl (by positivity) (by linarith)
  set g : Path → ℝ := fun W => h/8*dens h*(h/4*|spread ε l W| - 5*h^2*(4*ε) - 4*move ε 0 l (4*ε*l) W^2)
  have j1 := (sp.1.abs.const_mul (h/4)).sub (integrable_const (5*h^2*(4*ε)))
  have gi : Integrable g wiener := (j1.sub (mv.1.const_mul 4)).const_mul _
  have ge : ∫ W, g W ∂wiener = h/8*dens h*(h/4*∫ W, |spread ε l W| ∂wiener - 5*h^2*(4*ε) - 4*∫ W, move ε 0 l (4*ε*l) W^2 ∂wiener) := by
    have k1 := integral_sub j1 (mv.1.const_mul 4)
    have k2 := integral_sub (sp.1.abs.const_mul (h/4)) (integrable_const (5*h^2*(4*ε)))
    simp only [Pi.sub_apply] at k1
    simp only [g]
    rw [integral_const_mul, k1, k2, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_const_mul]
  have N := (greedy_node (t := 2*restMean d (l/2)) h0 h1 hr0 hl H E le_rfl le_rfl (by linarith) (by
      have : (l/2)^3 = l^3/8 := by ring
      linarith)).1 g gi ⟨1/2+ε, ⟨by linarith, le_rfl⟩, fun W => spared_low h0 h2 hl W⟩
  have sw := greedy_swap h0 h1 hr0 hl H E d (restMean d (l/2)) R.1
  rw [mstep_rest hl.le] at N
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at N sw
  rw [ge] at N
  change ∫ W : Path, slim ε W (d+1) 0 l ∂wiener = _ at sw
  rw [sw]
  have m2 : ∫ W, move ε 0 l (4*ε*l) W^2 ∂wiener ≤ mov*ε := mv.2.trans_eq (by field_simp)
  have low : h/8*dens h*(h/4*(absNor*√ε) - 5*h^2*(4*ε) - 4*(mov*ε)) ≤
      h/8*dens h*(h/4*∫ W, |spread ε l W| ∂wiener - 5*h^2*(4*ε) - 4*∫ W, move ε 0 l (4*ε*l) W^2 ∂wiener) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left sp.2.2 (by positivity : 0 ≤ h/4)
    linarith
  have x1 : h/8*dens h*(h/4*(absNor*√ε) - 5*h^2*(4*ε) - 4*(mov*ε)) =
    h/8*dens h*(h/4*absNor)*√ε - h/8*dens h*(20*h^2+4*mov)*ε := by ring
  have x2 : h/8*dens h*(20*h^2+4*mov)*ε ≤ h/8*dens h*(20*h^2+4*mov)*(2^(d+2)*ε) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (1:ℝ) ≤ 2^(d+2) := one_le_pow₀ (by norm_num)
    nlinarith
  have x3 : 2*(con l*((2^(d+1)-1)*ε)) + con l*ε ≤ con l*(2^(d+2)*ε) := by
    have : 0 < con l*ε := by positivity
    have e : con l*(2^(d+2)*ε) = 2*(con l*((2^(d+1)-1)*ε)) + 2*(con l*ε) := by ring
    linarith
  have e : (con l + h/8*dens h*(20*h^2+4*mov))*(2^(d+2)*ε) = con l*(2^(d+2)*ε) + h/8*dens h*(20*h^2+4*mov)*(2^(d+2)*ε) := by ring
  rw [e]
  linarith

end OracleCount.RandomCuts.WindowCuts

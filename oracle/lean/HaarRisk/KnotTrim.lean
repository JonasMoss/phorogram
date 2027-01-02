module

public import HaarRisk.KnotEnlarge

/-! Trimming the menu and controlling the endpoint score difference.
See oracle/notes/knot-stein.md, "Uniformity over the trees". -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory Real Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] (M : Menu ι)

omit [DecidableEq ι] in
theorem bias_pos {base : ℝ} (hm : energy M.μ univ ≤ base) (S : Finset ι) :
    0 ≤ M.bias base S :=
  sub_nonneg.mpr ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => sq_nonneg _)).trans hm)

omit [DecidableEq ι] [Fintype ι] in
private theorem bounds {base r L b : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hL : 1 ≤ L) (hb : 0 < b) (hb' : b ≤ 1/16)
    {s : Finset (Finset ι)} (hs : s.Nonempty)
    (ht : ∀ S ∈ s, 0 ≤ M.bias base S ∧ M.bias base S ≤ 2*L ∧ (S.card : ℝ) ≤ 256*L)
    (z : ι → ℝ) :
    -1 ≤ M.diff s hs base (r*L) b z / L ∧ M.diff s hs base (r*L) b z / L ≤
      5000 + 4 * (exp (-L)*charge s (1/4) (-4) z) := by
  have hL' : 0 < L := by linarith
  have hq : b^3 ≤ 1 := pow_le_one₀ hb.le (by linarith)
  have hh : b^2/2 ≤ 1/512 := by nlinarith
  have hl (S : Finset ι) (hS : S ∈ s) :
      -L ≤ b^3*M.tiltedCost base (r*L) b z S ∧
      b^3*M.tiltedCost base (r*L) b z S ≤ 5000*L + 4*(exp (-L)*charge s (1/4) (-4) z) := by
    obtain ⟨h1,h2,h3⟩ := ht S hS
    have hlo : -L ≤ M.tiltedCost base (r*L) b z S := by
      rw [tiltedCost, M.loss_energy, M.fixed_bias]
      have hm := (mul_le_mul_of_nonneg_left (show M.bias base S + S.card - r*L ≤ 258*L by nlinarith)
        (by positivity : 0 ≤ b^2/2)).trans (mul_le_mul_of_nonneg_right hh (by positivity))
      linarith [energy_bound S z]
    have hup : M.tiltedCost base (r*L) b z S ≤
        5000*L + 4*(exp (-L)*charge s (1/4) (-4) z) := by
      rw [tiltedCost, M.loss_energy, M.fixed_bias]
      have hx : b^2/2 * (r*L - (M.bias base S + S.card)) ≤ 1/512*L :=
        mul_le_mul_of_nonneg_left (show r*L - (M.bias base S + S.card) ≤ L by
          nlinarith [Nat.cast_nonneg (α := ℝ) S.card]) (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right hh hL'.le)
      linarith [upper_energy (z := z) hS h3]
    exact ⟨le_trans (by nlinarith : -L ≤ b^3*(-L)) (mul_le_mul_of_nonneg_left hlo (by positivity)),
      (mul_le_mul_of_nonneg_left hup (pow_nonneg hb.le 3)).trans
        (mul_le_of_le_one_left (by have := charge_nonneg s (1/4) (-4) z; positivity) hq)⟩
  have win (u : ℝ) : ∃ S ∈ s, M.H s hs base (r*L) b u z =
      M.score z S - u*M.tiltedCost base (r*L) b z S := exists_mem_eq_sup' hs _
  unfold diff
  constructor
  · obtain ⟨S,hS,hw⟩ := win (b^3)
    apply (le_div_iff₀ hL').mpr
    linarith only [hw, (hl S hS).1, M.score_le_H (hs := hs) hS base (r*L) b 0 z]
  obtain ⟨S,hS,hw⟩ := win 0
  apply (div_le_iff₀ hL').mpr
  have hp := mul_le_mul_of_nonneg_left hL
    (mul_nonneg (exp_pos (-L)).le (charge_nonneg s (1/4) (-4) z))
  linarith only [hw, (hl S hS).2, M.score_le_H (hs := hs) hS base (r*L) b (b^3) z, hp]

theorem trimmed {T : SplitTree ι} (hv : T.Valid M.μ) {s : Finset (Finset ι)}
    (hs : s.Nonempty) (hm : ∀ S ∈ s, T.Allows S) {base r L b a : ℝ}
    (ht : ∀ S ∈ s, M.bias base S ≤ 2*L ∧ (S.card : ℝ) ≤ 256*L)
    (hbase : energy M.μ univ ≤ base)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hb : 0 < b) (hb' : b ≤ 1/16)
    (ha : 0 < a) (ha' : a ≤ 1) (hL : 1 ≤ L) (hbig : 24000 ≤ a*L)
    (hmean : (1-8*b^3)*(r*L)*b^3 ≤
      (∫ z, M.H s hs base (r*L) b 0 z ∂law ι) -
      (∫ z, M.H s hs base (r*L) b (b^3) z ∂law ι)) :
    ∃ V : (ι → ℝ) → ℝ, Integrable V (law ι) ∧ (∀ z, 0 ≤ V z) ∧
      (∫ z, V z ∂law ι) ≤ (30000/a)*exp (-((a/10000)^2/5)*L) ∧
      ∀ z, (1-8*b^3)*r*b^3 - 2*a - V z ≤ M.diff s hs base (r*L) b z / L := by
  have hL' : 0 < L := by linarith
  have hq : b^3 ≤ (1/16:ℝ)^3 := pow_le_pow_left₀ hb.le hb' _
  have hv0 : 0 ≤ (1-8*b^3)*r*b^3 :=
    mul_nonneg (mul_nonneg (by linarith) hr) (by positivity)
  have hv1 : (1-8*b^3)*r*b^3 ≤ 1 := by
    exact (mul_le_of_le_one_left (pow_nonneg hb.le 3)
      ((mul_le_of_le_one_left hr (by linarith [pow_pos hb 3])).trans hr')).trans (by linarith)
  obtain ⟨hi,he⟩ := charge_bound hv hm (by norm_num) upper_factor
  have hdi := M.diff_int s hs base (r*L) b
  refine shortfall ha ha' hL hbig hv0 hv1 (hdi.div_const L) (hi.const_mul (exp (-L)))
    ((M.continuous_diff _ _ _ _ _).div_const _) ?_ ?_ ?_
    (fun z => mul_nonneg (exp_pos _).le (charge_nonneg _ _ _ z))
    (M.bounds hr hr' hL hb hb' hs (fun S h => ⟨M.bias_pos hbase S,ht S h⟩)) ?_
  · unfold charge energy
    fun_prop
  · rw [integral_div, le_div_iff₀ hL']
    unfold diff
    rw [integral_sub (M.H_int _ _ _ _ _ _) (M.H_int _ _ _ _ _ _)]
    linarith only [hmean]
  · rw [integral_const_mul, mul_comm _ (exp (-L))]
    exact mul_le_mul_of_nonneg_left he (exp_pos _).le
  intro x z hx hz hd
  rw [← sub_div, div_le_iff₀ hL']
  have h := M.oscillation hs hbase hL' ht (hx.trans hL) (hz.trans hL)
    (by positivity : 0 < a/10000) hd (r*L) b hb hb'
  linarith only [h]

end OracleCount.Knot.Menu

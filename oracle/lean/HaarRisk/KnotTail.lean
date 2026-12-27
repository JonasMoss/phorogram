module

public import HaarRisk.KnotTrim

/-! Reintroducing long and high-count prunings in (9) of
oracle/notes/knot-stein.md. All estimates hold simultaneously on a tree. -/
noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory Real Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] (M : Menu ι)

omit [DecidableEq ι] [Fintype ι] in
theorem coarse {base r L b : ℝ} (hr : 0 ≤ r) (hL : 1 ≤ L) (hb : 0 < b) (hb' : b ≤ 1/16)
    {S : Finset ι} (hS : S ∈ M.sets) (hp : 0 ≤ M.bias base S) (z : ι → ℝ) :
    let U := exp (-L)*charge M.sets (-32) (1/4) z;
    -L - U ≤ M.tiltedCost base (r*L) b z S ∧
    (¬(M.bias base S ≤ 2*L ∧ (S.card : ℝ) ≤ 256*L) →
      L - U ≤ M.tiltedCost base (r*L) b z S) := by
  intro U
  have hu : 0 ≤ U := mul_nonneg (exp_pos _).le (charge_nonneg _ _ _ _)
  have h := charge_control hS (-32) (1/4) L z
  have he := energy_bound S z
  have hc : (S.card : ℝ) ≤ 128*energy z S + 4*L + 4*U := by unfold U; linarith
  have hd : (M.bias base S + S.card)/512 ≥ b^2/2 * (M.bias base S + S.card - r*L) := by
    have hrl : 0 ≤ r*L := mul_nonneg hr (by linarith)
    have hb2 : b^2/2 ≤ 1/512 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hb2 (add_nonneg hp (Nat.cast_nonneg (α := ℝ) S.card)),
      mul_nonneg (by positivity : 0 ≤ b^2/2) hrl]
  rw [tiltedCost, M.loss_energy, M.fixed_bias]
  constructor
  · linarith only [hc,he,hp,hd,hL,hu]
  intro ht
  rw [not_and_or] at ht
  rcases ht with h|h <;> linarith only [h,hc,he,hp,hd,hL,hu]

def trim (base L : ℝ) : Finset (Finset ι) :=
  M.sets.filter fun S => M.bias base S ≤ 2*L ∧ (S.card : ℝ) ≤ 256*L

omit [DecidableEq ι] [Fintype ι] in
theorem trim_nonempty_control {base r L b : ℝ} (_hb : 0 < b)
    (hs : (M.trim base L).Nonempty) {S : Finset ι} (hS : S ∈ M.trim base L) (z : ι → ℝ) :
    M.diff _ hs base (r*L) b z ≤
    (M.high z - M.score z S) + b^3*M.tiltedCost base (r*L) b z S := by
  obtain ⟨T,ht,he⟩ := exists_mem_eq_sup' hs
    (fun T => M.score z T - 0 * M.tiltedCost base (r*L) b z T)
  have hh := M.score_le (mem_filter.mp ht).1 z
  have hu := M.score_le_H (hs := hs) hS base (r*L) b (b^3) z
  change M.H _ hs base (r*L) b 0 z = _ at he
  unfold diff
  linarith only [hh,he,hu]

/-- A treewise bound on the positive part in (9). The indicator of a
large relative score deficit is paid just once after choosing a tree. -/
theorem tail {T : SplitTree ι} (hv : T.Valid M.μ) (hm : ∀ S ∈ M.sets, T.Allows S)
    {base r L b a : ℝ} (hbase : energy M.μ univ ≤ base)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hb : 0 < b) (hb' : b ≤ 1/16)
    (ha : 0 < a) (ha' : a ≤ 1) (hL : 1 ≤ L) (hbig : 24000 ≤ a*L)
    (hmean : ∀ hs : (M.trim base L).Nonempty, (1-8*b^3)*(r*L)*b^3 ≤
      (∫ z, M.H _ hs base (r*L) b 0 z ∂law ι) -
      (∫ z, M.H _ hs base (r*L) b (b^3) z ∂law ι)) :
    ∃ V : (ι → ℝ) → ℝ, Integrable V (law ι) ∧ (∀ z, 0 ≤ V z) ∧
      (∫ z, V z ∂law ι) ≤ (30002/a)*exp (-((a/10000)^2/5)*L) ∧
      ∀ z S, S ∈ M.sets →
      b^3*((1-8*b^3)*r - M.tiltedCost base (r*L) b z S / L) ≤
        3*a + V z + (if a < (M.high z - M.score z S) / L then 2 else 0) := by
  let s := M.trim base L
  let c := (a/10000)^2/5
  have hL' : 0 < L := by linarith
  have hc : c ≤ 1 := by unfold c; nlinarith
  have hq : b^3 ≤ 1 := pow_le_one₀ hb.le (by linarith)
  have hv' : (1-8*b^3)*r ≤ 1 := (mul_le_of_le_one_left hr (by linarith [pow_pos hb 3])).trans hr'
  have htrim : ∃ V : (ι → ℝ) → ℝ, Integrable V (law ι) ∧ (∀ z, 0 ≤ V z) ∧
      (∫ z, V z ∂law ι) ≤ (30000/a)*exp (-c*L) ∧
      ∀ hs : s.Nonempty, ∀ z, (1-8*b^3)*r*b^3 - 2*a - V z ≤ M.diff s hs base (r*L) b z / L := by
    by_cases hs : s.Nonempty
    · obtain ⟨V,hi,hp,he,hv⟩ := M.trimmed hv hs (fun _ h => hm _ (mem_filter.mp h).1)
        (fun _ h => (mem_filter.mp h).2) hbase hr hr' hb hb' ha ha' hL hbig (hmean hs)
      exact ⟨V,hi,hp,he,fun _ => hv⟩
    exact ⟨fun _ => 0, integrable_const _, fun _ => le_rfl, by simp; positivity, fun h => (hs h).elim⟩
  obtain ⟨V,hi,hp,he,hvt⟩ := htrim
  let U (z : ι → ℝ) := exp (-L)*charge M.sets (-32) (1/4) z
  obtain ⟨hui,hue⟩ := charge_bound hv hm (by norm_num) lower_factor
  have hu : Integrable U (law ι) := hui.const_mul _
  have hpos (z : ι → ℝ) : 0 ≤ U z := mul_nonneg (exp_pos _).le (charge_nonneg _ _ _ z)
  refine ⟨fun z => V z + U z, hi.add hu, fun z => add_nonneg (hp z) (hpos z), ?_, ?_⟩
  · rw [integral_add hi hu]
    have hle : (∫ z, U z ∂law ι) ≤ (2/a)*exp (-c*L) := by
      unfold U
      rw [integral_const_mul, mul_comm (exp (-L))]
      exact mul_le_mul (hue.trans ((le_div_iff₀ ha).mpr (by linarith)))
        (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (by positivity)
    refine (add_le_add he hle).trans_eq ?_
    rw [← add_mul, ← add_div]; norm_num [c]
  intro z S hS
  dsimp only
  have hl := M.coarse hr hL hb hb' hS (M.bias_pos hbase S) z
  have huq : b^3 * (U z / L) ≤ U z :=
    (mul_le_of_le_one_left (div_nonneg (hpos z) hL'.le) hq).trans (div_le_self (hpos z) hL)
  split_ifs with hz
  · have h : -1 - U z / L ≤ M.tiltedCost base (r*L) b z S / L := by
      rw [le_div_iff₀ hL', sub_mul, div_mul_cancel₀ _ hL'.ne', neg_one_mul]
      exact hl.1
    linarith only [hq, huq, hp z, ha, mul_le_mul_of_nonneg_left (sub_le_sub hv' h) (pow_nonneg hb.le 3)]
  by_cases h : S ∈ s
  · have hs : s.Nonempty := ⟨_,h⟩
    have hle := div_le_div_of_nonneg_right (M.trim_nonempty_control (r := r) hb hs h z) hL'.le
    rw [add_div, mul_div_assoc] at hle
    linarith only [hle, hvt hs z, not_lt.mp hz, hpos z]
  have h' : 1 - U z / L ≤ M.tiltedCost base (r*L) b z S / L := by
    rw [le_div_iff₀ hL', sub_mul, div_mul_cancel₀ _ hL'.ne', one_mul]
    exact hl.2 fun ht => h (mem_filter.mpr ⟨hS,ht⟩)
  linarith only [huq, hp z, ha, mul_le_mul_of_nonneg_left (sub_le_sub hv' h') (pow_nonneg hb.le 3)]

end OracleCount.Knot.Menu

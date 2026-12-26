module

public import PseudoRegular.Constants
import Mathlib.Tactic

/-! Averages on arbitrary vanishing-mesh interval partitions. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {B : Bins} {g : ℝ → ℝ}

open Classical in
def atBin (B : Bins) (x : ℝ) : ℝ × ℝ :=
  if h : ∃ e ∈ B, x ∈ Ico e.1 e.2 then h.choose else (0,1)

theorem atBin_spec (hb : FreePartition B) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    atBin B x ∈ B ∧ x ∈ Ico (atBin B x).1 (atBin B x).2 := by
  have h := hb.covers x hx
  rw [atBin, dite_eq_left h]
  exact h.choose_spec

theorem atBin_eq (hb : FreePartition B) {e} (he : e ∈ B) {x} (hx : x ∈ Ico e.1 e.2) :
    atBin B x = e := by
  have hx' : x ∈ Ico (0:ℝ) 1 := Ico_subset_Ico (hb.proper _ he).1 (hb.proper _ he).2.2 hx
  obtain ⟨ha,hl,hr⟩ := atBin_spec hb hx'
  rcases hb.sep _ ha _ he with h|h|h
  · exact h
  · exact (hr.not_ge (h.trans hx.1)).elim
  · exact (hx.2.not_ge (h.trans hl)).elim

abbrev base := volume.restrict (Ico (0:ℝ) 1)

theorem step_integral (hb : FreePartition B) (v : ℝ × ℝ → ℝ) :
    Integrable (fun x => v (atBin B x)) base ∧
      (∫ x, v (atBin B x) ∂base) = ∑ e ∈ B, (e.2-e.1)*v e := by
  let F := fun x => v (atBin B x)
  have heq (e) (he : e ∈ B) : EqOn F (fun _ => v e) (Ico e.1 e.2) :=
    fun _ hx => congrArg v (atBin_eq hb he hx)
  have hi (e) (he : e ∈ B) : IntegrableOn F (Ico e.1 e.2) volume := by
    rw [integrableOn_congr_fun (heq e he) measurableSet_Ico,
      integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (intervalIntegrable_const : IntervalIntegrable (fun _ => v e) volume e.1 e.2).1
  change IntegrableOn F (Ico (0:ℝ) 1) ∧ (∫ x in Ico (0:ℝ) 1, F x) = _
  rw [← hb.union_eq, integral_biUnion_finset B (fun _ _ => measurableSet_Ico) hb.disjoint hi]
  refine ⟨integrableOn_finset_iUnion.mpr hi, Finset.sum_congr rfl fun e he => ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ico (heq e he), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hb.proper _ he).2.1.le,
    intervalIntegral.integral_const, smul_eq_mul]

def avg (g : ℝ → ℝ) (e : ℝ × ℝ) := cellInt g e / (e.2-e.1)

theorem int_avg (hb : FreePartition B) (hg : IntervalIntegrable g volume 0 1) :
    (∫ x, avg g (atBin B x) ∂base) = ∫ x, g x ∂base := by
  rw [(step_integral hb (avg g)).2,base, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← sum_cells hg hb]
  refine Finset.sum_congr rfl fun e he => ?_
  exact mul_div_cancel₀ _ (sub_pos.mpr (hb.proper e he).2.1).ne'

/-- Width bound for every region. -/
def Fine (P : ℕ → Bins) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ e ∈ P n, e.2-e.1 < ε

theorem avg_limit {P : ℕ → Bins} (hb : ∀ n, FreePartition (P n)) (hm : Fine P)
    (hg : IntervalIntegrable g volume 0 1) :
    ∀ᵐ x ∂base, Tendsto (fun n => avg g (atBin (P n) x)) atTop (𝓝 (g x)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hg.ae_hasDerivAt_integral]
    with x hx hd
  have hu : Icc (0:ℝ) 1 = uIcc 0 1 := (uIcc_of_le zero_le_one).symm
  have hd' := hd (hu ▸ (Ico_subset_Icc_self hx : x ∈ Icc (0:ℝ) 1)) 0 left_mem_uIcc
  let F := fun y => ∫ t in (0:ℝ)..y, g t
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp (hd'.isLittleO.bound (half_pos hε))
  filter_upwards [hm δ hδ] with n hn
  let e := atBin (P n) x
  obtain ⟨he,hl,hr⟩ := atBin_spec (hb n) hx
  change e.1 ≤ x at hl
  change x < e.2 at hr
  have hlen : e.2-e.1 < δ := hn e he
  have hw := sub_pos.mpr (hl.trans_lt hr)
  have ha := hδ' (y := e.1) (by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hl)]; linarith)
  have hc := hδ' (y := e.2) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hr)]; linarith)
  simp only [Real.norm_eq_abs,smul_eq_mul,abs_of_nonpos (sub_nonpos.mpr hl),
    abs_of_pos (sub_pos.mpr hr),abs_le] at ha hc
  have h0 := ((hb n).proper e he).1
  have h1 := ((hb n).proper e he).2.2
  have hi := hg.mono_set (c := 0) (d := e.1) (by
    rw [uIcc_of_le h0, ← hu]; exact Icc_subset_Icc_right ((hl.trans hr.le).trans h1))
  have eq : cellInt g e = F e.2 - F e.1 :=
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals hi (int_cell hg (hb n) he))
  change dist (cellInt g e / (e.2-e.1)) (g x) < ε
  rw [Real.dist_eq, eq, div_sub' hw.ne', abs_div, abs_of_pos hw, div_lt_iff₀ hw, abs_lt]
  unfold F
  constructor <;> linarith [mul_pos hε hw]

end OracleCount.PseudoRegular

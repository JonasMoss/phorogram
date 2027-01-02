module
public import Penalised.FastAttainedCell
public import Penalised.FastOptimal
import Mathlib.Tactic

/-! Simultaneous control of long-bin squared counts. The event permits any selection, including short-rich fits. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedNoise
open Real MeasureTheory Set Filter Topology MarkedBase AttainedCell
open scoped Classical

variable {f g : ℝ → ℝ} {b U T γ α M : ℝ} {w p : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

def Good (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (w d L b U : ℝ) :=
  ∀ D, Valid w D →
    squares f X (longs D (splitAt d L)) ≤ D.card * longPrice b U (14*log L) + d

theorem good (H : MarkedCell.Model f g b U T) (hw : Dense w) :
    letI := H.dens.prob
    ∀ᶠ z in probFilter μ, Good f z.2 (w z.1) (δ z.1) (Λ z.1) b U := by
  have := H.dens.prob
  have hu := H.pos.trans_le H.ordered
  obtain ⟨B,hB,hb⟩ := calibrated_long
  let C := 192*B*(4*U/b+1)
  change Tendsto (fun n => (μ n).real {X | ¬ Good f X (w n) (δ n) (Λ n) b U}) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    ((tendsto_const_nhds (x := C)).div_atTop hw.gap_top)
  filter_upwards [hw.scales.ready H.pos hu,eventually_ge_atTop 2,
    (tendsto_log_atTop.comp hw.gap_top).eventually (eventually_ge_atTop 1)] with n hr hn hl
  change 1 ≤ log (Λ n) at hl
  have hL := zero_lt_two.trans_le hr.1.large
  have hlog : 1 ≤ 14*log (Λ n) := by linarith
  obtain ⟨R,_,_,_,ht,hall⟩ := hb H.dens hn H.slopes H.pos hu hr.1.count hL hlog hr.2
  have htail := ht 1 one_pos
  rw [one_mul,one_mul] at htail
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) htail
  filter_upwards [hall] with X hX hbad
  by_contra! hR
  apply hbad
  intro D hd
  let S := longs D (splitAt (δ n) (Λ n))
  have hsub : S ⊆ D := Finset.filter_subset _ _
  have hm : ∀ e ∈ S, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ splitAt (δ n) (Λ n) ≤ e.2-e.1 := by
    intro e he
    obtain ⟨h₁,_,h₂⟩ := hd.1.proper e (hsub he)
    exact ⟨h₁,h₂,(lt_of_not_ge (Finset.mem_filter.mp he).2).le⟩
  have h := hX S hm (fun _ he _ hf hne => hd.1.disjoint (hsub he) (hsub hf) hne)
    (fun _ => 1) 1 zero_le_one (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,one_mul] at h
  have hc : (S.card:ℝ) ≤ D.card := Nat.cast_le.mpr (Finset.card_le_card hsub)
  have := H.pos
  have := zero_lt_one.trans_le hl
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hc (by unfold longPrice; positivity)) hR.le)

def excessRate (A C b U l : ℝ) :=
  A*(C + (C*longPrice b U (14*log l)+1))/l

theorem zero (hw : Dense w) (A C b U : ℝ) :
    Tendsto (fun i => excessRate A C b U (Λ i)) atTop (𝓝 0) := by
  have h := ((log_ratio hw.gap_top).const_mul (C*64*(4*U/b+2)*14)).add
    ((tendsto_const_nhds (x := C+1)).div_atTop hw.gap_top)
  have ht := h.const_mul A
  simp only [mul_zero,zero_add] at ht
  refine ht.congr fun i => ?_
  unfold excessRate longPrice
  ring

theorem rate {n : ℕ} {X : Fin n → ℝ} {D : Bins} {v d l A C : ℝ}
    (hb : 0 < b) (hu : 0 < U) (hd : 0 < d) (hl : 1 ≤ l) (ha : 0 ≤ A)
    (hv : Valid v D) (hn : Good f X v d l b U) (hc : (D.card:ℝ)/d ≤ C) :
    A*((D.card:ℝ)/d + squares f X (longs D (splitAt d l))/d)/l ≤ excessRate A C b U l := by
  have hp := zero_lt_one.trans_le hl
  have hh := log_nonneg hl
  have h := div_le_div_of_nonneg_right (hn D hv) hd.le
  rw [add_div,div_self hd.ne',mul_div_right_comm] at h
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hc
    (h.trans (add_le_add (mul_le_mul_of_nonneg_right hc ?_) le_rfl))) ha) hp.le
  unfold longPrice
  positivity

end OracleCount.Penalised.Extreme.Fast.AttainedNoise

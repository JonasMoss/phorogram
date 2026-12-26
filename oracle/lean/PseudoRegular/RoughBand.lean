module

public import PseudoRegular.PhaseChain
public import PseudoRegular.RoughSlack
import Mathlib.Tactic

open MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- Uniform tail for all admissible runs with one fixed count, before
subtracting the deterministic spacing penalty. -/
theorem rough_band {δ L t : ℝ} (hd : 0 < δ) (hl : 1 ≤ L) (q m j : ℕ)
    (hu : 1 ≤ roughLevel L q t) :
    let u := roughLevel L q t
    let K := phaseNetSize (1+binRate+q/L) L
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussLaw.real E ≤ (K^2 + K)*exp (-u) ∧
      ∀ g ∉ E, ∀ r : ScanRun m j, r.q = q → L ≤ r.len δ → r.len δ ≤ 2*L →
        r.noise δ g ≤ 2*√((6*binRate*L+q)*u)+2010*u := by
  let B := 1+binRate+q/L
  let S := fun r : ScanRun m j => r.q = q ∧ L ≤ r.len δ ∧ r.len δ ≤ 2*L
  have hL := zero_lt_one.trans_le hl
  have hv := binRate_pos
  have hq : 0 ≤ (q:ℝ)/L := by positivity
  have hB : 1 ≤ B := by unfold B; linarith
  have hvB : binRate ≤ B := by unfold B; linarith
  have hS (r) (h : S r) : r.len δ ≤ 2*L ∧ r.freq δ ≤ B := by
    refine ⟨h.2.2,le_trans (b := (q:ℝ)/L) ?_ (by unfold B; linarith)⟩
    have hw := r.hw
    have hh := h.2.1
    rw [ScanRun.len,Nat.cast_mul,h.1] at hh
    rw [ScanRun.freq,div_le_div_iff₀ (by positivity) hL]
    linarith
  obtain ⟨T,E,hT,hTS,hm,he,hg⟩ := phase_chain hd hl hB hvB hu S hS
  have hV : 0 < 6*binRate*L+q := by positivity
  have hE (r) (h : r ∈ T) : r.energy δ ≤ 6*binRate*L+q := by
    refine (r.energy_rough hd).trans ?_
    rw [(hTS r h).1]
    linarith [mul_le_mul_of_nonneg_left (hTS r h).2.2 hv.le]
  obtain ⟨F,hm',he',hf⟩ := phase_finite T (fun r => r.noise δ)
    (fun r => (r.noise_continuous δ).measurable)
    (fun r h => r.noise_tail hd hV (hE r h) (zero_lt_one.trans_le hu))
  refine ⟨E ∪ F,hm.union hm',?_,?_⟩
  · rw [add_mul]
    exact (measureReal_union_le E F).trans (add_le_add he
      (he'.trans (mul_le_mul_of_nonneg_right hT (exp_pos _).le)))
  intro g h r hr hr1 hr2
  obtain ⟨s,hs,_,hh⟩ := hg g (fun h' => h (.inl h')) r ⟨hr,hr1,hr2⟩
  have hs' := hf g (fun h' => h (.inr h')) s hs
  linarith only [hh,hs']

end OracleCount.PseudoRegular

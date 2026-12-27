module
public import HaarRisk.CartAlign
public import HaarRisk.CartAnchor
import Mathlib.Tactic

/-! Finite phase cover for the capped score. The probability bounds and
the lower means at the sites are hypotheses. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Grid
open Long

/-- Budget of a comparison within one octave, in terms of the relative
length difference. The last term accounts for possible localization failure. -/
theorem nearby {ε p drop : ℝ} (he' : ε ≤ 0.00000133)
    (hp : p ≤ ε/4+13*(0.8+1.15*17.5)*ε+
      4.45*(0.574*128*2.76+13.3*0.3025*2.76+0.92*2.76)*ε)
    (hd : drop ≤ 10*p+8*ε+40/(2^21)^6) :
    drop < 0.017 := by linarith

/-- Round to the nearest grid site, allowing both ends of the octave. -/
theorem cover (s : Phase) :
    ∃ k : ℕ, k ≤ 262144 ∧ |s.val - (k:ℝ)/262144| ≤ 1/524288 := by
  let a := 262144*s.val + 1/2
  let k := ⌊a⌋₊
  have hlo : 0 ≤ a := by unfold a; linarith [s.property.1]
  have hk : (k:ℝ) ≤ a := Nat.floor_le hlo
  have hk' : a < (k:ℝ)+1 := Nat.lt_floor_add_one a
  have hub : (k:ℝ) < 262145 := by unfold a at hk; linarith [s.property.2]
  have hnat : k < 262145 := by exact_mod_cast hub
  refine ⟨k, Nat.le_of_lt_succ hnat, ?_⟩
  unfold a at hk hk'
  rw [abs_le]
  constructor <;> linarith

/-- The interpolation loss is paid once, then the bound on all
remaining doublings is paid once. -/
theorem sufficient {B C : ℕ → Phase → ℝ} (sites : ℕ → ℝ)
    (hgrid : ∀ k ≤ 262144, 3.08 ≤ sites k)
    (hnear : ∀ (s : Phase) (k : ℕ), k ≤ 262144 →
       |s.val - (k:ℝ)/262144| ≤ 1/524288 → sites k - B 0 s < 0.017)
    (hdrop : ∀ n s, B n s - B (n+1) s ≤ Align.score 20 2.72*0.55^n)
    (hcost : ∀ n s, B n s ≤ C n s) :
    ∃ ε > 0, ∀ n s, 3.001 + ε ≤ C n s := by
  have hstart (s : Phase) : 3.063 ≤ B 0 s := by
    obtain ⟨k,hk,hd⟩ := cover s
    linarith [hgrid k hk, hnear s k hk hd]
  have h := finite_certificate (c := 3.001) (by norm_num [Align.score]) (by norm_num)
    (by norm_num) hdrop (fun _ : Unit => Set.univ) (fun _ => 3.063)
    (fun s => ⟨(), Set.mem_univ s⟩) (fun _ s _ => hstart s)
    (by intro i; linarith [Align.budgets.2.2.1])
  obtain ⟨ε, he, hb⟩ := h
  exact ⟨ε, he, fun n s => (hb n s).trans (hcost n s)⟩

open MeasureTheory

/-- For the single joint conclusion, require rejection at every fixed
grid site. Any false conclusion needs rejection at one specific true null.
The sites may reuse randomness. -/
theorem all_sites {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B C : ℕ → Phase → ℝ} (sites : ℕ → ℝ)
    (pass : ℕ → Set Ω)
    (htest : ∀ k ≤ 262144, sites k ≤ 3.08 → μ.real (pass k) ≤ 0.0001)
    (hnear : ∀ (s : Phase) (k : ℕ), k ≤ 262144 →
       |s.val - (k:ℝ)/262144| ≤ 1/524288 → sites k - B 0 s < 0.017)
    (hdrop : ∀ n s, B n s - B (n+1) s ≤ Align.score 20 2.72*0.55^n)
    (hcost : ∀ n s, B n s ≤ C n s)
    (hnull : ¬ ∃ ε > 0, ∀ n s, 3.001 + ε ≤ C n s) :
    μ.real {ω | ∀ k ≤ 262144, ω ∈ pass k} ≤ 0.0001 := by
  have hbad : ¬ ∀ k ≤ 262144, 3.08 ≤ sites k :=
    fun hgrid => hnull (sufficient sites hgrid hnear hdrop hcost)
  push Not at hbad
  obtain ⟨k, hk, hsmall⟩ := hbad
  have hsub : {ω | ∀ j ≤ 262144, ω ∈ pass j} ⊆ pass k :=
    fun _ hω => hω k hk
  exact (measureReal_mono hsub).trans (htest k hk hsmall.le)

end OracleCount.Cart.Grid

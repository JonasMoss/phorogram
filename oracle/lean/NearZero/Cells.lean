module
public import SharpRisk.MassVar
public import Penalised.Comparison
import Mathlib.Tactic

/-! Bounds on the heights of all wide bins from the counts in a fixed grid of cells. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory SharpRisk Penalised

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {w T l s : ℝ}

theorem mass_mono (X : Fin n → ℝ) {a b l s : ℝ} (h1 : a ≤ l) (h2 : l ≤ s) (h3 : s ≤ b) :
    sampleMass X l s ≤ sampleMass X a b := by
  have e1 := sampleMass_split (X := X) (h1.trans h2) h3
  have e2 := sampleMass_split (X := X) h1 h2
  linarith [(mass_bounds X a l).1,(mass_bounds X s b).1]

theorem mass_cells (hw : 0 < w) {i j : ℕ} (hij : i ≤ j) :
    sampleMass X (i*w) (j*w) = ∑ k ∈ Finset.Ico i j, sampleMass X (k*w) ((k+1:ℕ)*w) := by
  induction j, hij using Nat.le_induction with
  | base => rw [sampleMass_eq X le_rfl]; simp
  | succ j hij ih =>
    rw [Finset.sum_Ico_succ_top hij,← ih,sampleMass_split]
    · gcongr
    · gcongr; simp

/-- The cells that meet [l,s). -/
theorem cell_range (hw : 0 < w) (hl : 0 ≤ l) (hs : w ≤ s-l) :
    ⌊l/w⌋₊ ≤ ⌈s/w⌉₊ ∧ (⌊l/w⌋₊:ℝ)*w ≤ l ∧ s ≤ (⌈s/w⌉₊:ℝ)*w ∧
      ((⌈s/w⌉₊:ℝ)-⌊l/w⌋₊)*w ≤ 3*(s-l) := by
  have h1 := Nat.floor_le (div_nonneg hl hw.le)
  have h2 := Nat.le_ceil (s/w)
  have h3 := Nat.lt_floor_add_one (l/w)
  have h4 := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ s) hw.le)
  have h5 : l/w ≤ s/w := div_le_div_of_nonneg_right (by linarith) hw.le
  refine ⟨by exact_mod_cast h1.trans (h5.trans h2),(le_div_iff₀ hw).mp h1,(div_le_iff₀ hw).mp h2,?_⟩
  have h6 : ((⌈s/w⌉₊:ℝ)-⌊l/w⌋₊)*w ≤ (s/w-l/w+2)*w :=
    mul_le_mul_of_nonneg_right (by linarith) hw.le
  have h7 : (s/w-l/w+2)*w = s-l+2*w := by field_simp
  linarith

theorem height_cap (hw : 0 < w) (hl : 0 ≤ l) (hs : w ≤ s-l)
    (hT : ∀ k : ℕ, (k:ℝ)*w < s → sampleMass X (k*w) ((k+1:ℕ)*w) ≤ w*T) :
    sampleHeight X l s ≤ 3*T := by
  obtain ⟨h1,h2,h3,h4⟩ := cell_range hw hl hs
  have hT0 : 0 ≤ T := by
    have := (mass_bounds X _ _).1.trans (hT 0 (by simp; linarith))
    exact nonneg_of_mul_nonneg_right this hw
  rw [sampleHeight,div_le_iff₀ (by linarith)]
  refine (mass_mono X h2 (by linarith) h3).trans ?_
  rw [mass_cells hw h1]
  refine (Finset.sum_le_card_nsmul _ _ (w*T) fun k hk => hT k ?_).trans ?_
  · have := Nat.lt_ceil.mp (Finset.mem_Ico.mp hk).2
    exact (lt_div_iff₀ hw).mp this
  · rw [Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h1]
    nlinarith [mul_le_mul_of_nonneg_right h4 hT0]

/-- Chebyshev for the mass of a fixed bin. -/
theorem mass_tail (hD : Dens f g) (hn : 0 < n) {b : ℝ} (hb : 0 < b) (hl : 0 ≤ l) (hls : l ≤ s) (hs : s ≤ 1)
    (hq : prim f s-prim f l ≤ b) :
    (iidLaw (densLaw f) n).real {X | 2*b < sampleMass X l s} ≤ 1/(n*b) := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1,h2⟩ := hD.mass_var hn hl hls hs
  have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => sq_nonneg _) h1 (b^2)
  have h4 : (iidLaw (densLaw f) n).real {X | 2*b < sampleMass X l s} ≤
      (iidLaw (densLaw f) n).real {X | b^2 ≤ massErr f X l s^2} := by
    refine measureReal_mono fun X hX => ?_
    change 2*b < _ at hX
    exact pow_le_pow_left₀ hb.le (by unfold massErr; linarith) 2
  rw [le_div_iff₀ (by positivity)]
  have h5 : b^2*(iidLaw (densLaw f) n).real {X | 2*b < sampleMass X l s} ≤ b/n :=
    ((mul_le_mul_of_nonneg_left h4 (sq_nonneg b)).trans h3).trans
      (h2.trans (div_le_div_of_nonneg_right hq hn'.le))
  rw [le_div_iff₀ hn'] at h5
  nlinarith

end OracleCount.NearZero

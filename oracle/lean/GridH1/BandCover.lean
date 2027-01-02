module

public import GridH1.RunCount

/-! Counting a union of rational bands. Windows can overlap and may be
chosen after the data and the strict fit are known. -/
open Set MeasureTheory Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

structure BandWindow where
  l : ℝ
  r : ℝ
  R : ℝ
  v : ℝ

variable {f g : ℝ → ℝ} {n G m : ℕ} {X : Fin n → ℝ} {P : Bins}
  {s : ℕ → ℕ}

def BandWindow.Valid (b : BandWindow) (g : ℝ → ℝ) (n G : ℕ) : Prop :=
  b.l ≤ b.r ∧ 0 ≤ b.v ∧
    2*(∫ z in b.l..b.r, |g z|)+b.v < 1/(((n:ℝ)/G)*b.R^2)/4

def BandWindow.cost (b : BandWindow) (f g : ℝ → ℝ) (n G : ℕ) : ℝ :=
  1 + (27*n*G*(b.r-b.l)^2*(b.v+2*((∫ z in b.l..b.r, |g z|)-|f b.r-f b.l|)))^(1/3:ℝ)

def BandWindow.bins (b : BandWindow) (X : Fin n → ℝ) (G m : ℕ) (s : ℕ → ℕ) : Bins :=
  ((Finset.range m).filter fun i : ℕ => b.l ≤ (s i:ℝ)/G ∧ (s (i+1):ℝ)/G ≤ b.r ∧
    band ((n:ℝ)/G) b.R b.v (binHeight X G s i)).image
      fun i => ((s i:ℝ)/G,(s (i+1):ℝ)/G)

theorem BandWindow.card_le (b : BandWindow) (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (strict : Unmergeable f X P) (hf : Dens f g) (hn : 0 < n) (hg : 0 < G)
    (hb : b.Valid g n G) :
    ((b.bins X G m s).card:ℝ) ≤ b.cost f g n G := by
  let S := (Finset.range m).filter fun i : ℕ => b.l ≤ (s i:ℝ)/G ∧ (s (i+1):ℝ)/G ≤ b.r ∧
    band ((n:ℝ)/G) b.R b.v (binHeight X G s i)
  have h := band_card_cube seq fit strict hf hn hg hb.1 hb.2.1 hb.2.2 S (by
    intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_range.mp hi,h⟩)
  refine le_trans (b := (S.card:ℝ)) (Nat.cast_le.mpr Finset.card_image_le) ?_
  unfold cost
  have he : 0 ≤ (∫ z in b.l..b.r, |g z|)-|f b.r-f b.l| := by
    rw [hf.ftc]
    exact sub_nonneg.mpr (intervalIntegral.abs_integral_le_integral_abs hb.1)
  have hv := hb.2.1
  by_cases hs : (S.card:ℝ) ≤ 1
  · exact hs.trans (le_add_of_nonneg_right (by positivity))
  have hp := Real.rpow_le_rpow (pow_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) 3) h
    (by positivity : 0 ≤ (1/3:ℝ))
  rw [show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,Real.pow_rpow_inv_natCast
    (sub_nonneg.mpr (le_of_not_ge hs)) (by decide)] at hp
  push_cast at hp
  rw [one_div]
  linarith only [hp]

def bandUnion (W : Finset BandWindow) (X : Fin n → ℝ) (G m : ℕ) (s : ℕ → ℕ) : Bins :=
  W.biUnion fun b => b.bins X G m s

theorem bandUnion_card (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (strict : Unmergeable f X P) (hf : Dens f g) (hn : 0 < n) (hg : 0 < G)
    (W : Finset BandWindow) (hw : ∀ b ∈ W, b.Valid g n G) :
    ((bandUnion W X G m s).card:ℝ) ≤ ∑ b ∈ W, b.cost f g n G := by
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun b hb => b.card_le seq fit strict hf hn hg (hw b hb)

end OracleCount.GridH1

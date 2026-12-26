module
public import Penalised.FastAttain
import Mathlib.Tactic

/-! Sufficient piecewise Hölder assumptions for the comparison construction. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open MeasureTheory Real Set Filter

variable {f g : ℝ → ℝ} {a b B H : ℝ} {P : Bins} {k : ℕ}

def FlatPiece (f g : ℝ → ℝ) (p : Cell) :=
  (∀ x ∈ Icc p.1 p.2, f x = f p.1) ∧ (∀ x ∈ Ioo p.1 p.2, g x = 0)

def SlopePiece (f g : ℝ → ℝ) (a b B H : ℝ) (k : ℕ) (p : Cell) :=
  (∀ x ∈ Ioo p.1 p.2, b ≤ speed f g x ∧ speed f g x ≤ B) ∧
  ∀ e, Subcell e p →
    Oscillation (fun x => f x ^ a) (Icc e.1 e.2) b H (e.2-e.1) k ∧
    Oscillation (fun x => f x ^ (a-1)) (Icc e.1 e.2) b H (e.2-e.1) k ∧
    Oscillation (fun x => g x ^ 2) (Ioo e.1 e.2) b H (e.2-e.1) k ∧
    Oscillation (speed f g) (Ioo e.1 e.2) b H (e.2-e.1) k

theorem layout_of_holder (hb : 0 < b) (hB : 0 < B) (hh : 0 ≤ H) (hk : 0 < k)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hp : Valid b P) (hi : IntervalIntegrable (speed f g) volume 0 1)
    (hd : ∀ p ∈ P, ∀ x ∈ Ioo p.1 p.2, HasDerivAt f (g x) x)
    (hs : ∀ p ∈ P, FlatPiece f g p ∨ SlopePiece f g a b B H k p) :
    Layout f g a b B P (k+1) := by
  have bound (p) (h : p ∈ P) (hl : ∀ x ∈ Ioo p.1 p.2, b ≤ speed f g x ∧ speed f g x ≤ B)
      (e) (he : Subcell e p) :
      b*(e.2-e.1) ≤ inc (speed f g) e ∧ inc (speed f g) e ≤ B*(e.2-e.1) := by
    obtain ⟨l,_,r⟩ := hp.1.proper p h
    have hi' := hi.mono_set (show uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 by
      rw [uIcc_of_le he.2.1.le,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (l.trans he.1) (he.2.2.trans r))
    have sub : Ioo e.1 e.2 ⊆ Ioo p.1 p.2 := Ioo_subset_Ioo he.1 he.2.2
    constructor
    · simpa only [inc,intervalIntegral.integral_const,smul_eq_mul,mul_comm b] using
        intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le intervalIntegrable_const hi'
          (fun x hx => (hl x (sub hx)).1)
    simpa only [inc,intervalIntegral.integral_const,smul_eq_mul,mul_comm B] using
      intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le hi' intervalIntegrable_const
        (fun x hx => (hl x (sub hx)).2)
  refine ⟨hb,hB,hp,hi,?_,?_⟩
  · intro p h
    rcases hs p h with ⟨_,hz⟩|hsl
    · left
      have hl := (hp.1.proper p h).2.1
      have hz' (x) (hx : x ∈ Ioo p.1 p.2) : speed f g x = 0 := by
        simp [speed,hz x hx]
      have hsub := hp.1.proper p h
      have hi' := hi.mono_set (show uIcc p.1 p.2 ⊆ uIcc (0:ℝ) 1 by
        rw [uIcc_of_le hl.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hsub.1 hsub.2.2)
      apply le_antisymm
      · simpa [inc] using intervalIntegral.integral_mono_on_of_le_Ioo hl.le hi'
          intervalIntegrable_const (fun x hx => (hz' x hx).le)
      simpa [inc] using intervalIntegral.integral_mono_on_of_le_Ioo hl.le
        intervalIntegrable_const hi' (fun x hx => (hz' x hx).ge)
    exact .inr (bound p h hsl.1)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (H/b^k)] with L hl hbig
  intro p h e he hw
  have sub := Ioo_subset_Ioo he.1 he.2.2
  have sub' := Icc_subset_Icc he.1 he.2.2
  have hder := fun x hx => hd p h x (sub hx)
  rcases hs p h with ⟨hc,hz⟩|hsl
  · have hv (z : ℝ) : Varies (1-1/L) (Icc e.1 e.2) (fun x => f x ^ z) := by
      intro x hx y hy
      change (1-1/L)*f x^z ≤ f y^z
      rw [hc x (sub' hx),hc y (sub' hy)]
      exact mul_le_of_le_one_left (rpow_nonneg (hf p.1 ⟨(hp.1.proper p h).1, (hp.1.proper p h).2.1.le.trans (hp.1.proper p h).2.2⟩).le _) (by linarith [show 0 < 1/L by positivity])
    refine ⟨hder,hv _,hv _,?_,?_⟩
    · intro x hx y hy
      simp [hz _ (sub hx),hz _ (sub hy)]
    intro x hx y hy
    simp [speed,hz _ (sub hx),hz _ (sub hy)]
  have hpos := mul_pos hb (sub_pos.mpr (hp.1.proper p h).2.1)
  have hn := hpos.trans_le (bound p h hsl.1 p ⟨le_rfl,(hp.1.proper p h).2.1,le_rfl⟩).1
  have hw' := hw.resolve_left hn.ne'
  obtain ⟨hv,hc,hg,hs'⟩ := hsl.2 e he
  exact ⟨hder,varies_of_oscillation hb hh hk hl hbig hw' hv,
    varies_of_oscillation hb hh hk hl hbig hw' hc,
    varies_of_oscillation hb hh hk hl hbig hw' hg,
    varies_of_oscillation hb hh hk hl hbig hw' hs'⟩

end OracleCount.Penalised.Extreme.Fast.Bias

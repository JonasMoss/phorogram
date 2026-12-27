module
public import Penalised.Clip
public import Penalised.Consecutive
public import Penalised.Kink
public import Penalised.Rescale
public import Penalised.Tube
import Mathlib.Tactic

/-! A deterministic comparison on a 10-unit tube, with unrestricted
exterior data. All normalised energies use the same affine recentering. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {L R a b c P δ r : ℝ} {l u v z : List Bin} {y : ℝ → ℝ}

/-- Clipping adds at most two cuts and removes none. Replacing at most
ten interior bins by four changes the original count by at most six in
either direction, so the comparison works for signed prices. -/
theorem clipped_trial (ho : BestEnergy y P L R l) (hv : (v.length : ℝ) ≤ 10)
    (hu : Tiles L a u) (hz : Tiles b R z) (ha : a ≤ c-3) (hb : c+3 ≤ b)
    (he : total (energy y) l ≤ total (energy y) u + total (energy y) v + total (energy y) z)
    (hn : l.length ≤ u.length + v.length + z.length ∧ u.length + v.length + z.length ≤ l.length + 2) :
    total (energy y) (trial a b c) ≤ total (energy y) v + 6*|P| := by
  have ht := ho _ ((hu.join (trial_tiles ha hb)).join hz)
  have hc : (u.length:ℝ) + 4 + z.length ≤ l.length + 6 := by
    exact_mod_cast (show u.length + 4 + z.length ≤ l.length + 6 by omega)
  have hc' : (l.length:ℝ) ≤ (u.length:ℝ) + 4 + z.length + 6 := by
    have hv' : v.length ≤ 10 := by exact_mod_cast hv
    exact_mod_cast (show l.length ≤ u.length + 4 + z.length + 6 by omega)
  have h₁ := (le_abs_self (P * ((u.length:ℝ)+4+z.length-l.length))).trans
    (show |P * ((u.length:ℝ)+4+z.length-l.length)| ≤ |P| * 6 by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _))
  have h₂ : (trial a b c).length = 4 := rfl
  simp only [List.length_append,h₂,Nat.cast_add,Nat.cast_ofNat] at ht
  simp only [total,List.map_append,List.sum_append] at ht he ⊢
  linarith

/-- If the noise budget plus the penalty budget is smaller than one
missed kink, all three visits belong to the original tiling. -/
theorem energy_knots (hl : Tiles L R l) (ho : BestEnergy y P L R l)
    (hL : L ≤ c-4) (hR : c+4 ≤ R) (hr : 0 < r) (hr' : r ≤ 1/32)
    (hd : δ ≤ 1/2) (hbudget : 112*δ + 6*|P| < r/2)
    (h : ∀ t, c-5 ≤ t → t ≤ c+5 → |y t - tent c t| ≤ δ) :
    ∀ w : ℝ, w = c-3/2 ∨ w = c ∨ w = c+3/2 →
      ∃ t, |t-w| ≤ r ∧ HasCut L R t l := by
  obtain ⟨a,b,u,v,z,ha,hb,hu,hv,hz,he,hn,hback⟩ := double_clip hl hL hR y
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have h₁ : a ≤ c-3 := by linarith
  have h₂ : c+3 ≤ b := by linarith
  have maxBins {s t : ℝ} {k : List Bin} (hk : Tiles s t k) : s + k.length ≤ t := by
    induction hk with
    | nil => simp
    | cons h _ ih => rw [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  have ht := clipped_trial ho (by linarith [maxBins hv]) hu hz h₁ h₂ he hn
  have hi : ∀ t, a ≤ t → t ≤ b → |y t - tent c t| ≤ δ :=
    fun t hta htb => h t (by linarith) (by linarith)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hi a le_rfl hv.ordered)
  have hv' := (abs_le.mp (hv.tube_error hd hi)).2
  have hv₁ : total (energy y) v - total (energy (tent c)) v ≤ 80*δ := by
    nlinarith [mul_le_mul_of_nonneg_left (show b-a ≤ 10 by linarith) hδ]
  have ht₁ : 3 - 32*δ ≤ total (energy y) (trial a b c) := by
    have herr {x z : ℝ} (hx : a ≤ x) (hxz : x+1 ≤ z) (hz : z ≤ b) :=
      (abs_le.mp (energy_error hxz hd (hi x hx (by linarith)) (hi z (by linarith) hz))).1
    have h₃ := herr (x := a) (z := c-3/2) le_rfl (by linarith) (by linarith)
    have h₄ := herr (x := c-3/2) (z := c) (by linarith) (by linarith) (by linarith)
    have h₅ := herr (x := c) (z := c+3/2) (by linarith) (by linarith) (by linarith)
    have h₆ := herr (x := c+3/2) (z := b) (by linarith) (by linarith) le_rfl
    have h₇ := trial_energy h₁ h₂
    simp only [total,trial,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h₇ ⊢
    linarith only [h₃,h₄,h₅,h₆,h₇]
  intro w hw
  have hnear : ∃ t, |t-w| ≤ r ∧ HasCut a b t v := by
    by_contra hmiss
    have hgap := kink_gap hv h₁ h₂ hr hr' hw hmiss
    linarith only [ht₁,ht,hv₁,hgap,hbudget]
  obtain ⟨t,htw,hcut⟩ := hnear
  obtain ⟨h₃,h₄⟩ := abs_le.mp htw
  refine ⟨t,htw,hback t ?_ ?_ hcut⟩ <;> rcases hw with hw|hw|hw <;> linarith

end OracleCount.Penalised.Local

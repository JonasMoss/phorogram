module
public import Penalised.Energy
import Mathlib.Tactic

/-! A clipped length bounds the energy of every tent bin. Missing a kink
loses a fixed amount inside the bin crossing that kink. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local


private def clip (c x : ℝ) := min (max x (c-3/2)) (c+3/2)

private theorem clip_tent (c x : ℝ) :
    tent c x = 3/2 - |clip c x - c| := by
  simp only [tent, clip, abs_eq_max_neg]
  grind

private theorem clip_le {a b : ℝ} (h : a ≤ b) (c : ℝ) :
    |tent c b - tent c a| ≤ clip c b - clip c a ∧ clip c b - clip c a ≤ b-a := by
  have hm : clip c a ≤ clip c b := min_le_min (max_le_max h le_rfl) le_rfl
  constructor
  · rw [clip_tent, clip_tent, sub_sub_sub_cancel_left, abs_sub_comm]
    have hh := abs_abs_sub_abs_le_abs_sub (clip c b - c) (clip c a - c)
    rwa [sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hm)] at hh
  · unfold clip
    grind

private theorem clip_bound {a b : ℝ} (h : a ≤ b) (c : ℝ) :
    energy (tent c) (a,b) ≤ clip c b - clip c a := by
  rcases h.eq_or_lt with rfl | h
  · simp [energy]
  obtain ⟨h₁,h₂⟩ := clip_le h.le c
  apply (div_le_iff₀ (sub_pos.mpr h)).mpr
  rw [← sq_abs, sq]
  exact mul_le_mul h₁ (h₁.trans h₂) (abs_nonneg _) ((abs_nonneg _).trans h₁)

private theorem clip_total {a b : ℝ} {l : List Bin} (h : Tiles a b l) (c : ℝ) :
    total (energy (tent c)) l ≤ clip c b - clip c a := by
  induction h with
  | nil => simp [total]
  | @cons a x b l hax _ ih =>
    change energy (tent c) (a,x) + total (energy (tent c)) l ≤ _
    linarith only [ih, clip_bound (show a ≤ x by linarith) c]

private theorem kink_core {c r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1/32)
    (hz : z = c-3/2 ∨ z = c ∨ z = c+3/2) :
    energy (tent c) (z-r,z+r) ≤ clip c (z+r) - clip c (z-r) - r/2 := by
  rcases hz with hz|hz|hz <;> subst z
  · have h₁ : tent c (c-3/2+r) = r := by unfold tent; rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    have h₂ : tent c (c-3/2-r) = 0 := by unfold tent; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    have h₃ : clip c (c-3/2+r) - clip c (c-3/2-r) = r := by unfold clip; grind
    simp only [energy,h₁,h₂,h₃]
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have h₁ : tent c (c+r) = tent c (c-r) := by simp [tent]
    have h₂ : clip c (c+r) - clip c (c-r) = 2*r := by unfold clip; grind
    simp only [energy,h₁,h₂,sub_self,zero_pow two_ne_zero,zero_div]
    linarith
  · have h₁ : tent c (c+3/2+r) = 0 := by unfold tent; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have h₂ : tent c (c+3/2-r) = r := by unfold tent; rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
    have h₃ : clip c (c+3/2+r) - clip c (c+3/2-r) = r := by unfold clip; grind
    simp only [energy,h₁,h₂,h₃]
    rw [div_le_iff₀ (by linarith)]
    linarith

private theorem clip_deficit {a b c r z : ℝ} {l : List Bin}
    (hl : Tiles a b l) (ha : a ≤ z-r) (hb : z+r ≤ b)
    (hr : 0 < r) (hr' : r ≤ 1/32)
    (hz : z = c-3/2 ∨ z = c ∨ z = c+3/2)
    (hmiss : ¬∃ t, |t-z| ≤ r ∧ HasCut a b t l) :
    total (energy (tent c)) l ≤ clip c b - clip c a - r/2 := by
  induction hl with
  | nil => linarith
  | @cons a x b l hax ht ih =>
    change energy (tent c) (a,x) + total (energy (tent c)) l ≤ _
    by_cases hx : x ≤ z-r
    · have hm : ¬∃ t, |t-z| ≤ r ∧ HasCut x b t l := by
        rintro ⟨t,hd,u,v,hu,hv,rfl⟩
        exact hmiss ⟨t,hd,(a,x)::u,v,.cons hax hu,hv,rfl⟩
      linarith only [clip_bound (show a ≤ x by linarith) c, ih hx hb hm]
    have hx' : z+r ≤ x := by
      by_contra! hc
      exact hmiss ⟨x,abs_le.mpr ⟨by linarith, by linarith⟩,
        [(a,x)],l,.cons hax (.nil _),ht,rfl⟩
    have hzr : z-r ≤ z+r := by linarith
    linarith only [clip_total ht c, energy_split (tent c) ha (hzr.trans hx'),
      energy_split (tent c) hzr hx', clip_bound ha c, clip_bound hx' c,
      kink_core hr hr' hz]

/-- A partition missing the radius-r neighbourhood of any one of the three
kinks of the unit tent loses at least r/2 relative to the exact fit. -/
theorem kink_gap {a b c r z : ℝ} {l : List Bin} (hl : Tiles a b l)
    (ha : a ≤ c-3) (hb : c+3 ≤ b) (hr : 0 < r) (hr' : r ≤ 1/32)
    (hz : z = c-3/2 ∨ z = c ∨ z = c+3/2)
    (hmiss : ¬∃ t, |t-z| ≤ r ∧ HasCut a b t l) :
    total (energy (tent c)) l ≤ 3 - r/2 := by
  have h₁ : a ≤ z-r := by rcases hz with h|h|h <;> linarith
  have h₂ : z+r ≤ b := by rcases hz with h|h|h <;> linarith
  refine (clip_deficit hl h₁ h₂ hr hr' hz hmiss).trans ?_
  have h₃ : c-3/2 ≤ clip c a := le_min (le_max_right _ _) (by linarith)
  have h₄ : clip c b ≤ c+3/2 := min_le_right _ _
  linarith only [h₃,h₄]

end OracleCount.Penalised.Local

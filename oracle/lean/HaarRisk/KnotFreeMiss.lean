module

public import HaarRisk.KnotFreeAnchor
import Mathlib.Tactic

/-! # A missed peak gives one unit of penalised score

See oracle/notes/knot-stein.md, "Three peaks force a movable cut". -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
variable {B D : Bins} {δ L l r p c A a ε : ℝ} {Y : ℝ → ℝ}

private theorem quiet_score (hd : 0 < δ) (hp : 0 ≤ p) (hD : Piece l r D)
    (hw : ∀ e ∈ D, δ ≤ e.2 - e.1) (hlr : l < r) (hlen : r-l ≤ 6*δ)
    (hY : ∀ t, l ≤ t → t ≤ r → IsKnot D t → |Y t| ≤ 1) :
    score Y p D ≤ 24/δ-p := by
  have hne : D.Nonempty := by
    obtain ⟨e,he,_⟩ := hD.covers l ⟨le_rfl,hlr⟩
    exact ⟨e,he⟩
  have hcard : 1 ≤ (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hsum := Finset.sum_le_sum hw
  rw [Finset.sum_const, nsmul_eq_mul, telescope hD hlr.le (fun t => t)] at hsum
  have hcard' : (D.card : ℝ) ≤ 6 := (mul_le_mul_iff_left₀ hd).mp (hsum.trans hlen)
  have he (e : ℝ × ℝ) (he : e ∈ D) : energy Y e.1 e.2 ≤ 4/δ := by
    obtain ⟨hl,hm,hr⟩ := hD.proper _ he
    have h1 := abs_le.mp (hY e.1 hl (hm.le.trans hr) (left_knot hD he))
    have h2 := abs_le.mp (hY e.2 (hl.trans hm.le) hr (right_knot hD he))
    refine div_le_div₀ (by norm_num) ?_ hd (hw _ he)
    exact (sq_le_sq' (b := (2:ℝ)) (by linarith) (by linarith)).trans (by norm_num)
  have h := Finset.sum_le_sum he
  rw [Finset.sum_const,nsmul_eq_mul] at h
  rw [score, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith only [h, mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ 4/δ),
    mul_le_mul_of_nonneg_right hcard hp, show (6:ℝ) * (4/δ) = 24/δ by ring]

private theorem peak_score (hd : 0 < δ) (hA : 2 < A)
    (hl : δ ≤ c-l) (hr : δ ≤ r-c) (hl' : c-l ≤ 3*δ) (hr' : r-c ≤ 3*δ)
    (hc : A-1 ≤ Y c) (h1 : |Y l| ≤ 1) (h2 : |Y r| ≤ 1) (p : ℝ) :
    2*(A-2)^2/(3*δ)-2*p ≤ score Y p (pair l c r) := by
  have hleft : (A-2)^2/(3*δ) ≤ energy Y l c :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) (by linarith [(abs_le.mp h1).2]) 2)
      (hd.trans_le hl) hl'
  have hright : (A-2)^2/(3*δ) ≤ energy Y c r := by
    rw [energy, sub_sq_comm (Y r)]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) (by linarith [(abs_le.mp h2).2]) 2)
      (hd.trans_le hr) hr'
  rw [pair_score (by linarith : l < c) (by linarith : c < r),mul_div_assoc]
  linarith only [hleft,hright]

def Improves (Y : ℝ → ℝ) (p δ L a ε : ℝ) (B : Bins) : Prop :=
  ∃ C, Valid δ L C ∧ score Y p B + ε ≤ score Y p C ∧
    ∀ t, t ≤ a ∨ a+26*δ ≤ t → (IsKnot C t ↔ IsKnot B t)

theorem center_inside (hd : 0 < δ) (hc : Center a δ c) :
    a+5*δ ≤ c ∧ c ≤ a+20*δ := by
  rcases hc with rfl|rfl|rfl <;> constructor <;> linarith

theorem miss (hd : 0 < δ) (hp : 0 ≤ p) (hA : 2 < A)
    (hbig : 1 ≤ 2*(A-2)^2/(3*δ)-24/δ-3*p)
    (hB : Valid δ L B) (ha : 0 ≤ a) (hb : a+26*δ ≤ L) (hs : Success Y a δ A)
    (hc : Center a δ c) (hmiss : ∀ t, IsKnot B t → δ/16 ≤ |t-c|) (hε : ε ≤ 1) :
    Improves Y p δ L a ε B := by
  obtain ⟨hc1,hc2⟩ := center_inside hd hc
  obtain ⟨C,l,hC,hsc,hl,hkl,hBC,hCB⟩ :=
    anchor (x := c-2*δ) hd hp hB (by linarith) (by linarith) Y
  obtain ⟨D,r,hD,hsd,hr,hkr,hCD,hDC⟩ :=
    anchor (x := c+2*δ) hd hp hC (by linarith) (by linarith) Y
  obtain ⟨hl1,hl2⟩ := abs_le.mp hl
  obtain ⟨hr1,hr2⟩ := abs_le.mp hr
  have hl0 : 0 ≤ l := by linarith
  have hrL : r ≤ L := by linarith
  have hlr : l < r := by linarith
  have hI := inside hD.1 hl0 hrL (hCD _ hkl) hkr
  have hsub : insideBins D l r ⊆ D := Finset.filter_subset _ _
  have hy (t : ℝ) (ht : l ≤ t) (ht' : t ≤ r) (hk : IsKnot D t) : |flat Y a t| ≤ 1 := by
    apply hs.quiet c hc t _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    rcases hDC _ hk with h|rfl
    · rcases hCB _ h with h|rfl
      · exact hmiss _ h
      · linarith [neg_le_abs (c-2*δ-c)]
    · linarith [le_abs_self (c+2*δ-c)]
  have hmax := quiet_score (Y := flat Y a) hd hp hI (fun e he => hD.2 _ (hsub he)) hlr
    (by linarith) (by
      intro t ht ht' hk
      apply hy t ht ht'
      intro e he hlt
      by_cases he' : e ∈ insideBins D l r
      · exact hk _ he' hlt
      rcases outside hD.1 hsub hI (Finset.mem_sdiff.mpr ⟨he,he'⟩) hlr with h|h
      · exact h.trans ht
      · exact (hlt.not_ge (ht'.trans h)).elim)
  have hmin := peak_score (Y := flat Y a) hd hA (by linarith : δ ≤ c-l)
    (by linarith : δ ≤ r-c) (by linarith) (by linarith) (hs.peak c hc)
    (hy _ le_rfl hlr.le (hCD _ hkl)) (hy _ hlr.le le_rfl hkr) p
  have hnew := pair_piece (by linarith : l < c) (by linarith : c < r)
  obtain ⟨E,hE,hse,hout,_⟩ := change hD hsub hI hnew
    (pair_width (by linarith) (by linarith)) hl0 hrL hlr Y p
  refine ⟨E,hE,?_,?_⟩
  · rw [score_flat hnew hlr.le Y p a, score_flat hI hlr.le Y p a] at hse
    linarith only [hsc,hsd,hse,hmax,hmin,hbig,hε]
  · intro t ht
    rw [hout t (by rcases ht with ht|ht; exact Or.inl (by linarith); exact Or.inr (by linarith))]
    refine ⟨?_,fun h => hCD _ (hBC _ h)⟩
    intro h
    rcases hDC _ h with h|rfl
    · rcases hCB _ h with h|rfl
      · exact h
      · rcases ht with ht|ht <;> linarith
    · rcases ht with ht|ht <;> linarith

end OracleCount.Knot.Free

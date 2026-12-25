module

public import TameBins.ZoneMapLaw
public import TameBins.GapWinMin
import Mathlib.Tactic

/-!
# Cuts in a window of the line and in other units

`Part.localCut`: a cut for `g` and `n'` in the unit interval is a cut for `f` and `n` in the window,
for the data in the window only. A density that is continuous on the window may be replaced by a
continuous function (`flat`). So a cut is a knot of all best parts of histograms (`cuts_of_localCut`)
and both counts are additive at a cut (`add_of_localCut`). Nothing is assumed about `f` outside of
the window.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Pointwise
noncomputable section
@[expose] public section
namespace TameBins.Zone.Map
open OracleCount (Batch draw Bins FreePartition countIn)
open OracleCount.AlmostSure (PartOn)
open OracleCount.CLT
open Rigid (LocalCut zoomBin zoomBin_inj)

variable {f g : ℝ → ℝ} {n n' : ℕ} {t σ a b p q τ : ℝ} {w w' : Batch} {P : Bins} {ρ : ℝ → Bool}

/-- **A minimizer in other units**, as in `Rigid.zoom_min`. -/
theorem Part.min (h : Part f g n n' t σ a b) (hP : WinMin f n a b w ρ P) :
    WinMin g n' (t + σ * a) (t + σ * b) (zoom t σ w) (fun y => ρ ((y - t) / σ))
      (P.image (zoomBin t σ)) := by
  classical
  have hs := h.pos
  have hab := h.lt
  have hab' := zoom_mono (t := t) hs hab
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.size.ne'
  have hN : (n' : ℝ) ≠ 0 := by exact_mod_cast h.size'.ne'
  have hκ : 0 < σ * n' / n := div_pos (mul_pos hs (by exact_mod_cast h.size'))
    (by exact_mod_cast h.size)
  have back (x : ℝ) : (t + σ * x - t) / σ = x := by field_simp; ring
  obtain ⟨C, hC, e0⟩ := exists_aff hab hP.part
  have e1 : P.image (zoomBin t σ) = C.image (affBin (t + σ * a) (t + σ * b)) := by
    rw [e0, Finset.image_image]
    refine Finset.image_congr fun e _ => ?_
    simp only [Function.comp, zoomBin, affBin, zoom_aff]
  have e2 : markCost f n w ρ P = σ * n' / n * markCost g n' (zoom t σ w)
      (fun y => ρ ((y - t) / σ)) (P.image (zoomBin t σ)) := by
    rw [markCost, markCost, Finset.sum_image fun e _ d _ hed => zoomBin_inj hs hed,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h1, h2, h3⟩ := hP.part.proper e he
    have e3 : markCnt (zoom t σ w) (fun y => ρ ((y - t) / σ)) (zoomBin t σ e) =
        markCnt w ρ e := by
      rw [markCnt, countIn_zoom, markCnt]
      congr 1
      ext x
      simp only [markSet, zoomBin, mem_ofPred_eq, back, add_le_add_iff_left, add_lt_add_iff_left,
        mul_le_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs]
    rw [e3]
    simp only [zoomBin]
    have h4 := (sub_pos.mpr h2).ne'
    have e4 : ∫ x in e.1..e.2, (f x - markCnt w ρ e / (n * (e.2 - e.1))) ^ 2 =
        ∫ x in e.1..e.2, (σ * n' / n) ^ 2 *
        (fun y => (g y - markCnt w ρ e / (n' * ((t + σ * e.2) - (t + σ * e.1)))) ^ 2)
          (t + σ * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le h2.le] at hx
      have h5 := h.eq x ⟨h1.trans hx.1, hx.2.trans h3⟩
      have h6 : f x = n' * σ * g (t + σ * x) / n := by rw [← h5]; field_simp
      simp only [h6]
      rw [← mul_pow]
      congr 1
      rw [show (t + σ * e.2) - (t + σ * e.1) = σ * (e.2 - e.1) by ring]
      field_simp
    rw [e4, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul
      (fun y => (g y - markCnt w ρ e / (n' * ((t + σ * e.2) - (t + σ * e.1)))) ^ 2) hs.ne',
      smul_eq_mul]
    generalize (∫ x in t + σ * e.1..t + σ * e.2, (g x - markCnt w ρ e /
      (n' * ((t + σ * e.2) - (t + σ * e.1)))) ^ 2) = A
    field_simp
  refine ⟨e1 ▸ (partOn_aff hab').mpr (PartOn.free.mpr hC), by rw [back]; exact hP.left,
    by rw [back]; exact hP.right, fun Q hQ => ?_⟩
  obtain ⟨D, hD, rfl⟩ := exists_aff hab' hQ
  have h3 := hP.best _ ((partOn_aff hab).mpr (PartOn.free.mpr hD))
  rw [e2, h.cost hD] at h3
  exact le_of_mul_le_mul_left h3 hκ

/-- **A cut in other units.** The configuration `w'` has the data of `w` in the window. -/
theorem Part.localCut (h : Part f g n n' t σ a b) (hpq : p < q)
    (hw : ∀ S, MeasurableSet S → S ⊆ Ico (t + σ * a) (t + σ * b) →
      countIn S w' = countIn S (zoom t σ w))
    (hτ : LocalCut g n' w' 0 1 (t + σ * p) (t + σ * q) τ) :
    LocalCut f n w a b p q ((τ - t) / σ) := by
  have hs := h.pos
  have hm := (zoom_mono (t := t) hs).monotone
  refine ⟨⟨?_, ?_⟩, fun c d hc hcp hqd hd ρ P hP => ?_⟩
  · rw [lt_div_iff₀ hs]; linarith [hτ.1.1]
  · rw [div_lt_iff₀ hs]; linarith [hτ.1.2]
  · have h1 := ((h.mono hc (by linarith) hd).min hP).same (w' := w') fun S hS hs' =>
      hw S hS (hs'.trans (Ico_subset_Ico (hm hc) (hm hd)))
    obtain ⟨h2, e, he, h3⟩ := hτ.2 _ _ (h.low.trans (hm hc)) (hm hcp) (hm hqd)
      ((hm hd).trans h.high) _ _ h1
    refine ⟨h2, ?_⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    refine ⟨e', he', ?_⟩
    rw [← h3]; simp only [zoomBin]; field_simp; ring

/-! ### A continuous function in place of the density -/

/-- `f` on `[a,b]`, and constant on both sides. -/
def flat (f : ℝ → ℝ) (a b x : ℝ) : ℝ := f (max a (min b x))

theorem flat_eq {x : ℝ} (hx : x ∈ Icc a b) : flat f a b x = f x := by
  rw [flat, min_eq_right hx.2, max_eq_right hx.1]

theorem flat_cont (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : Continuous (flat f a b) :=
  hf.comp_continuous (by fun_prop) fun _ => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem flat_scaled : Normal.Scaled f (flat f a b) 0 1 a b :=
  ⟨one_pos, fun x hx => by rw [zero_add, one_mul, one_mul, flat_eq hx]⟩

/-- The costs depend on the density in the interval only. -/
theorem markCost_flat {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) (hP : PartOn c d P) :
    markCost (flat f a b) n w ρ P = markCost f n w ρ P := by
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hP.proper e he
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le h2.le] at hx
  simp only [flat_eq (f := f) (⟨(hc.trans h1).trans hx.1, hx.2.trans (h3.trans hd)⟩ : x ∈ Icc a b)]

theorem localCut_flat (h : LocalCut f n w a b p q τ) : LocalCut (flat f a b) n w a b p q τ := by
  refine ⟨h.1, fun c d hc hcp hqd hd ρ P hP => h.2 c d hc hcp hqd hd ρ P
    ⟨hP.part, hP.left, hP.right, fun Q hQ => ?_⟩⟩
  have h1 := hP.best Q hQ
  rwa [← markCost_false, markCost_flat hc hd hQ, markCost_flat hc hd hP.part, markCost_false] at h1

/-- **A cut is a knot of all best parts of histograms.** -/
theorem cuts_of_localCut {X : Fin n → ℝ} {D : Set ℝ} (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (hX : Function.Injective X) (hD : Icc a b ⊆ D)
    (h : LocalCut f n (draw n X) a b p q τ) : Gap.Cuts f D X a b p q τ :=
  Gap.cuts_of_local flat_scaled (flat_cont hab hf) hX hD
    (by simpa only [zero_add, one_mul] using localCut_flat h)

/-- **The counts are additive at a cut.** -/
theorem add_of_localCut {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} (hw : IsWin win)
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) (hn : 0 < n) (h : LocalCut f n w a b p q τ)
    {c d : ℝ} (hc : a ≤ c) (hcp : c ≤ p) (hqd : q ≤ d) (hd : d ≤ b) :
    win f n c d w = win f n c τ w + win f n τ d w := by
  have e {l r : ℝ} (h1 : a ≤ l) (h2 : l < r) (h3 : r ≤ b) :
      win f n l r = win (flat f a b) n l r := by
    have k : Normal.Scaled f (flat f a b) 0 1 l r :=
      ⟨one_pos, fun x hx => flat_scaled.eq x ⟨h1.trans hx.1, hx.2.trans h3⟩⟩
    rw [k.win hw h2 n]
    funext w
    simp only [Function.comp, zoom_one, zero_add, one_mul]
  have h1 := hcp.trans_lt h.1.1
  have h2 := h.1.2.trans_le hqd
  rw [e hc (h1.trans h2) hd, e hc h1 (h2.le.trans hd), e (hc.trans h1.le) h2 hd]
  have hg := flat_cont hab hf
  have key := winCounts_split hg hn h1 h2 ((localCut_flat h).2 c d hc hcp hqd hd)
  have n1 := winCounts_nonempty hg hn h1 w
  have n2 := winCounts_nonempty hg hn h2 w
  have b1 := winCounts_bdd hg hn h1 w
  have b2 := winCounts_bdd hg hn h2 w
  rcases hw with rfl | rfl
  · have h3 : IsLeast (winCounts (flat f a b) n c τ w + winCounts (flat f a b) n τ d w)
        (sInf (winCounts (flat f a b) n c τ w) + sInf (winCounts (flat f a b) n τ d w)) :=
      ⟨Set.add_mem_add (Nat.sInf_mem n1) (Nat.sInf_mem n2), by
        rintro _ ⟨i, hi, j, hj, rfl⟩; exact add_le_add (Nat.sInf_le hi) (Nat.sInf_le hj)⟩
    rw [winLo, winLo, winLo, key, h3.csInf_eq]
    push_cast; rfl
  · have h3 : IsGreatest (winCounts (flat f a b) n c τ w + winCounts (flat f a b) n τ d w)
        (sSup (winCounts (flat f a b) n c τ w) + sSup (winCounts (flat f a b) n τ d w)) :=
      ⟨Set.add_mem_add (Nat.sSup_mem n1 b1) (Nat.sSup_mem n2 b2), by
        rintro _ ⟨i, hi, j, hj, rfl⟩; exact add_le_add (le_csSup b1 hi) (le_csSup b2 hj)⟩
    rw [winHi, winHi, winHi, key, h3.csSup_eq]
    push_cast; rfl

end TameBins.Zone.Map

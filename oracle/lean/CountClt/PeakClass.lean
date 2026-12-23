module

public import CountClt.LimitPieces
public import CountClt.PiecesCrit
import Mathlib.Tactic

/-! # Densities with smooth pieces and critical points

Section 10.7 of `oracle/notes/clt-lean.md`. `PeakSmooth`: the density is in the class `Bumpy`, and
away from its critical points it consists of finitely many smooth pieces (`SmoothOff`). The number
of pieces may grow when the distance to the critical points gets small. The densities with finitely
many smooth pieces are in the class (`PieceSmooth.peak`), and so are the positive densities with two
derivatives and f'' ≠ 0 at all zeros of f' (`peak_of_deriv`). A window away from the critical points
behaves as before (`SmoothOff.long_close`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f g f' f'' : ℝ → ℝ} {U : Set ℝ} {Z : Finset ℝ} {v κ Λ ϑ t : ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-! ### The class -/

/-- Finitely many smooth pieces in U: every interval in U without one of finitely many points inside
is a smooth piece. On the closed piece f is continuously differentiable, and its slope is not
zero. -/
def SmoothOff (f : ℝ → ℝ) (U : Set ℝ) : Prop := ∃ E : Finset ℝ, ∀ c d, 0 ≤ c → c < d → d ≤ 1 →
  Icc c d ⊆ U → (∀ e ∈ E, ¬(c < e ∧ e < d)) →
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ y ∈ Icc c d, f y = F y ∧ deriv F y ≠ 0

/-- **Smooth pieces and critical points.** A positive Lipschitz density on [0,1] with finitely many
critical points. Away from them it has finitely many smooth pieces. -/
structure PeakSmooth (f : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  lip : ∃ S : ℝ, 0 < S ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ S*(y - x)
  mass : (∫ x in (0:ℝ)..1, f x) = 1
  crit : ∃ Z : Finset ℝ, (∀ z ∈ Z, ∃ α, CritAt f z α) ∧
    (∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ)) ∧
    ∀ ϑ : ℝ, 0 < ϑ → SmoothOff f (off Z ϑ)

theorem PeakSmooth.bumpy (h : PeakSmooth f) : Bumpy f :=
  ⟨h.pos, h.lip, h.mass, h.crit.imp fun _ h => ⟨h.1, h.2.1⟩⟩

theorem SmoothOff.congr (h : SmoothOff f U) (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = f x) :
    SmoothOff g U := by
  obtain ⟨E, h⟩ := h
  refine ⟨E, fun c d h0 h1 h2 h3 h4 => ?_⟩
  obtain ⟨F, hF, h5⟩ := h c d h0 h1 h2 h3 h4
  exact ⟨F, hF, fun y hy =>
    ⟨(hg y ⟨h0.trans hy.1, hy.2.trans h2⟩).trans (h5 y hy).1, (h5 y hy).2⟩⟩

theorem PeakSmooth.congr (h : PeakSmooth f) (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = f x) :
    PeakSmooth g := by
  obtain ⟨Z, h1, h2, h3⟩ := h.crit
  have hb := h.bumpy.congr hg
  refine ⟨hb.pos, hb.lip, hb.mass, Z, fun z hz => (h1 z hz).imp fun _ h => h.congr hg,
    fun ϑ hϑ => ?_, fun ϑ hϑ => (h3 ϑ hϑ).congr hg⟩
  obtain ⟨κ, Λ, hκ, hΛ, h4⟩ := h2 ϑ hϑ
  exact ⟨κ, Λ, hκ, hΛ, h4.congr hg⟩

/-- **Finitely many smooth pieces**: the case without critical points. -/
theorem PieceSmooth.peak (h : PieceSmooth f) : PeakSmooth f := by
  classical
  obtain ⟨κ, Λ, hκ, hΛ, h1⟩ := h.kinked.exists_at
  refine ⟨h.pos, h.kinked.lip, h.mass, ∅, by simp, fun _ _ => ⟨κ, Λ, hκ, hΛ, h1 _⟩, fun _ _ => ?_⟩
  obtain ⟨k, x, x0, x1, hx, h2⟩ := h.pieces
  refine ⟨(Finset.range (k+1)).image x, fun c d h0 hcd hd _ hE => ?_⟩
  obtain ⟨i, hi, h3, h4⟩ := HalfGrid.cell (p := x) (x := c) (x0.trans_le h0) k
    (by rw [x1]; exact hcd.trans_le hd)
  have h5 : d ≤ x (i+1) := by
    by_contra! h5
    exact hE _ (Finset.mem_image_of_mem x (Finset.mem_range.mpr (by omega))) ⟨h4, h5⟩
  obtain ⟨F, hF, h6⟩ := h2 i hi
  exact ⟨F, hF, fun y hy => h6 y ⟨h3.trans hy.1, hy.2.trans h5⟩⟩

/-! ### Densities with two derivatives -/

/-- f' has no zero where f has steep parts at all scales. -/
theorem KinkedAt.deriv_ne (hK : KinkedAt f κ Λ U) (hκ : 0 < κ) (hΛ : 0 < Λ)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hf' : ContinuousOn f' (Icc 0 1)) (ht : t ∈ Icc (0:ℝ) 1) (htU : t ∈ U) : f' t ≠ 0 := by
  intro h0
  have h2 := (hf' t ht).abs.eventually_lt_const (show |f' t| < 1/(2*Λ) by
    rw [h0, abs_zero]; positivity)
  obtain ⟨R, hR, h3⟩ := Metric.mem_nhdsWithin_iff.mp h2
  have l1 := le_max_left 0 (t-R/2)
  have l2 := le_max_right 0 (t-R/2)
  have r1 := min_le_left 1 (t+R/2)
  have r2 := min_le_right 1 (t+R/2)
  have l3 : max 0 (t-R/2) ≤ t := max_le ht.1 (by linarith)
  have r3 : t ≤ min 1 (t+R/2) := le_min ht.2 (by linarith)
  have hlr : max 0 (t-R/2) < min 1 (t+R/2) := by
    refine max_lt (lt_min one_pos (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  obtain ⟨p, q, hp, hq, hpq, hs⟩ := hK _ _ l1 hlr r1 ⟨t, htU, l3, r3⟩
  have hpq' : 0 < q - p := lt_of_lt_of_le (mul_pos hκ (sub_pos.mpr hlr)) hpq
  have h4 := deriv_between (l1.trans hp) (by linarith) (hq.trans r1) h1 hf'
    (continuous_const (y := -(1/(2*Λ)))) (continuous_const (y := 1/(2*Λ))) fun x hx =>
      abs_le.mp (le_of_lt (h3 ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩),
        ⟨l1.trans (hp.trans hx.1), hx.2.trans (hq.trans r1)⟩⟩))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h4
  have h5 : (q-p)*(1/(2*Λ)) = (q-p)/Λ/2 := by field_simp
  have h6 : 0 < (q-p)/Λ := by positivity
  rcases hs with hs | hs
  · have := (hs p q le_rfl (by linarith) le_rfl).1
    linarith [h4.2]
  · have := (hs p q le_rfl (by linarith) le_rfl).1
    linarith [h4.1]

/-- A function with a continuous derivative on [0,1] is a function with a continuous derivative on
the line. -/
theorem exists_contDiff (h1 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hf' : ContinuousOn f' (Icc 0 1)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ y ∈ Icc (0:ℝ) 1, f y = F y ∧ deriv F y = f' y := by
  let G (x : ℝ) : ℝ := f' (projIcc 0 1 zero_le_one x)
  have hG : Continuous G := hf'.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun x => (projIcc 0 1 zero_le_one x).2
  have eG (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : G x = f' x := by
    simp only [G, projIcc_of_mem zero_le_one hx]
  have hd (x : ℝ) : HasDerivAt (fun x => f 0 + ∫ t in (0:ℝ)..x, G t) (G x) x :=
    (hG.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _
  refine ⟨fun x => f 0 + ∫ t in (0:ℝ)..x, G t, contDiff_one_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt, ?_⟩, fun y hy => ⟨?_, (hd y).deriv.trans (eG y hy)⟩⟩
  · rw [show deriv (fun x => f 0 + ∫ t in (0:ℝ)..x, G t) = G from funext fun x => (hd x).deriv]
    exact hG
  · have h2 := deriv_between le_rfl hy.1 hy.2 h1 hf' hG hG fun t ht => by
      rw [eG t ⟨ht.1, ht.2.trans hy.2⟩]; exact ⟨le_rfl, le_rfl⟩
    linarith [h2.1, h2.2]

/-- **Densities with two derivatives.** A positive density is in the class if f'' ≠ 0 at all zeros
of f'. The second derivative need not be continuous. -/
theorem peak_of_deriv (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hmass : (∫ x in (0:ℝ)..1, f x) = 1)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (h2 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x)
    (hne : ∀ x ∈ Icc (0:ℝ) 1, f' x = 0 → f'' x ≠ 0) : PeakSmooth f := by
  have hf' : ContinuousOn f' (Icc 0 1) := fun x hx => (h2 x hx).continuousWithinAt
  have hb := bumpy_of_deriv hpos hmass h1 h2 hne
  obtain ⟨Z, hZ, hK⟩ := hb.crit
  obtain ⟨F, hF, h3⟩ := exists_contDiff h1 hf'
  refine ⟨hb.pos, hb.lip, hb.mass, Z, hZ, hK, fun ϑ hϑ => ⟨∅, fun c d h0 _ hd hU _ =>
    ⟨F, hF, fun y hy => ?_⟩⟩⟩
  have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨h0.trans hy.1, hy.2.trans hd⟩
  obtain ⟨κ, Λ, hκ, hΛ, h4⟩ := hK ϑ hϑ
  refine ⟨(h3 y hy1).1, ?_⟩
  rw [(h3 y hy1).2]
  exact h4.deriv_ne hκ (by linarith) h1 hf' hy1 (hU hy)

/-! ### Long windows -/

/-- **Long windows away from the critical points.** -/
theorem SmoothOff.long_close {V : ℝ → ℝ} (hV : WindowLimit V) (hv : ∀ ϑ : ℝ, 0 < ϑ →
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L, L₁ ≤ L → |V L/L - v| ≤ ϑ) (hw : IsWin win) (h : SmoothOff f U)
    (hf : Continuous f) (hd : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) {c d : ℝ}
    (h0 : 0 ≤ c) (h1 : d ≤ 1) (hU : Icc c d ⊆ U) : LongClose f win v c d := by
  classical
  obtain ⟨E, h⟩ := h
  induction hm : (E.filter fun e => c < e ∧ e < d).card using Nat.strong_induction_on
    generalizing c d with
  | _ m ih =>
    rcases le_or_gt d c with hcd | hcd
    · exact .of_le hcd
    by_cases he : ∃ e ∈ E, c < e ∧ e < d
    · obtain ⟨e, he, hce, hed⟩ := he
      have hmem : e ∈ E.filter fun e => c < e ∧ e < d := Finset.mem_filter.mpr ⟨he, hce, hed⟩
      refine (ih _ ?_ h0 (hed.le.trans h1) (subset_trans (Icc_subset_Icc le_rfl hed.le) hU)
        rfl).glue (ih _ ?_ (h0.trans hce.le) h1 (subset_trans (Icc_subset_Icc hce.le le_rfl) hU)
        rfl) <;> rw [← hm] <;>
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun u hu => ?_) |>.mpr
        ⟨e, hmem, fun h2 => ?_⟩)
      · obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨a1, a2, a3.trans hed⟩
      · exact lt_irrefl _ (Finset.mem_filter.mp h2).2.2
      · obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨a1, hce.trans a2, a3⟩
      · exact lt_irrefl _ (Finset.mem_filter.mp h2).2.1
    · push Not at he
      obtain ⟨F, hF, h2⟩ := h c d h0 hcd h1 hU fun e h3 h4 => (he e h3 h4.1).not_gt h4.2
      refine piece_close hV hv hw hf hd h0 hcd.le h1 hF (fun y hy => ⟨?_, (h2 y hy).2⟩)
        fun y hy => (h2 y hy).1
      rw [← (h2 y hy).1]
      exact hpos y ⟨h0.trans hy.1, hy.2.trans h1⟩

end OracleCount.CLT

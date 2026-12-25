module

public import TameBins.GapArm
public import TameBins.GapPieces
public import TameBins.GapWindow
public import TameBins.GapMain
public import TameBins.ArmThin
public import TameBins.RestAll
import TameBins.ArmPlainMain
import TameBins.ZoneCuts
import TameBins.EnvelopeZone
import TameBins.LongMain
import Mathlib.Tactic

/-!
# The gap away from the flat intervals

`SameArm`: with a high probability the numbers of bins of any two best histograms in an arm differ by
at most `δ √n`. This holds for short arms at each curved end that is not critical (`sameArm`). With
`agree_window` and `FlatPiece.flat_compare` it gives the statement of `Gap.GapRest` for each density
in the class without critical ends (`gapRest_plain`). For the other densities only the same statement
on arms at critical ends is missing (`GapCritical`, `gapRest_of_critical`). With `Zone.ArmCritical`
for the normal limit this is all that `GapLaw` needs (`gapLaw_of_critical`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Agree
open FreeCuts (Knot below)
open OracleCount (draw)
open OracleCount.CLT (winHi)
open OracleCount.LineCount (LWHP LMostly)
open Rest (inside End CurvedEnd cl lo hi Ix curvedGaps allCuts loEnd hiEnd)
open Gap (IsBest flatSum)
open Exhaust (seg seg_nonempty)
open _root_.TameBins.Normal

variable {f : ℝ → ℝ} {D : Set ℝ} {K : ℕ} {J : Fin K → Set ℝ}

/-- For all large `n`, except with a probability of at most `δ`, the numbers of bins of any two best
histograms in `I` differ by at most `δ √n`. -/
def SameIn (f : ℝ → ℝ) (D I : Set ℝ) (δ : ℝ) : Prop := LMostly f δ fun n X =>
  ∀ s s', IsBest f D X s → IsBest f D X s' → |(inside I s : ℝ) - inside I s'| ≤ δ * √n

/-- The end `e` has short arms in which all best histograms have nearly the same number of bins. -/
def SameArm (f : ℝ → ℝ) (D : Set ℝ) (e : End) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ c in e.filter, SameIn f D (e.arm c) δ

/-- **What is left for the gap**: the critical ends. -/
def GapCritical : Prop := ∀ f D, Shape f → GapEnds f → IsDomain f D → ∀ e : End, CurvedEnd f e →
  Zone.Critical f e → SameArm f D e

/-- Chebyshev's inequality. -/
theorem mostly_of_sq {δ : ℝ} (hδ : 0 < δ) {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∃ E : (Fin n → ℝ) → ℝ, MemLp E 2 (samples f n) ∧
      ∫ X, E X ^ 2 ∂samples f n ≤ δ ^ 3 * n ∧
      ∀ᵐ X ∂samples f n, E X ≤ δ * √n → P n X) : LMostly f δ P := by
  refine LMostly.of_mean (c := fun n => δ ^ 2 * n) ?_
  filter_upwards [h, eventually_gt_atTop 0] with n ⟨E, h1, h2, h3⟩ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by positivity, fun X => E X ^ 2, .of_forall fun X => sq_nonneg _, h1.integrable_sq,
    h2.trans (le_of_eq (by ring)), h3.mono fun X hX k => hX ?_⟩
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt hn'.le]
  exact k

/-- **Short arms at an end that is not critical.** -/
theorem sameArm (hf : Shape f) (hD : IsDomain f D) {e : End} (he : CurvedEnd f e)
    (hc : ¬ Zone.Critical f e) : SameArm f D e := by
  intro δ hδ
  obtain ⟨C, hC, h⟩ := armAgree_of (zoneAgree Long.noLongBin Zone.zoneCuts Envelope.zoneEnvelope)
    Envelope.zoneEnvelope
  obtain ⟨Λ, hΛ, hΛδ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ (C * Λ) ^ 2 ≤ δ ^ 3 := by
    refine ⟨√(δ ^ 3) / C, by positivity, le_of_eq ?_⟩
    rw [mul_div_cancel₀ _ hC.ne', Real.sq_sqrt (by positivity)]
  refine (Zone.tendsto_pt e).frequently ((Zone.armThin f e hf he hc Λ hΛ).mono fun J hJ => ?_).frequently
  refine mostly_of_sq hδ ?_
  filter_upwards [h] with n hn
  obtain ⟨E, h1, h2, h3⟩ := hn f D e J Λ hf.density hD hJ
  exact ⟨E, h1, h2.trans (by gcongr), h3.mono fun X hX k s s' hs hs' => (hX s s' hs hs').trans k⟩

/-- A compact window in a curved piece. -/
theorem same_window (hf : Density f) (hD : IsDomain f D) {a b u w : ℝ} (h : Curved f a b)
    (hu : a < u) (hw : w < b) {δ : ℝ} (hδ : 0 < δ) : SameIn f D (Icc u w) δ := by
  refine ((Gap.agree_window hf hD h hu hw).mostly hδ).transfer le_rfl (.of_forall
    fun n X hX s s' hs hs' => ?_)
  have e : inside (Icc u w) s = inside (Icc u w) s' :=
    Rest.inside_congr ordConnected_Icc (Rest.core_steps hs.1) (Rest.core_steps hs'.1) fun z hz => by
      have := congrArg (fun l => z ∈ l) (hX s s' hs hs')
      simpa [hz.1, hz.2] using this
  rw [e, sub_self, abs_zero]
  positivity

/-- A flat interval. -/
theorem flat_ok (hf : Shape f) (hD : IsDomain f D) (hJ : Flats f J) (k : Fin K) {δ : ℝ}
    (hδ : 0 < δ) : LMostly f δ fun n X => FlatOk f D (J k) X (δ * √n) := by
  refine mostly_of_sq hδ ?_
  filter_upwards [FlatPiece.flat_compare f D hf hD K J hJ k (δ ^ 3) (by positivity)]
    with n ⟨E, h1, h2, h3⟩
  refine ⟨E, h1, h2, h3.mono fun X hX k s hs => ?_⟩
  obtain ⟨k1, ⟨s', k2, k3, k4, k5⟩, k6⟩ := hX s hs
  exact ⟨by linarith, ⟨s', k2, k3, k4, by linarith⟩, k6⟩

/-- Finitely many events. -/
theorem mostly_ball {ι : Type*} (S : Finset ι) {P : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i ∈ S, LMostly f δ (P i)) :
    LMostly f (S.card * δ) fun n X => ∀ i ∈ S, P i n X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [LMostly]
  | insert i S hi ih =>
    refine ((h i (by simp)).and (ih fun j hj => h j (by simp [hj])) hδ (by positivity)).transfer
      (le_of_eq ?_) (.of_forall fun n X hX j hj => ?_)
    · rw [Finset.card_insert_of_notMem hi]; push_cast; ring
    · rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [hX.1, hX.2 j hj]

/-- **The gap away from the flat intervals**, from short arms at all curved ends. -/
theorem gap_of_arms (hf : Shape f) (hD : IsDomain f D) (hJ : Flats f J)
    (hA : ∀ e, CurvedEnd f e → SameArm f D e) {δ : ℝ} (hδ : 0 < δ) : LWHP f fun n X =>
      |((greatest f D X : ℝ) - least f D X - flatSum f J n (draw n X)) / √n| ≤ δ := by
  classical
  have hd := hf.density
  refine LWHP.of_mostly fun ε hε => ?_
  -- the special points
  obtain ⟨Z₀, hZ₀⟩ := hf.pieces
  set Z : Finset ℝ := Z₀ ∪ (Finset.univ.image (fun k => sInf (J k)) ∪
    Finset.univ.image fun k => sSup (J k)) with hZ
  set N : ℝ := (Fintype.card (Ix f Z K) : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ N * η ≤ δ / 2 ∧ N * η ≤ ε / 2 :=
    ⟨min δ ε / (2 * N), by positivity, by
      rw [show N * (min δ ε / (2 * N)) = min δ ε / 2 by field_simp]; linarith [min_le_left δ ε], by
      rw [show N * (min δ ε / (2 * N)) = min δ ε / 2 by field_simp]; linarith [min_le_right δ ε]⟩
  -- the cuts
  have cuts : ∀ g : EReal × EReal, ∃ c d : ℝ, g ∈ curvedGaps f Z → c ∈ seg g.1 g.2 ∧
      d ∈ seg g.1 g.2 ∧ c < d ∧ SameIn f D (cl g.1 c) η ∧ SameIn f D (cl d g.2) η := by
    intro g
    by_cases hg : g ∈ curvedGaps f Z
    swap
    · exact ⟨0, 0, fun h => (hg h).elim⟩
    obtain ⟨h1, h2⟩ := Rest.mem_curved.1 hg
    have h3 := (Rest.mem_gaps.1 h1).2.1
    obtain ⟨m, hm⟩ := seg_nonempty h3
    obtain ⟨c, h4, h5⟩ := ((hA _ (h2.lo h3) η hη).and_eventually (Rest.lo_near hm.1)).exists
    obtain ⟨d, h7, h8⟩ := ((hA _ (h2.hi h3) η hη).and_eventually (Rest.hi_near hm.2)).exists
    rw [← Rest.cl_lo (h3.trans_le le_top)] at h4
    rw [← Rest.cl_hi (bot_le.trans_lt h3)] at h7
    exact ⟨c, d, fun _ => ⟨⟨h5.1, (EReal.coe_lt_coe_iff.2 h5.2).trans hm.2⟩,
      ⟨hm.1.trans (EReal.coe_lt_coe_iff.2 h8.1), h8.2⟩, h5.2.trans h8.1, h4, h7⟩⟩
  choose c d hcd using cuts
  have h : Rest.Cuts f J Z c d := ⟨hd, hJ, fun g hg => Rest.gap_kind hZ₀ fun z hz =>
      (Rest.mem_gaps.1 hg).2.2 z (Finset.mem_union_left _ hz), fun k =>
    ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))),
      Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩,
    fun g hg => ⟨(hcd g hg).1, (hcd g hg).2.1, (hcd g hg).2.2.1⟩⟩
  -- the pieces
  let P : Ix f Z K → ∀ n : ℕ, (Fin n → ℝ) → Prop := Sum.elim
    (fun i n X => ∀ s s', IsBest f D X s → IsBest f D X s' →
      |(inside (cl (lo (f := f) (Z := Z) J c d (.inl i)) (hi (f := f) (Z := Z) J c d (.inl i))) s : ℝ) -
        inside (cl (lo (f := f) (Z := Z) J c d (.inl i)) (hi (f := f) (Z := Z) J c d (.inl i))) s'| ≤
          η * √n)
    fun k n X => FlatOk f D (J k) X (η * √n)
  have hP (i : Ix f Z K) : LMostly f η (P i) := by
    rcases i with ⟨g, j⟩ | k
    · have hg := hcd g.1 g.2
      change SameIn f D (cl _ _) η
      fin_cases j
      · exact hg.2.2.2.1
      · obtain ⟨p, q, hp, hq, hpq⟩ := (Rest.mem_curved.1 g.2).2.around (h.cut g g.2).1 (h.cut g g.2).2.1
        have := same_window hd hD hpq hp hq hη
        rw [← Rest.cl_coe] at this
        exact this
      · exact hg.2.2.2.2
    · exact flat_ok hf hD hJ k hη
  have hae : LWHP f fun n X => 0 < n → (∀ i, f (X i) ≠ 0 ∧ X i ∉ Z) ∧
      (∃ s, IsBest f D X s ∧ (Gap.cells n s).length = least f D X) ∧
      ∃ s, IsBest f D X s ∧ (Gap.cells n s).length = greatest f D X := by
    refine LWHP.of_ae fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact .of_forall fun X h => absurd h (lt_irrefl 0)
    have hX := ae_samples hd n (P := fun x => f x ≠ 0 ∧ x ∉ Z) (by
      filter_upwards [compl_mem_ae_iff.2 (Z.finite_toSet.measure_zero volume)] with x hx h0
      exact ⟨h0, by simpa using hx⟩)
    filter_upwards [Rest.exists_cores hd hD hn, hX] with X h1 h2 _ using ⟨h2, h1⟩
  set B : ℝ := 2 * ((allCuts f Z c d).card + 2) + 7 * K with hB
  have hroot : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ((mostly_ball Finset.univ hη.le fun i _ => hP i).and (hae.mostly (half_pos hε))
    (by positivity) (half_pos hε).le).transfer (b := ε) ?_ ?_
  · rw [Finset.card_univ]
    have : N * η = Fintype.card (Ix f Z K) * η + η := by rw [hN]; ring
    linarith
  · filter_upwards [eventually_gt_atTop 0, hroot.eventually_ge_atTop (2 * B / δ)] with n hn hn' X
      ⟨h1, h2⟩
    obtain ⟨hX, ⟨s, hs, hs'⟩, t, ht, ht'⟩ := h2 hn
    have key := gap_pieces h hX hs hs' ht ht' (fun i => h1 (.inl i) (Finset.mem_univ _))
      fun k => h1 (.inr k) (Finset.mem_univ _)
    have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    refine key.trans ?_
    rw [div_le_iff₀ hδ] at hn'
    have k1 : Fintype.card (Ix f Z K) * (η * √n) ≤ δ / 2 * √n := by
      calc Fintype.card (Ix f Z K) * (η * √n) ≤ N * (η * √n) := by
            gcongr; rw [hN]; linarith
        _ = N * η * √n := by ring
        _ ≤ _ := by gcongr
    linarith

/-- The same as in `Gap.GapRest`, for one density. -/
theorem rest_of_arms (hf : Shape f) (hD : IsDomain f D) (hJ : Flats f J)
    (hA : ∀ e, CurvedEnd f e → SameArm f D e) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (samples f n).real
      {X | δ < |((greatest f D X : ℝ) - least f D X - flatSum f J n (draw n X)) / √n|})
      atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (gap_of_arms hf hD hJ hA hδ)
  simp only [Function.comp_def, not_le] at h
  exact h

/-- **`GapRest` for each density in the class without critical ends.** -/
theorem gapRest_plain (hf : Shape f) (hD : IsDomain f D)
    (hc : ∀ e : End, CurvedEnd f e → ¬ Zone.Critical f e) (hJ : Flats f J) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (samples f n).real
      {X | δ < |((greatest f D X : ℝ) - least f D X - flatSum f J n (draw n X)) / √n|})
      atTop (𝓝 0) :=
  rest_of_arms hf hD hJ (fun e he => sameArm hf hD he (hc e he)) hδ

/-- **`GapRest` from the critical ends.** -/
theorem gapRest_of_critical (h : GapCritical) : Gap.GapRest := by
  intro f D hf hE hD K J hJ δ hδ
  refine rest_of_arms hf hD hJ (fun e he => ?_) hδ
  by_cases hc : Zone.Critical f e
  · exact h f D hf hE hD e he hc
  · exact sameArm hf hD he hc

/-- **The gap theorem from the two statements on critical ends.** -/
theorem gapLaw_of_critical (h : Zone.ArmCritical) (h' : GapCritical) : GapLaw :=
  Gap.gapLaw_of_rest (Rest.restSmall_of_armSmall
    (Zone.armSmall_of_parts Zone.armPlain Zone.armThin h)) (gapRest_of_critical h')

end TameBins.Agree

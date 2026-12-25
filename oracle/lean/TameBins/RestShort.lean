module

public import TameBins.RestTight
public import TameBins.NormalGrid

/-!
# Cuts in short intervals, and the number of bins in short intervals

Let `[lo,hi]` be a compact window. For all its parts `[p₀,q₀]` with at least `b n^(-1/3)` of length
there is a cut off an event of probability `C √n exp (-c √(n^(1/3) (q₀-p₀)))` (`row_cuts`), for samples
of size `n`. The limiting counts are additive at the cut (`Adds`). And the greatest count of the problem
on `[p₀,q₀)` has a second moment of at most `M (n^(2/3) (q₀-p₀))^2` (`short_count`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Pointwise
noncomputable section
@[expose] public section
namespace TameBins.Rest
open OracleCount OracleCount.CLT OracleCount.AlmostSure OracleCount.GeneralPilot
open TameBins.Normal (Scaled Moved exists_unit transfer_window mass_lt law_mass)
open TameBins.Gap (Cuts moved_couple localCut_same cuts_of_local)
open Rigid (LocalCut)

variable {f g : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {t s a b lo hi lo' hi' p₀ q₀ τ σ : ℝ} {w : Batch}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-! ### Additivity -/

/-- The limiting counts are additive at `τ`, for all intervals between `[p₀,q₀]` and `[lo,hi]`. -/
def Adds (f : ℝ → ℝ) (n : ℕ) (w : Batch) (lo hi p₀ q₀ τ : ℝ) : Prop :=
  ∀ a b, lo ≤ a → a ≤ p₀ → q₀ ≤ b → b ≤ hi →
    winCounts f n a b w = winCounts f n a τ w + winCounts f n τ b w

/-- All problems on intervals in `[lo,hi]` have limiting counts, and they are bounded. -/
def Counted (f : ℝ → ℝ) (n : ℕ) (w : Batch) (lo hi : ℝ) : Prop :=
  ∀ a b, lo ≤ a → a < b → b ≤ hi →
    (winCounts f n a b w).Nonempty ∧ BddAbove (winCounts f n a b w)

theorem _root_.TameBins.Normal.Scaled.sub (h : Scaled f g t s lo hi) (h1 : lo ≤ a) (h2 : b ≤ hi) :
    Scaled f g t s a b := ⟨h.pos, fun x hx => h.eq x ⟨h1.trans hx.1, hx.2.trans h2⟩⟩

theorem counted (h : Scaled f g t s lo hi) (hg : Continuous g) (hn : 0 < n) (w : Batch) :
    Counted f n w lo hi := fun a b h1 hab h2 => by
  have hab' : t + s * a < t + s * b := by have := h.pos; gcongr
  rw [(h.sub h1 h2).winCounts hab w]
  exact ⟨winCounts_nonempty hg hn hab' _, winCounts_bdd hg hn hab' _⟩

theorem adds_of_local (h : Scaled f g t s lo hi) (hg : Continuous g) (hn : 0 < n)
    (hcut : LocalCut g n (zoom t s w) (t + s * lo) (t + s * hi) (t + s * p₀) (t + s * q₀)
      (t + s * τ)) : Adds f n w lo hi p₀ q₀ τ := by
  intro a b h1 h2 h3 h4
  have hs := h.pos
  have hm {x y : ℝ} : t + s * x < t + s * y ↔ x < y := by
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hs]
  have hm' {x y : ℝ} (h : x ≤ y) : t + s * x ≤ t + s * y := by gcongr
  have ha : a < τ := h2.trans_lt (hm.1 hcut.1.1)
  have hb : τ < b := (hm.1 hcut.1.2).trans_le h3
  rw [(h.sub h1 h4).winCounts (ha.trans hb) w, (h.sub h1 (hb.le.trans h4)).winCounts ha w,
    (h.sub (h1.trans ha.le) h4).winCounts hb w]
  exact winCounts_split hg hn (hm.2 ha) (hm.2 hb) (hcut.2 _ _ (hm' h1) (hm' h2) (hm' h3) (hm' h4))

/-- Both extreme counts are additive. -/
theorem win_add (hc : Counted f n w lo hi) (hw : IsWin win) (h1 : lo ≤ a) (h2 : a < τ) (h3 : τ < b)
    (h4 : b ≤ hi) (h : winCounts f n a b w = winCounts f n a τ w + winCounts f n τ b w) :
    win f n a b w = win f n a τ w + win f n τ b w := by
  obtain ⟨n1, b1⟩ := hc a τ h1 h2 (h3.le.trans h4)
  obtain ⟨n2, b2⟩ := hc τ b (h1.trans h2.le) h3 h4
  rcases hw with rfl | rfl
  · have k : IsLeast (winCounts f n a τ w + winCounts f n τ b w)
        (sInf (winCounts f n a τ w) + sInf (winCounts f n τ b w)) :=
      ⟨Set.add_mem_add (Nat.sInf_mem n1) (Nat.sInf_mem n2), by
        rintro _ ⟨i, hi, j, hj, rfl⟩; exact add_le_add (Nat.sInf_le hi) (Nat.sInf_le hj)⟩
    rw [winLo, winLo, winLo, h, k.csInf_eq]
    push_cast; rfl
  · have k : IsGreatest (winCounts f n a τ w + winCounts f n τ b w)
        (sSup (winCounts f n a τ w) + sSup (winCounts f n τ b w)) :=
      ⟨Set.add_mem_add (Nat.sSup_mem n1 b1) (Nat.sSup_mem n2 b2), by
        rintro _ ⟨i, hi, j, hj, rfl⟩; exact add_le_add (le_csSup b1 hi) (le_csSup b2 hj)⟩
    rw [winHi, winHi, winHi, h, k.csSup_eq]
    push_cast; rfl

theorem win_nonneg (hw : IsWin win) (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) :
    0 ≤ win f n a b w := by
  rcases hw with rfl | rfl <;> exact Nat.cast_nonneg _

theorem win_le_hi (hc : Counted f n w lo hi) (hw : IsWin win) (h1 : lo ≤ a) (h2 : a < b)
    (h3 : b ≤ hi) : win f n a b w ≤ winHi f n a b w := by
  obtain ⟨n1, b1⟩ := hc a b h1 h2 h3
  rcases hw with rfl | rfl
  · exact Nat.cast_le.2 (le_csSup b1 (Nat.sInf_mem n1))
  · exact le_rfl

/-! ### Cuts -/

/-- **Cuts in short intervals**, for samples of size `n`. -/
theorem row_cuts (hf : Density f) (hw : IsWindow f lo hi) (hD : Icc lo hi ⊆ D) :
    ∃ b C c : ℝ, 0 < b ∧ 0 ≤ C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ p₀ q₀, lo ≤ p₀ → q₀ ≤ hi →
      b ≤ (n : ℝ) ^ (1/3 : ℝ) * (q₀ - p₀) →
        (samples f n).real {X | ¬ ∃ τ, Cuts f D X lo hi p₀ q₀ τ ∧ Adds f n (draw n X) lo hi p₀ q₀ τ} ≤
          C * √n * Real.exp (-(c * √((n : ℝ) ^ (1/3 : ℝ) * (q₀ - p₀)))) := by
  have := hf.prob
  obtain ⟨g, t, s, hg, hgp, e0, e1, hsc, hmv⟩ := exists_unit hf hw
  have hk := hgp.kinked
  have hd := hk.h1
  have := hd.prob
  have hs := hsc.pos
  obtain ⟨κ, Λ, hκ, hΛ, hK⟩ := hk.exists_at
  obtain ⟨S, -, hS⟩ := hk.lip
  obtain ⟨l, r, Λ', hB⟩ := exists_bounds hg hk.pos ⟨S, hS⟩
  have hr : 0 < r := hB.lo_pos.trans_le ((hB.low 0 (by simp)).trans (hB.high 0 (by simp)))
  obtain ⟨b, C, c, hb, hC, hc, hrow⟩ := Rigid.exists_row (S := Λ') hB.lo_pos hr hκ hΛ
  obtain ⟨A, hA, htr⟩ := Rigid.outer_transfer (law f)
  have hm {x y : ℝ} (h : x ≤ y) : t + s * x ≤ t + s * y := by gcongr
  refine ⟨b / s, A * C, c * √s, by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [hrow, eventually_gt_atTop 0] with n hrow hn p₀ q₀ hp hq hl
  have e : t + s * q₀ - (t + s * p₀) = s * (q₀ - p₀) := by ring
  have h3 := hrow g univ hB hg hd (hK _) _ _ (moved_couple hmv n) (t + s * p₀) (t + s * q₀)
    (e0 ▸ hm hp) ((hm hq).trans (by rw [e1]; norm_num)) (subset_univ _) (by
      rw [div_le_iff₀ hs] at hl; rw [e]; linarith)
  rw [e] at h3
  -- the bad event for the sample
  set F : Set Batch := {w | ¬ ∃ τ, LocalCut g n (zoom t s w) (t + s * lo) (t + s * hi)
    (t + s * p₀) (t + s * q₀) τ} with hF
  have h4 : (poissonSample (law f) n).real F = ((poissonSample (law f) n).prod
      (poissonSample (densLaw g) n)).real (Prod.fst ⁻¹' F) := by
    simp only [Measure.real]
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have h5 : (poissonSample (law f) n).real F ≤
      C * Real.exp (-(c * √((n : ℝ) ^ (1/3 : ℝ) * (s * (q₀ - p₀))))) := by
    rw [h4]
    refine le_trans (measureReal_mono fun ω hω => ?_) h3
    rintro ⟨τ, hτ⟩
    refine hω ⟨τ, localCut_same hτ e0.ge (by rw [e1]; norm_num) fun S _ hS => ?_⟩
    rw [countIn_mix, inter_eq_left.mpr hS,
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right_iff_subset.mpr hS)]
    simp [countIn]
  have h6 : (iidLaw (law f) n).real (draw n ⁻¹' F) ≤
      A * C * √n * Real.exp (-(c * √s * √((n : ℝ) ^ (1/3 : ℝ) * (q₀ - p₀)))) := by
    refine (htr n hn F).trans ?_
    have e3 : √((n : ℝ) ^ (1/3 : ℝ) * (s * (q₀ - p₀))) = √s * √((n : ℝ) ^ (1/3 : ℝ) * (q₀ - p₀)) := by
      rw [← Real.sqrt_mul hs.le]; ring_nf
    rw [e3, ← mul_assoc] at h5
    calc _ ≤ A * √n * (C * Real.exp (-(c * √s * √((n : ℝ) ^ (1/3 : ℝ) * (q₀ - p₀))))) := by gcongr
      _ = _ := by ring
  refine le_trans (ENNReal.toReal_mono (measure_ne_top (iidLaw (law f) n) (draw n ⁻¹' F))
    (measure_mono_ae ?_)) h6
  filter_upwards [ae_injective f n] with X hX hbad
  rintro ⟨τ, hτ⟩
  have : t + s * ((τ - t) / s) = τ := by field_simp; ring
  rw [← this] at hτ
  exact hbad ⟨(τ - t) / s, cuts_of_local hsc hg hX hD hτ, adds_of_local hsc hg hn hτ⟩

/-! ### Counts of short intervals -/

/-- **The number of bins in a short interval**, for samples of size `n`. -/
theorem short_count (hf : Density f) (hw : IsWindow f lo hi) :
    ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ x z, lo ≤ x → z ≤ hi →
      b ≤ (n : ℝ) ^ (1/3 : ℝ) * (z - x) →
        MemLp (fun X => winHi f n x z (draw n X)) 2 (samples f n) ∧
        ∫ X, winHi f n x z (draw n X) ^ 2 ∂samples f n ≤ M * ((n : ℝ) ^ (2/3 : ℝ) * (z - x)) ^ 2 := by
  have := hf.prob
  obtain ⟨g, t, s, hg, hgp, e0, e1, hsc, hmv⟩ := exists_unit hf hw
  have hk := hgp.kinked
  have hd := hk.h1
  have := hd.prob
  have hs := hsc.pos
  obtain ⟨S, -, hS⟩ := hk.lip
  obtain ⟨M, hM⟩ := envelope hg hd hk.pos ⟨S, hS⟩ one_pos
  have hmass : 0 < 1 - ∫ x in lo..hi, f x := by linarith [mass_lt hf hw]
  obtain ⟨C, hC, htr⟩ := transfer_window hmass
  have hm {x y : ℝ} (h : x ≤ y) : t + s * x ≤ t + s * y := by gcongr
  refine ⟨1 / s, C * |M 2| * s ^ 2, by positivity, by positivity, ?_⟩
  filter_upwards [hM, htr, eventually_gt_atTop 0] with n hM htr hn x z hx hz hl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n : ℝ) ^ (1/3 : ℝ) := by positivity
  have hxz : x < z := by
    have : 0 < (n : ℝ) ^ (1/3 : ℝ) * (z - x) := lt_of_lt_of_le (by positivity) hl
    linarith [pos_of_mul_pos_right this hT.le]
  have e : t + s * z - (t + s * x) = s * (z - x) := by ring
  have hxz' : t + s * x < t + s * z := by gcongr
  have hl' : 1 * (n : ℝ) ^ (-(1/3) : ℝ) ≤ t + s * z - (t + s * x) := by
    rw [e, one_mul, Real.rpow_neg hn'.le, inv_le_iff_one_le_mul₀ hT]
    rw [div_le_iff₀ hs] at hl; linarith
  obtain ⟨Y, hY, hYw⟩ := hM (t + s * x) (t + s * z) (e0 ▸ hm hx) ((hm hz).trans (by rw [e1]; norm_num))
    hl'
  have hle : ∀ᵐ w ∂poissonSample (densLaw g) n, winHi g n (t + s * x) (t + s * z) w ≤ Y w :=
    hYw.mono fun w h => h _ _ le_rfl le_rfl hl' _ (Or.inr rfl)
  have hW : IsWin winHi := Or.inr rfl
  have ew := (hsc.sub hx hz).win hW hxz n
  -- the square of the count, in both problems
  set Φ : Batch → ℝ := fun w => winHi g n (t + s * x) (t + s * z) w ^ 2 with hΦ
  have hΦm : Measurable[countField (Ico (t + s * x) (t + s * z))] Φ :=
    (hW.measurable hg hn hxz').pow_const 2
  have hΦm' : Measurable[countField (Ico (t + s * lo) (t + s * hi))] Φ :=
    hΦm.mono (countField_mono (Ico_subset_Ico (hm hx) (hm hz))) le_rfl
  have hΦM : Measurable Φ := hΦm.mono (countField_le _) le_rfl
  have hΦi : Integrable Φ (poissonSample (densLaw g) n) := by
    refine (hY.int 2).mono' hΦM.aestronglyMeasurable (hle.mono fun w h => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := win_nonneg hW g n (t + s * x) (t + s * z) w
    exact pow_le_pow_left₀ this h 2
  have hΦb : ∫ w, Φ w ∂poissonSample (densLaw g) n ≤
      |M 2| * ((n : ℝ) ^ (2/3 : ℝ) * (s * (z - x))) ^ 2 := by
    refine (integral_mono_ae hΦi (hY.int 2) (hle.mono fun w h => ?_)).trans ((hY.le 2).trans ?_)
    · have := win_nonneg hW g n (t + s * x) (t + s * z) w
      exact pow_le_pow_left₀ this h 2
    · rw [e]; gcongr; exact le_abs_self _
  have hlaw := hmv.law (n := n) hΦm'
  have hzm := zoom_meas t s
  have ef : (fun w => winHi f n x z w ^ 2) = Φ ∘ zoom t s := by
    funext w; rw [ew]; rfl
  have hfm : Measurable[countField (Ico x z)] fun w => winHi f n x z w ^ 2 := by
    rw [ef]; exact Normal.zoom_field hs t x z hΦm
  have hcomp : AEMeasurable (Φ ∘ zoom t s) (poissonSample (law f) n) := (hΦM.comp hzm).aemeasurable
  have hfi : Integrable (fun w => winHi f n x z w ^ 2) (poissonSample (law f) n) := by
    rw [ef]
    refine (integrable_map_measure (g := id) aestronglyMeasurable_id hcomp).1 ?_
    rw [hlaw]
    exact (integrable_map_measure aestronglyMeasurable_id hΦM.aemeasurable).2 hΦi
  have hfb : ∫ w, winHi f n x z w ^ 2 ∂poissonSample (law f) n =
      ∫ w, Φ w ∂poissonSample (densLaw g) n := by
    have h1 := integral_map (f := fun y : ℝ => y) hcomp aestronglyMeasurable_id
    have h2 := integral_map (f := fun y : ℝ => y) (hΦM.aemeasurable (μ := poissonSample (densLaw g) n))
      aestronglyMeasurable_id
    rw [hlaw] at h1
    rw [ef]; exact h1.symm.trans h2
  have hTm : Measurable fun X : Fin n → ℝ => winHi f n x z (draw n X) := by
    have : Measurable (winHi f n x z) := by
      rw [ew]
      exact ((hW.measurable hg hn hxz').mono (countField_le _) le_rfl).comp hzm
    exact this.comp (measurable_draw n)
  have hprob : IsProbabilityMeasure (samples f n) := hf.prob_samples n
  refine ⟨MemLp.of_bound hTm.aestronglyMeasurable n (.of_forall fun X => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (win_nonneg hW _ _ _ _ _), ew]
    refine ((hW.range hg hn hxz' _).2).trans ?_
    exact_mod_cast countIn_le _ (zoom t s (draw n X))
  · have hS : 1 - ∫ x in lo..hi, f x ≤ 1 - (law f).real (Ico x z) := by
      rw [← law_mass hf hw.lt.le]
      have := measureReal_mono (μ := law f) (Ico_subset_Ico hx hz)
      linarith
    refine (htr (law f) (Ico x z) measurableSet_Ico hS _ hfm (fun w => sq_nonneg _) hfi).trans ?_
    rw [hfb]
    calc _ ≤ C * (|M 2| * ((n : ℝ) ^ (2/3 : ℝ) * (s * (z - x))) ^ 2) := by gcongr
      _ = _ := by ring

end TameBins.Rest

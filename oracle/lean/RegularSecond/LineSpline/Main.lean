module

public import RegularSecond.LineSpline.Inputs
public import RegularSecond.LineSpline.Low
public import RegularSecond.LineSpline.NoiseMain
public import RegularSecond.LineGap.Main
public import RegularSecond.LineSpline.Exist
public import RegularSecond.LineSpline.Ident
public import RegularSecond.LineSpline.L1

/-! # The exact choice on ℝ and [0,∞) -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {Ω U : Set ℝ} {f f' v : ℝ → ℝ} {C c τ : ℝ} {m n : ℕ}

theorem Ker.sq {δ : ℝ} {k : ℝ → ℝ → ℝ} (K : Ker U δ k) (y : ℝ) : MemLp (fun x => k x y) 2 volume :=
  (K.spl y).sq

/-- **Both criteria** are the loss, an error and a term without m. -/
theorem splits_likely (D : Dens U f v C) (P : Pair Ω U) (hc : 0 < c) {k : ℕ → ℝ → ℝ → ℝ}
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) : Likely f fun n X =>
      Splits U f v c 0 X (fun m => lineCritOut (k n) m X) ∧
      Splits U f v c 1 X (fun m => lineCrit (k n) m X) := by
  refine ((rho_likely D P hc K).and (slim_likely D P hc K)).mono ?_
  filter_upwards [menu_pos, eventually_gt_atTop 0] with n hm hn X ⟨h1, d, hE, hd⟩
  have hf := D.h1.sq
  have hg : MemLp (linePilot (k n) X) 2 volume := (pilot_spl (K n hn) X).sq
  set s := sig v d (gap4 c n) / (6 * bestCount (pr v) n ^ 2) with hs
  refine ⟨⟨linePilot (k n) X, d, fun m => rhoOut f (1 / m) (k n) X,
    baseOut f (linePilot (k n) X) (k n) X + s, ⟨hE, hd, fun m hmm => ?_⟩, fun m hmm => ?_⟩,
    ⟨linePilot (k n) X, d, fun m => rho f (1 / m) (fun x => linePilot (k n) X x - f x) X,
      base f (linePilot (k n) X) X + s, ⟨hE, hd, fun m hmm => ?_⟩, fun m hmm => ?_⟩⟩
  · have := (h1 m hmm).1
    have : 0 ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) := by positivity
    linarith
  · have hm0 : (0:ℝ) < m := by exact_mod_cast hm m hmm
    beta_reduce
    rw [lineCritOut, critOut_eq (by positivity) hf (K n hn).sq hg, lossAt, exc, ← hs]; ring
  · obtain ⟨a1, a2⟩ := h1 m hmm
    have e : rho f (1 / m) (fun x => linePilot (k n) X x - f x) X =
        rhoOut f (1 / m) (k n) X + (∑ i, dq (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2 := by
      rw [rhoOut]; ring
    rw [e]
    have := abs_add_le (rhoOut f (1 / m) (k n) X) ((∑ i, dq (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2)
    linarith
  · have hm0 : (0:ℝ) < m := by exact_mod_cast hm m hmm
    beta_reduce
    rw [lineCrit, crit_eq (by positivity) hf hg, lossAt, exc, ← hs]; ring

/-- The least loss is found, given one bound for near ties for every η. -/
theorem finds (D : Dens U f v C) (hc : 0 < c) (hτ : τ ∈ Icc (0:ℝ) 1)
    (hL : ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      CloseTo (pr v) n m → τ * spread f (1 / m) ≤ η / √(log n))
    (hG : Likely f fun _ X => Good f v C c X) (crit : ∀ n : ℕ, ℕ → (Fin n → ℝ) → ℝ)
    (hS : Likely f fun n X => Splits U f v c τ X fun m => crit n m X) {T : ℝ} (hT0 : 0 < T)
    (hT : ∀ η ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | Tie f (η * Gap.gapScale (pr v) n) X} ≤ ENNReal.ofReal (T * η)) :
    Likely f fun n X => FindsBest f (crit n) X := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he0, heε⟩ : ∃ e > (0:ℝ), ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, (ENNReal.ofReal_toReal hne).le⟩
  set η := min 1 (e / (2 * T)) with hηd
  have hη : 0 < η := by positivity
  have hη2 : T * η ≤ e / 2 := by
    calc _ ≤ T * (e / (2 * T)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  filter_upwards [hT η ⟨hη, min_le_left _ _⟩, good_enough D hc hτ hL hη,
    ENNReal.tendsto_nhds_zero.1 (hG.and hS) (ENNReal.ofReal (e / 2))
      (ENNReal.ofReal_pos.mpr (by positivity))] with n h1 h2 h3
  refine le_trans ?_ heε
  rw [show e = e / 2 + e / 2 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans
    (add_le_add h3 (h1.trans (ENNReal.ofReal_le_ofReal hη2))))
  by_cases hA : Good f v C c X ∧ Splits U f v c τ X fun m => crit n m X
  · refine .inr ?_
    by_contra hB
    exact hX (h2 X _ hA.1 hA.2 hB)
  · exact .inl hA

end OracleCount.RegularSecond.LineSpline

namespace OracleCount.RegularSecond

open LineSpline in
/-- **Goal 11.** -/
theorem exact_choice_line : ExactChoiceLine := by
  intro Ω hΩ
  obtain ⟨U, P⟩ := exists_pair hΩ
  refine ⟨fun δ hδ => exists_kernel P hδ, fun f f' c k hf hs hc hk => ?_⟩
  obtain ⟨v, C, D, hv⟩ := exists_dens P hf hs
  have he := P.ae_eq (f := f) fun x hx => (hf.outside x hx).1
  have hA := D.energy_pos
  set F := U.indicator f with hF
  have K (n : ℕ) (hn : 0 < n) : Ker U (gap4 c n) (cut U (k n)) :=
    ker_cut P (δ := gap4 c n) (by
      have : (0:ℝ) < n := by exact_mod_cast hn
      unfold gap4; positivity) (hk n hn)
  have eM (n : ℕ) : lineCount f' n = bestCount (LineSpline.pr v) n := by
    rw [pr_count, LineSpline.count_congr hv.symm]
  -- everything for F
  have tr {Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : Likely f Q) : Likely F Q := by
    simpa only [Likely, law_congr he] using h
  have hG : Likely F fun _ X => Good F v C c X := by
    refine (((tr (low_likely hΩ hf D hv he)).and (lowA_likely D)).and
      ((lowB_likely D).and (tr (bad_likely noise_upper_line hΩ hf hc D hv he)))).mono
      (.of_forall fun n X ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨?_, h2, h3, ?_⟩)
    · simpa only [loss_congr he, scale_congr he hv] using h1
    · simpa only [loss_congr he, scale_congr he hv, risk_congr he] using h4
  obtain ⟨T, hT0, hT⟩ := tie_le gap_line hΩ hf
  have hT' : ∀ η ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      sampleLaw F n {X | Tie F (η * Gap.gapScale (LineSpline.pr v) n) X} ≤ ENNReal.ofReal (T * η) := by
    intro η hη
    filter_upwards [hT η hη] with n h
    simpa only [Tie, Gap.gapScale, law_congr he, loss_congr he, ← eM] using h
  have hS := splits_likely D P hc K
  -- back to f
  have back (crit crit' : ∀ n : ℕ, ℕ → (Fin n → ℝ) → ℝ)
      (hcc : ∀ n, 0 < n → ∀ X : Fin n → ℝ, (∀ i, X i ∈ U) → ∀ m, crit n m X = crit' n m X)
      (h : Likely F fun n X => FindsBest F (crit' n) X) :
      Tendsto (fun n : ℕ => sampleLaw f n {X | ¬ FindsBest f (crit n) X}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← law_congr he]
    refine measure_mono_ae ?_
    filter_upwards [D.ae_mem n] with X hX hbad hgood
    refine hbad ?_
    simpa only [FindsBest, hcc n hn X hX, loss_congr he] using hgood
  refine ⟨back _ (fun n => lineCritOut (cut U (k n)))
      (fun n hn X hX m => critOut_cut P (hk n hn) hX m)
      (finds D hc (τ := 0) ⟨le_rfl, zero_le_one⟩ (fun η hη => .of_forall fun n m _ => ?_) hG _
        (hS.mono (.of_forall fun n X h => h.1)) hT0 hT'), fun hL => ?_⟩
  · rw [zero_mul]; positivity
  · have hL' : Integrable v ∨ LogMoment F (1/2) :=
      hL.imp (fun h => h.congr hv.symm) (moment_congr he.symm)
    exact back _ (fun n => lineCrit (cut U (k n))) (fun n hn X hX m => crit_cut P (hk n hn) hX m)
      (finds D hc (τ := 1) ⟨zero_le_one, le_rfl⟩
        (fun η hη => by simpa only [one_mul] using spread_near D hc hL' hη) hG _
        (hS.mono (.of_forall fun n X h => h.2)) hT0 hT')

end OracleCount.RegularSecond

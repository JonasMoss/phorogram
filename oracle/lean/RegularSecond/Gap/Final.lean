module

public import RegularSecond.Gap.Local

/-! # The gap between the best and the second best number of bins

Theorem A of `oracle/notes/regular-exact.md`, for every nonuniform density in H¹[0,1]. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap
open Noise Formula

variable {f f' : ℝ → ℝ}

theorem TwoNear.mono {ι : Type*} {θ θ' : ℝ} {X : ι → ℝ} (h : TwoNear θ X) (hθ : θ ≤ θ') :
    TwoNear θ' X := by
  obtain ⟨i, j, hij, h⟩ := h
  exact ⟨i, j, hij, fun k => ⟨by linarith [(h k).1], by linarith [(h k).2]⟩⟩

theorem measurable_twoNear {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω] {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (θ : ℝ) : MeasurableSet {w | TwoNear θ fun i => X i w} := by
  have : {w | TwoNear θ fun i => X i w} = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), ⋂ k,
      ({w | X k w ≤ X i w + θ} ∩ {w | X k w ≤ X j w + θ}) := by
    ext w; simp [TwoNear]
  rw [this]
  exact .iUnion fun i => .iUnion fun j => .iUnion fun _ => .iInter fun k =>
    (measurableSet_le (hX k) ((hX i).add_const _)).inter
      (measurableSet_le (hX k) ((hX j).add_const _))

/-- The coupling costs at most n^(-p) times the gap scale for every p < 1/6. -/
theorem coupling_rate (hf : UnitH1 f f') {p : ℝ} (hp : p < 1/6) : ∀ᶠ n : ℕ in atTop,
    2 * (log n ^ 5 / n) ≤ (n:ℝ)^(-p) * gapScale f' n := by
  have hA := energy_pos hf
  let c := (slopeEnergy f' / 6) ^ (1/3:ℝ)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [log_pow_le 6 (2 / √c) (p := 1/6 - p) (by linarith), eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with n hl hn hL
  simp only [Function.comp] at hL
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h : 2 * log n ^ 6 ≤ √(bestCount f' n) * (n:ℝ)^(-p) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hl
    rw [best_eq hf, sqrt_mul hc.le, sqrt_eq_rpow ((n:ℝ) ^ (1/3:ℝ)),
      ← rpow_mul hn0.le, mul_assoc, ← rpow_add hn0]
    rw [show (1/3:ℝ) * (1/2) + -p = 1/6-p by ring]
    exact hl.trans_eq (mul_comm _ _)
  have h1 : √(log (n:ℝ)) ≤ log n := by
    rw [sqrt_le_left (by linarith)]; nlinarith
  have h2 : 0 < √(log (n:ℝ)) := by positivity
  rw [gapScale, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hn0 (by positivity)]
  calc 2 * log (n:ℝ) ^ 5 * (n * √(log n)) ≤ 2 * log (n:ℝ) ^ 5 * (n * log n) := by gcongr
    _ = 2 * log (n:ℝ) ^ 6 * n := by ring
    _ ≤ √(bestCount f' n) * (n:ℝ)^(-p) * n := by gcongr
    _ = _ := by ring

theorem coupling_small (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    2 * (log n ^ 5 / n) ≤ ε * gapScale f' n := by
  have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/7)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [coupling_rate hf (by norm_num : (1/7:ℝ) < 1/6),h0.eventually_le_const hε]
    with n hn hs
  exact hn.trans (mul_le_mul_of_nonneg_right hs (by unfold gapScale; positivity))

/-- The empirical gap bound is simultaneous in the tolerance. The slack in
the exponent comes solely from the menu coupling. -/
theorem second_rate_of_lt (hf : UnitH1 f f') {p : ℝ} (hp : p < 1/6) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ ε ≥ (0:ℝ),
    sampleLaw f n {X | ∃ m k, Second f (ε * gapScale f' n) X m k} ≤
      ENNReal.ofReal (C * (ε + (n:ℝ)^(-p))) := by
  classical
  obtain ⟨C, hC, δ, hδ, hδ1, hgauss⟩ := gauss_gap_uniform hf
  obtain ⟨C2, hC2, M, htr⟩ := noise_transfer hf
  obtain ⟨D,hD,hloc⟩ := second_close_rate hf hδ hδ1 1
  refine ⟨C + C2 + D + 8, by positivity, ?_⟩
  filter_upwards [hgauss, htr, coupling_rate hf hp, Noise.near_menu hf, hloc,
    (best_tendsto hf).eventually_ge_atTop 0, eventually_ge_atTop 1]
    with n hgauss ⟨hM, hnM, hdvd, htr⟩ hcoup hnear hloc hb hn ε hε
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let t := ε + (n:ℝ)^(-p)
  have ht : 0 < t := by unfold t; positivity
  have hgap : 0 ≤ gapScale f' n := by unfold gapScale; positivity
  rcases le_or_gt ε 1 with he|he
  case inr =>
    have := hf.isProbability_sample n
    refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
    exact one_le_mul_of_one_le_of_one_le (by linarith) (he.le.trans (le_add_of_nonneg_right
      (by positivity)))
  set W := (menuF n).filter (Close f' δ n)
  have hWm (m : W) : m.1 ∈ menuF n := (Finset.mem_filter.1 m.2).1
  have hcard : W.card ≤ n := (Finset.card_filter_le _ _).trans (card_menuF n)
  have hpos {m : ℕ} (h : m ∈ menuF n) : 0 < m := (mem_menuF.1 h).1.1
  have hW {m : ℕ} (h : Close f' δ n m) : m ∈ W := by
    refine Finset.mem_filter.2 ⟨hnear m (h.trans ?_), h⟩
    nlinarith
  let r : ℕ → ℝ := riskAt f n
  let E (θ : ℝ) : Set (ℕ → ℝ) := {z | TwoNear θ fun m : W => -(r m + z m)}
  have hE (θ : ℝ) : MeasurableSet (E θ) := measurable_twoNear
    (X := fun (m : W) (z : ℕ → ℝ) => -(r m + z m))
    (fun m => ((measurable_pi_apply m.1).const_add _).neg) θ
  have h1 := htr (E (ε * gapScale f' n)) (E (t * gapScale f' n)) (hE _) (hE _)
    fun z z' hz h => by
      refine TwoNear.mono (TwoNear.perturb h (e := log n ^ 5 / n) fun m => ?_) (by unfold t; linarith)
      have := hz m (hWm m)
      rw [abs_sub_comm] at this
      convert this using 2; ring
  have h2 : normalLaw (Fin (M n)) {w | gNoise f n (M n) w ∈ E (t * gapScale f' n)} ≤
      ENNReal.ofReal (C * t + 7 / n) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : {w | gNoise f n (M n) w ∈ E (t * gapScale f' n)} = {w | TwoNear
        (t * gapScale f' n) fun m : W => -(r m + gForm (lossA f n (M n) m) 0 w)} := by
      ext w
      have : (fun m : W => -(r m + gNoise f n (M n) w m)) =
          fun m : W => -(r m + gForm (lossA f n (M n) m) 0 w) := by
        funext m; rw [gNoise, ite_eq_left (hWm m)]
      change TwoNear _ (fun m : W => -(r m + gNoise f n (M n) w m)) ↔ _
      rw [this]; rfl
    rw [e]
    exact hgauss t ht (M n) hM hnM W hcard
      (fun m hm => ⟨hdvd m (Finset.mem_filter.1 hm).1, (Finset.mem_filter.1 hm).2⟩) r
  have hsub : {X : Fin n → ℝ | ∃ m k, Second f (ε * gapScale f' n) X m k} ⊆
      {X : Fin n → ℝ | (fun m : ℕ => Formula.noise f m X) ∈ E (ε * gapScale f' n)} ∪ {X | ¬ (Inside X ∧ ∀ m k,
        Second f (1 * gapScale f' n) X m k → Close f' δ n m ∧ Close f' δ n k)} := by
    rintro X ⟨m, k, hmk⟩
    by_cases h : Inside X ∧ ∀ m k, Second f (1 * gapScale f' n) X m k →
      Close f' δ n m ∧ Close f' δ n k
    · left
      obtain ⟨hin, h⟩ := h
      obtain ⟨c1, c2⟩ := h m k ⟨hmk.1,hmk.2.1,hmk.2.2.1,hmk.2.2.2.1,
        hmk.2.2.2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hgap))⟩
      obtain ⟨p1, p2, p3, p4, p5⟩ := hmk
      refine ⟨⟨m, hW c1⟩, ⟨k, hW c2⟩, fun he => p3 (congrArg Subtype.val he), fun j => ?_⟩
      have hj := hpos (hWm j)
      have hL {i : ℕ} (hi : 0 < i) : r i + Formula.noise f i X = lossAt f i X :=
        (lossAt_eq_noise hf hi hn hin).symm
      have p6 := p4 j hj
      have hθ : 0 ≤ ε * gapScale f' n := mul_nonneg hε hgap
      simp only [hL hj, hL p1, hL p2]
      constructor <;> linarith
    · exact Or.inr h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (h1.trans (add_le_add le_rfl h2)) hloc).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv : 1 / (n:ℝ) ≤ t := by
    rw [one_div, ← Real.rpow_neg_one]
    exact (rpow_le_rpow_of_exponent_le hn' (show -1 ≤ -p by linarith)).trans
      (le_add_of_nonneg_left hε)
  calc
    _ = C * t + (C2 + 7 + D) * (1 / (n:ℝ)) := by ring
    _ ≤ C * t + (C2 + 7 + D) * t := by gcongr
    _ ≤ (C + C2 + D + 8) * t := by linarith

/-- Theorem A with the paper's exponent and only H¹ regularity. -/
theorem second_rate (hf : UnitH1 f f') : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ ε > (0:ℝ),
    sampleLaw f n {X | ∃ m k, Second f (ε * gapScale f' n) X m k} ≤
      ENNReal.ofReal (C * (ε + (n:ℝ)^(-(1/7):ℝ))) := by
  obtain ⟨C,hC,h⟩ := second_rate_of_lt hf (by norm_num : (1/7:ℝ) < 1/6)
  exact ⟨C,hC,h.mono fun _ hn ε hε => hn ε hε.le⟩

/-- **The gap**, for one density. -/
theorem second_rare (hf : UnitH1 f f') : ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ m k, Second f (ε * gapScale f' n) X m k} ≤ ENNReal.ofReal (C * ε) := by
  obtain ⟨C,hC,h⟩ := second_rate hf
  have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/7)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨2*C,by positivity,fun ε hε => ?_⟩
  filter_upwards [h,h0.eventually_le_const hε] with n hn hs
  simp only [Function.comp] at hs
  exact (hn ε hε).trans (ENNReal.ofReal_le_ofReal (by nlinarith))

/-- **Theorem A.** -/
theorem _root_.OracleCount.RegularSecond.gap_unit : GapUnit := fun f f' hf => by
  obtain ⟨C, _, h⟩ := second_rare hf
  exact ⟨C, h⟩

end OracleCount.RegularSecond.Gap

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

/-- The coupling error is small compared with the gap scale. -/
theorem coupling_small (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    2 * (log n ^ 5 / n) ≤ ε * gapScale f' n := by
  filter_upwards [log_le_best hf 6 (2 / ε) (p := 1/2) (by norm_num), eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with n h hn hL
  simp only [Function.comp] at hL
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [← sqrt_eq_rpow, div_mul_eq_mul_div, div_le_iff₀ hε] at h
  have h1 : √(log (n:ℝ)) ≤ log n := by
    rw [sqrt_le_left (by linarith)]; nlinarith
  have h2 : 0 < √(log (n:ℝ)) := by positivity
  rw [gapScale, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hn0 (by positivity)]
  calc 2 * log (n:ℝ) ^ 5 * (n * √(log n)) ≤ 2 * log (n:ℝ) ^ 5 * (n * log n) := by gcongr
    _ = 2 * log (n:ℝ) ^ 6 * n := by ring
    _ ≤ √(bestCount f' n) * ε * n := by gcongr
    _ = _ := by ring

/-- **The gap**, for one density. -/
theorem second_rare (hf : UnitH1 f f') : ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ m k, Second f (ε * gapScale f' n) X m k} ≤ ENNReal.ofReal (C * ε) := by
  classical
  obtain ⟨C, hC, δ, hδ, hδ1, hgauss⟩ := gauss_gap hf
  obtain ⟨C2, hC2, M, htr⟩ := noise_transfer hf
  refine ⟨2 * C + 2, by positivity, fun ε hε => ?_⟩
  have hloc := second_close hf hδ hδ1 ε
  filter_upwards [hgauss (2 * ε) (by positivity), htr, coupling_small hf hε, Noise.near_menu hf,
    (ENNReal.tendsto_nhds_zero.1 hloc) (ENNReal.ofReal ε) (by simpa using hε),
    (tendsto_const_div_atTop_nhds_zero_nat (C2 + 7)).eventually (gt_mem_nhds hε),
    (best_tendsto hf).eventually_ge_atTop 0, eventually_ge_atTop 1]
    with n hgauss ⟨hM, hnM, hdvd, htr⟩ hcoup hnear hloc hsmall hb hn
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
  have h1 := htr (E (ε * gapScale f' n)) (E (2 * ε * gapScale f' n)) (hE _) (hE _)
    fun z z' hz h => by
      refine TwoNear.mono (TwoNear.perturb h (e := log n ^ 5 / n) fun m => ?_) (by linarith)
      have := hz m (hWm m)
      rw [abs_sub_comm] at this
      convert this using 2; ring
  have h2 : normalLaw (Fin (M n)) {w | gNoise f n (M n) w ∈ E (2 * ε * gapScale f' n)} ≤
      ENNReal.ofReal (C * (2 * ε) + 7 / n) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : {w | gNoise f n (M n) w ∈ E (2 * ε * gapScale f' n)} = {w | TwoNear
        (2 * ε * gapScale f' n) fun m : W => -(r m + gForm (lossA f n (M n) m) 0 w)} := by
      ext w
      have : (fun m : W => -(r m + gNoise f n (M n) w m)) =
          fun m : W => -(r m + gForm (lossA f n (M n) m) 0 w) := by
        funext m; rw [gNoise, ite_eq_left (hWm m)]
      change TwoNear _ (fun m : W => -(r m + gNoise f n (M n) w m)) ↔ _
      rw [this]; rfl
    rw [e]
    exact hgauss (M n) hM hnM W hcard
      (fun m hm => ⟨hdvd m (Finset.mem_filter.1 hm).1, (Finset.mem_filter.1 hm).2⟩) r
  have hsub : {X : Fin n → ℝ | ∃ m k, Second f (ε * gapScale f' n) X m k} ⊆
      {X : Fin n → ℝ | (fun m : ℕ => Formula.noise f m X) ∈ E (ε * gapScale f' n)} ∪ {X | ¬ (Inside X ∧ ∀ m k,
        Second f (ε * gapScale f' n) X m k → Close f' δ n m ∧ Close f' δ n k)} := by
    rintro X ⟨m, k, hmk⟩
    by_cases h : Inside X ∧ ∀ m k, Second f (ε * gapScale f' n) X m k →
      Close f' δ n m ∧ Close f' δ n k
    · left
      obtain ⟨hin, h⟩ := h
      obtain ⟨c1, c2⟩ := h m k hmk
      obtain ⟨p1, p2, p3, p4, p5⟩ := hmk
      refine ⟨⟨m, hW c1⟩, ⟨k, hW c2⟩, fun he => p3 (congrArg Subtype.val he), fun j => ?_⟩
      have hj := hpos (hWm j)
      have hL {i : ℕ} (hi : 0 < i) : r i + Formula.noise f i X = lossAt f i X :=
        (lossAt_eq_noise hf hi hn hin).symm
      have p6 := p4 j hj
      have hθ : 0 ≤ ε * gapScale f' n := by unfold gapScale; positivity
      simp only [hL hj, hL p1, hL p2]
      constructor <;> linarith
    · exact Or.inr h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (h1.trans (add_le_add le_rfl h2)) hloc).trans ?_))
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_div] at hsmall
  linarith

/-- **Theorem A.** -/
theorem _root_.OracleCount.RegularSecond.gap_unit : GapUnit := fun f f' hf => by
  obtain ⟨C, _, h⟩ := second_rare hf
  exact ⟨C, h⟩

end OracleCount.RegularSecond.Gap

module

public import PhiFinite.LevelInside
public import PhiFinite.Quiet
public import PhiFinite.UnderCount
import Mathlib.Tactic

/-! # The mean over the inside for one level

`level_err`, 9.7(b) of `oracle/notes/phi-law-finite.md`. A path that comes close to the level is
under a wedge or not quiet. The first is counted by `under_count` with the means of
`LevelInside`, the second has a probability of at most δ^4 (`split_count`). With ν = N^(1/48) and
L = ν^32 the error of Lemma 7 is of order ν^40 δ. A window that is near and not firm passes the
level m' = max(0, m-h-1), and its even times stay below m'+2h+1, or its maximum is 0. The mean of
the loss on these windows is of order ν^47 δ, and the length of a window is ν^48 δ. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ### The count -/

theorem steps_end (a N : ℕ) (g : ℕ → ℝ) : psum g (a+N) - psum g a = psum (stepsFrom a g) N := by
  rw [psum_add, add_sub_cancel_left]; rfl

theorem steps_lint {G : (ℕ → ℝ) → ℝ≥0∞} (hG : Measurable G) (a : ℕ) :
    ∫⁻ g, G (stepsFrom a g) ∂gaussLaw = ∫⁻ g, G g ∂gaussLaw := by
  conv_rhs => rw [← steps_law a, lintegral_map hG (steps_measurable a)]

/-- F is bounded by a function f of the inside if the path is quiet, and by u in any case. -/
theorem split_count {δ K w Y K₁ : ℝ} {a N : ℕ} {F : (ℕ → ℝ) → ℝ≥0∞} {f u : (ℕ → ℝ) → ℝ}
    (hc : ∀ F : (ℕ → ℝ) → ℝ≥0∞, Measurable F →
      (∀ g g' : ℕ → ℝ, (∀ l, a ≤ l → l < a + N → g l = g' l) → F g = F g') →
        ∫⁻ g, {g | Under δ K w a N g}.indicator F g ∂gaussLaw ≤ ENNReal.ofReal (K₁ * δ) *
          ∫⁻ g, F g * ENNReal.ofReal ((1 + high a N g) *
            (1 + max 0 (high a N g - (psum g (a+N) - psum g a)))) ∂gaussLaw)
    (hq : gaussLaw.real {g | ¬ Quiet δ Y a g} ≤ δ^4) (hδ : 0 < δ) (hf : Measurable f)
    (hf0 : ∀ s, 0 ≤ f s) (hfl : ∀ s s' : ℕ → ℝ, (∀ l < N, s l = s' l) → f s = f s')
    (hu : Integrable u gaussLaw) (hum : Measurable u) (hu0 : ∀ s, 0 ≤ u s)
    (h1 : ∀ g, Quiet δ Y a g → F g ≤ {g | Under δ K w a N g}.indicator
      (fun g => ENNReal.ofReal (f (stepsFrom a g))) g)
    (h2 : ∀ g, F g ≤ ENNReal.ofReal (δ^2 * u (stepsFrom a g) + 1/δ^2)) {c : ℝ}
    (hcu : ∫ s, u s ∂gaussLaw ≤ c) :
    ∫⁻ g, F g ∂gaussLaw ≤ ENNReal.ofReal (K₁ * δ) *
      ∫⁻ s, ENNReal.ofReal (f s * countWeight N s) ∂gaussLaw + ENNReal.ofReal (δ^2 * (c+1)) := by
  classical
  have hm := steps_measurable a
  have hc0 : 0 ≤ c := (integral_nonneg hu0).trans hcu
  let F₁ : (ℕ → ℝ) → ℝ≥0∞ := {g | Under δ K w a N g}.indicator
    fun g => ENNReal.ofReal (f (stepsFrom a g))
  let F₂ (g : ℕ → ℝ) : ℝ≥0∞ := ENNReal.ofReal (δ^2 * u (stepsFrom a g))
  let F₃ : (ℕ → ℝ) → ℝ≥0∞ := {g | ¬ Quiet δ Y a g}.indicator fun _ => ENNReal.ofReal (1/δ^2)
  have m1 : Measurable F₁ := (hf.comp hm).ennreal_ofReal.indicator (under_measurable δ K w a N)
  have m2 : Measurable F₂ := ((hum.comp hm).const_mul _).ennreal_ofReal
  have h3 (g : ℕ → ℝ) : F g ≤ F₁ g + F₂ g + F₃ g := by
    by_cases h : Quiet δ Y a g
    · exact (h1 g h).trans (le_self_add.trans le_self_add)
    · have e : F₃ g = ENNReal.ofReal (1/δ^2) :=
        indicator_of_mem (show g ∈ {g | ¬ Quiet δ Y a g} from h) _
      rw [e]
      refine (h2 g).trans ?_
      rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (hu0 _)) (by positivity)]
      exact add_le_add le_add_self le_rfl
  refine (lintegral_mono h3).trans ?_
  have m3 : Measurable fun g => F₁ g + F₂ g := m1.add m2
  rw [lintegral_add_left m3, lintegral_add_left m1, add_assoc]
  refine add_le_add ?_ ?_
  · have m4 : Measurable fun g => ENNReal.ofReal (f (stepsFrom a g)) :=
      (hf.comp hm).ennreal_ofReal
    have m5 : Measurable fun s => ENNReal.ofReal (f s * countWeight N s) :=
      (hf.mul (countWeight_measurable N)).ennreal_ofReal
    refine (hc _ m4 fun g g' h => ?_).trans_eq ?_
    · rw [hfl (stepsFrom a g) (stepsFrom a g') fun l hl => h (a+l) (by omega) (by omega)]
    · congr 1
      rw [← steps_lint m5 a]
      refine lintegral_congr fun g => ?_
      rw [steps_end, ENNReal.ofReal_mul (hf0 _)]
      rfl
  · have k1 : ∫⁻ g, F₂ g ∂gaussLaw ≤ ENNReal.ofReal (δ^2 * c) := by
      refine (steps_lint (hum.const_mul (δ^2)).ennreal_ofReal a).trans_le ?_
      refine lint_le (fun _ => le_rfl) (fun s => mul_nonneg (by positivity) (hu0 s))
        (hu.const_mul _) ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hcu (by positivity)
    have k2 : ∫⁻ g, F₃ g ∂gaussLaw ≤ ENNReal.ofReal (δ^2) := by
      refine (lintegral_indicator_const_le _ _).trans ?_
      rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_)
      field_simp
    refine (add_le_add k1 k2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

theorem errBound_congr {N L : ℕ} (hN : 1 ≤ N) (hL : L ≤ N-1) {s s' : ℕ → ℝ}
    (h : ∀ l < N, s l = s' l) : errBound N L s = errBound N L s' := by
  classical
  have h1 : ∀ l < N-1, s l = s' l := fun l hl => h l (by omega)
  have h2 : ∀ l < L+1, stepsFrom (N-1-L) s l = stepsFrom (N-1-L) s' l :=
    fun l hl => h _ (by omega)
  unfold errBound
  rw [osc_congr h, top_congr 0 h1, psum_congr h le_rfl, osc_congr h2, lastSlope_congr h1]

/-! ### Levels -/

theorem live_high {m : ℝ} (hm : 0 ≤ m) (s : ℕ → ℝ) (n : ℕ) : Live m s n ↔ m < top 0 s n := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact h.trans_le (le_top hj)
  · intro h
    rcases top_cases 0 s n with h1 | ⟨j, hj, h1⟩
    · linarith
    · exact ⟨j, hj, h1 ▸ h⟩

/-- A level below the highest even point does not change the loss. -/
theorem loss_level {m : ℝ} (hm : 0 ≤ m) {s : ℕ → ℝ} {n : ℕ} (h : m ≤ topPar 0 0 s n) :
    loss 0 m s n = loss 0 0 s n := by
  have h1 : top m s n = top 0 s n := le_antisymm
    (top_le_iff.mpr ⟨h.trans (topPar_le_top _ _ _ _), fun j hj => le_top hj⟩)
    (top_le_iff.mpr ⟨hm.trans (floor_le_top _ _ _), fun j hj => le_top hj⟩)
  have h2 : topPar 0 m s n = topPar 0 0 s n := le_antisymm
    (topPar_le_iff.mpr ⟨h, fun j hj hj2 => le_topPar hj hj2⟩)
    (topPar_le_iff.mpr ⟨hm.trans (floor_le_topPar _ _ _ _), fun j hj hj2 => le_topPar hj hj2⟩)
  rw [loss, loss, h1, h2]

/-- If an even time is above the level and n is odd, the first passage is before n. -/
theorem early {m : ℝ} (hm : 0 ≤ m) {s : ℕ → ℝ} {n : ℕ} (hn : Odd n) (h : m < topPar 0 0 s n) :
    Live m s n ∧ firstUp m s < n := by
  obtain ⟨j, hj, hj2, hj3⟩ : ∃ j ≤ n, j % 2 = 0 ∧ m < psum s j := by
    by_contra! h1
    exact absurd (topPar_le_iff.mpr ⟨hm, h1⟩) (not_le.mpr h)
  have h1 : firstUp m s ≤ j := Nat.sInf_le hj3
  have h2 := Nat.odd_iff.mp hn
  exact ⟨⟨j, hj, hj3⟩, by omega⟩

/-- The error of Lemma 7 for a level that is passed under a wedge only. -/
theorem err_budget : ∃ C : ℝ, 0 < C ∧ ∀ (δ K w Y K₁ : ℝ) (a N L : ℕ) (m : (ℕ → ℝ) → ℝ),
    0 < δ → 0 < K₁ → 1 ≤ L → L ≤ N-1 → OuterLevel a (N-1) m →
    (∀ F : (ℕ → ℝ) → ℝ≥0∞, Measurable F →
      (∀ g g' : ℕ → ℝ, (∀ l, a ≤ l → l < a + N → g l = g' l) → F g = F g') →
        ∫⁻ g, {g | Under δ K w a N g}.indicator F g ∂gaussLaw ≤ ENNReal.ofReal (K₁ * δ) *
          ∫⁻ g, F g * ENNReal.ofReal ((1 + high a N g) *
            (1 + max 0 (high a N g - (psum g (a+N) - psum g a)))) ∂gaussLaw) →
    gaussLaw.real {g | ¬ Quiet δ Y a g} ≤ δ^4 →
    (∀ g, Quiet δ Y a g → m g < high a N g → Under δ K w a N g) →
      ∫⁻ g, errFun (N-1) (m g, stepsFrom a g) ∂gaussLaw ≤ ENNReal.ofReal
        (K₁ * δ * (C * (N*√(N:ℝ)/L + √(N:ℝ)*√(L:ℝ))) + δ^2 * C) := by
  obtain ⟨C₁, hC₁, h1⟩ := inside_err
  obtain ⟨C₂, hC₂, h2⟩ := tail_mean
  refine ⟨C₁ + (16 + 8*C₂ + 1), by positivity, ?_⟩
  intro δ K w Y K₁ a N L m hδ hK₁ hL hLN hm hc hq hU
  have i1 : Integrable (fun s => 16 + 8*tailFour (N-1) s) gaussLaw :=
    (integrable_const _).add ((tailFour_integrable _).const_mul _)
  have e1 : ∫ s, (16 + 8*tailFour (N-1) s) ∂gaussLaw ≤ 16 + 8*C₂ := by
    rw [integral_add (integrable_const _) ((tailFour_integrable _).const_mul _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [h2 (N-1)]
  have h3 := split_count (F := fun g => errFun (N-1) (m g, stepsFrom a g)) hc hq hδ
    (errBound_measurable N L) (errBound_nonneg N L)
    (fun s s' => errBound_congr (by omega) hLN) i1
    (((tailFour_measurable _).const_mul _).const_add _)
    (fun s => by have := tailFour_nonneg (N-1) s; positivity) (fun g hg => ?_) (fun g => ?_) e1
  · refine h3.trans ?_
    have h4 := h1 N L hL (by omega)
    refine (add_le_add (mul_le_mul_right h4 _) le_rfl).trans ?_
    have h5 : 0 ≤ N*√(N:ℝ)/L + √(N:ℝ)*√(L:ℝ) := by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ h5) (by positivity)
      linarith
    · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · by_cases h4 : Live (m g) (stepsFrom a g) (N-1)
    · have h5 : g ∈ {g | Under δ K w a N g} := hU g hg ((live_high (hm.nonneg g) _ _).mp h4)
      rw [indicator_of_mem h5]
      exact ENNReal.ofReal_le_ofReal (errBound_le (hm.nonneg g) (by omega) hL h4)
    · have h5 : errFun (N-1) (m g, stepsFrom a g) = 0 := by
        simp only [errFun, lossErr]
        rw [ite_eq_right h4, ENNReal.ofReal_zero]
      rw [h5]; exact bot_le
  · refine ENNReal.ofReal_le_ofReal ((lossErr_le (hm.nonneg g) _ _).trans ?_)
    let A := lastSlope (N-1) (stepsFrom a g)
    have hA : 0 ≤ A := lastSlope_nonneg _ _
    have e : tailFour (N-1) (stepsFrom a g) = A^4 := (lastSlope_four _ _).symm
    rw [e]
    have h4 : (2+2*A)^2 ≤ 16 + 8*A^4 := by nlinarith [sq_nonneg (A^2-1), sq_nonneg (A-1)]
    have h5 : 2+2*A ≤ δ^2*(2+2*A)^2 + 1/δ^2 := by
      have h6 : δ^2*(2+2*A)^2 + 1/δ^2 - 2*(2+2*A) = (δ*(2+2*A) - 1/δ)^2 := by field_simp; ring
      nlinarith [sq_nonneg (δ*(2+2*A) - 1/δ)]
    have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg δ)
    change 2+2*A ≤ _
    linarith

/-! ### The theorem -/

theorem level_err : ∀ x : ℝ, 0 < x → ∃ T : ℝ, 0 < T ∧ ∀ K w h Y : ℝ, 0 < K → 0 < w → 1 ≤ h →
    1 ≤ Y → ∀ y : ℝ, 0 < y → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N → Even N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (a : ℕ) (m : (ℕ → ℝ) → ℝ), 0 < δ → δ ≤ δ₀ → Even a →
      Measurable m → (∀ g, 0 ≤ m g) → (∀ g g', m (bend a (N-1) g g') = m g) →
      (∀ g, Quiet δ Y a g → m g < high a N g + h + 2 → Under δ K w a N g) →
        LevelErr δ h T x y a N m := by
  intro x hx
  obtain ⟨T, hT, Kt, hKt, tail⟩ := level_steep x hx
  refine ⟨T, hT, fun K w h Y hK hw hh hY y hy => ?_⟩
  obtain ⟨Km, hKm, mean⟩ := level_mean
  obtain ⟨Kf, hKf, firm⟩ := level_firm
  obtain ⟨Ce, hCe, budget⟩ := err_budget
  obtain ⟨Cz, hCz, zero⟩ := inside_zero
  obtain ⟨C₂, hC₂, two⟩ := inside_two
  obtain ⟨Co, hCo, four⟩ := osc_four
  obtain ⟨K₁, δ₁, hK₁, hδ₁, count⟩ := under_count K w hK hw
  obtain ⟨δ₂, hδ₂, quiet⟩ := quiet_prob Y (by linarith)
  -- the constants of the main terms
  let A₁ := K₁*(Ce*3)
  let A₂ := Kf*(1+(2*h+1))*A₁ + K₁*Cz
  let A₃ := K₁*C₂
  let A := (Km + Kt + 1)*A₁ + A₂ + A₃
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  have hA₃ : 0 < A₃ := by positivity
  have hA : 0 < A := by positivity
  refine ⟨⌈(2 + 2*A/y)^48⌉₊, fun N hN₀ hN hN2 => ?_⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨ν, hν0, hν⟩ : ∃ ν : ℝ, 0 ≤ ν ∧ ν^48 = N :=
    ⟨(N:ℝ)^(((48:ℕ):ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow hNr.le (by norm_num)⟩
  have hνl : 2 + 2*A/y ≤ ν := by
    refine le_of_pow_le_pow_left₀ (n := 48) (by norm_num) hν0 ?_
    rw [hν]; exact (Nat.le_ceil _).trans (by exact_mod_cast hN₀)
  have hν2 : 2 ≤ ν := by have : 0 < 2*A/y := by positivity
                         linarith
  have hν1 : 1 ≤ ν := by linarith
  have hνA : 2*A ≤ y*ν := by
    have h1 : 2*A/y ≤ ν := by linarith
    rw [div_le_iff₀ hy] at h1
    linarith
  have hsN : √(N:ℝ) = ν^24 := by
    rw [← hν, show ν^48 = (ν^24)^2 by ring, Real.sqrt_sq (by positivity)]
  -- the last L steps
  let L := ⌈ν^32⌉₊
  have hL1 : ν^32 ≤ L := Nat.le_ceil _
  have hν32 : 1 ≤ ν^32 := one_le_pow₀ hν1
  have hL2 : (L:ℝ) ≤ ν^32 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hLN : L ≤ N-1 := by
    have h1 : (4:ℝ) ≤ ν^16 := by
      calc (4:ℝ) ≤ 2^16 := by norm_num
        _ ≤ ν^16 := by gcongr
    have h2 : (L:ℝ) + 1 ≤ N := by
      rw [← hν, show ν^48 = ν^32*ν^16 by ring]; nlinarith
    have : L + 1 ≤ N := by exact_mod_cast h2
    omega
  have hn : 0 < N-1 := by omega
  have hodd : Odd (N-1) := Nat.Even.sub_odd hN hN2 odd_one
  have rate : N*√(N:ℝ)/L + √(N:ℝ)*√(L:ℝ) ≤ 3*ν^40 := by
    have hL0 : (0:ℝ) < L := by linarith
    have h1 : N*√(N:ℝ)/L ≤ ν^40 := by
      rw [hsN, ← hν, div_le_iff₀ hL0]
      calc ν^48*ν^24 = ν^40*ν^32 := by ring
        _ ≤ ν^40*L := by gcongr
    have h2 : √(L:ℝ) ≤ 2*ν^16 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc (L:ℝ) ≤ 4*ν^32 := by linarith
        _ = _ := by ring
    have h3 : √(N:ℝ)*√(L:ℝ) ≤ 2*ν^40 := by
      rw [hsN]
      calc ν^24*√(L:ℝ) ≤ ν^24*(2*ν^16) := by gcongr
        _ = _ := by ring
    linarith
  -- the constants of the paths that are not quiet
  let Q₂ := Kf*(1+(2*h+1))*Ce + 1
  let Q₃ := Co*(N:ℝ)^2 + 1
  let Q := (Km + Kt + 1)*Ce + ν^7*Q₂ + Q₃
  have hQ₂ : 0 < Q₂ := by positivity
  have hQ₃ : 0 < Q₃ := by positivity
  have hQ : 0 < Q := by positivity
  refine ⟨min (min δ₁ δ₂) (min 1 (y*N/(2*Q))), by positivity, ?_⟩
  intro δ a m hδ hδ₀ ha hmm hm0 hmb hU
  have d1 : δ ≤ δ₁ := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ ≤ δ₂ := hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ ≤ 1 := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : Q*δ ≤ y*N/2 := by
    have h1 := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- what is enough for all numbers
  have enough : A*ν^47*δ + Q*δ^2 ≤ y*(N*δ) := by
    have h1 : A*ν^47 ≤ y*N/2 := by
      rw [← hν]
      have : 2*A*ν^47 ≤ y*ν*ν^47 := by gcongr
      calc A*ν^47 = 2*A*ν^47/2 := by ring
        _ ≤ y*ν*ν^47/2 := by linarith
        _ = _ := by ring
    calc A*ν^47*δ + Q*δ^2 = (A*ν^47 + Q*δ)*δ := by ring
      _ ≤ (y*N/2 + y*N/2)*δ := by gcongr
      _ = _ := by ring
  have hc := fun (F : (ℕ → ℝ) → ℝ≥0∞) => count δ a N F hδ d1 ha hN hN2
  have hq := quiet δ a hδ d2
  have hm : OuterLevel a (N-1) m := ⟨hmm, hm0, hmb⟩
  let s (g : ℕ → ℝ) := stepsFrom a g
  have ms : Measurable s := steps_measurable a
  have mhi : Measurable fun g => high a N g := (top_measurable 0 _).comp ms
  have mev : Measurable fun g => highEven a N g := (topPar_measurable 0 0 _).comp ms
  have mgap : Measurable fun g => gap a N g := (loss_meas 0 0 _).comp ms
  have gap0 (g : ℕ → ℝ) : 0 ≤ gap a N g := loss_nonneg _ _ _ _
  -- the error of Lemma 7
  let E₁ := A₁*ν^40*δ + Ce*δ^2
  have hE₁ : 0 ≤ E₁ := by positivity
  have err (m : (ℕ → ℝ) → ℝ) (hm : OuterLevel a (N-1) m)
      (hU : ∀ g, Quiet δ Y a g → m g < high a N g → Under δ K w a N g) :
      ∫⁻ g, errFun (N-1) (m g, stepsFrom a g) ∂gaussLaw ≤ ENNReal.ofReal E₁ := by
    refine (budget δ K w Y K₁ a N L m hδ hK₁ hL hLN hm hc hq hU).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : K₁*δ*(Ce*(N*√(N:ℝ)/L + √(N:ℝ)*√(L:ℝ))) ≤ K₁*δ*(Ce*(3*ν^40)) := by gcongr
    calc _ ≤ K₁*δ*(Ce*(3*ν^40)) + δ^2*Ce := by linarith
      _ = _ := by simp only [E₁, A₁]; ring
  have hE := err m hm fun g h1 h2 => hU g h1 (by linarith)
  have p40 : ν^40 ≤ ν^47 := pow_le_pow_right₀ hν1 (by norm_num)
  have small {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ Km + Kt + 1) : k*E₁ ≤ y*(N*δ) := by
    refine le_trans ?_ enough
    have h1 : k*A₁*ν^40*δ ≤ A*ν^47*δ := by
      have : k*A₁ ≤ A := by
        have := mul_le_mul_of_nonneg_right hk hA₁.le
        simp only [A]; linarith
      gcongr
    have h2 : k*Ce*δ^2 ≤ Q*δ^2 := by
      have : k*Ce ≤ Q := by
        have h3 := mul_le_mul_of_nonneg_right hk hCe.le
        have h4 : 0 ≤ ν^7*Q₂ := by positivity
        simp only [Q]; linarith
      gcongr
    calc k*E₁ = k*A₁*ν^40*δ + k*Ce*δ^2 := by simp only [E₁]; ring
      _ ≤ _ := add_le_add h1 h2
  have elive : {g | m g < high a N g} = {g | Live (m g) (stepsFrom a g) (N-1)} := by
    ext g; exact (live_high (hm0 g) _ _).symm
  -- the windows that are near and not firm
  let near : Set (ℕ → ℝ) := {g | m g ≤ high a N g + h ∧ highEven a N g ≤ m g + h}
  have mnear : MeasurableSet near := (measurableSet_le hmm (mhi.add_const h)).inter
    (measurableSet_le mev (hmm.add_const h))
  let m' (g : ℕ → ℝ) : ℝ := max 0 (m g - h - 1)
  have hm' : OuterLevel a (N-1) m' :=
    ⟨measurable_const.max ((hmm.sub_const h).sub_const 1), fun g => le_max_left _ _,
      fun g g' => by simp only [m', hmb]⟩
  have hE' := err m' hm' fun g h1 h2 => hU g h1 (by
    linarith [le_max_right 0 (m g - h - 1), show m' g < high a N g from h2])
  let E₂ := A₂*ν^40*δ + Q₂*δ^2
  have hE₂ : 0 ≤ E₂ := by positivity
  let B : Set (ℕ → ℝ) := {g | high a N g ≤ 0 ∧ m g ≤ high a N g + h}
  have mB : MeasurableSet B := (measurableSet_le mhi measurable_const).inter
    (measurableSet_le hmm (mhi.add_const h))
  have hB : gaussLaw B ≤ ENNReal.ofReal (K₁*Cz*ν^24*δ + δ^2) := by
    let Z : Set (ℕ → ℝ) := {s | top 0 s (N-1) ≤ 0}
    have mZ : MeasurableSet Z := measurableSet_le (top_measurable 0 _) measurable_const
    have h1 := split_count (F := B.indicator 1) (f := Z.indicator fun _ => 1) (u := fun _ => 0)
      hc hq hδ (measurable_const.indicator mZ)
      (fun s => indicator_nonneg (fun _ _ => zero_le_one) s)
      (fun s s' hs => ?_) (integrable_const _) measurable_const (fun _ => le_rfl)
      (fun g hg => ?_) (fun g => ?_) (c := 0) (by simp)
    · rw [lintegral_indicator_one mB] at h1
      refine h1.trans ?_
      have h2 : ∫⁻ s, ENNReal.ofReal (Z.indicator (fun _ => (1:ℝ)) s * countWeight N s) ∂gaussLaw ≤
          ENNReal.ofReal (Cz*√(N:ℝ)) := by
        refine le_trans (lintegral_mono fun s => ?_) (zero N hN)
        by_cases h3 : s ∈ Z
        · rw [indicator_of_mem h3, one_mul]
          exact (indicator_of_mem (show s ∈ {s | top 0 s (N-1) ≤ 0} from h3)
            fun s => ENNReal.ofReal (countWeight N s)).ge
        · rw [indicator_of_notMem h3, zero_mul, ENNReal.ofReal_zero]; exact bot_le
      refine (add_le_add (mul_le_mul_right h2 _) le_rfl).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), hsN]
      exact ENNReal.ofReal_le_ofReal (by apply le_of_eq; ring)
    · have h2 : s ∈ Z ↔ s' ∈ Z := by
        simp only [Z, mem_ofPred_eq]
        rw [top_congr 0 fun l hl => hs l (by omega)]
      by_cases h3 : s ∈ Z
      · rw [indicator_of_mem h3, indicator_of_mem (h2.mp h3)]
      · rw [indicator_of_notMem h3, indicator_of_notMem fun h4 => h3 (h2.mpr h4)]
    · by_cases h2 : g ∈ B
      · have h3 : g ∈ {g | Under δ K w a N g} := hU g hg (by linarith [h2.2])
        rw [indicator_of_mem h2, indicator_of_mem h3,
          indicator_of_mem (show stepsFrom a g ∈ Z from h2.1)]
        simp
      · rw [indicator_of_notMem h2]; exact bot_le
    · have h2 : (1:ℝ) ≤ δ^2*0 + 1/δ^2 := by
        rw [mul_zero, zero_add, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_one₀ hδ.le d3
      refine (indicator_le_self' (fun _ _ => zero_le_one) g).trans ?_
      exact ENNReal.ofReal_one.ge.trans (ENNReal.ofReal_le_ofReal h2)
  have hnear : gaussLaw near ≤ ENNReal.ofReal E₂ := by
    have h1 : near ⊆ {g | Live (m' g) (stepsFrom a g) (N-1) ∧
        topPar 0 (m' g) (stepsFrom a g) (N-1) ≤ m' g + (2*h+1)} ∪ B := by
      intro g hg
      have hg1 : m g ≤ high a N g + h := hg.1
      have hg2 : highEven a N g ≤ m g + h := hg.2
      have h2 : m g - h - 1 ≤ m' g := le_max_right _ _
      by_cases h3 : m' g < high a N g
      · refine .inl ⟨(live_high (hm'.nonneg g) _ _).mpr h3, topPar_le_iff.mpr ⟨by linarith,
          fun j hj hj2 => ?_⟩⟩
        have h4 : psum (stepsFrom a g) j ≤ highEven a N g := le_topPar hj hj2
        linarith
      · refine .inr ⟨?_, hg1⟩
        rcases le_total (m g - h - 1) 0 with h4 | h4
        · have : m' g = 0 := max_eq_left h4
          linarith
        · have : m' g = m g - h - 1 := max_eq_right h4
          linarith
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    have h2 := (firm a (N-1) m' (2*h+1) hn hm' (by linarith)).trans (mul_le_mul_right hE' _)
    refine (add_le_add h2 hB).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : K₁*Cz*ν^24*δ ≤ K₁*Cz*ν^40*δ := by
      have : ν^24 ≤ ν^40 := pow_le_pow_right₀ hν1 (by norm_num)
      gcongr
    calc _ ≤ Kf*(1+(2*h+1))*E₁ + (K₁*Cz*ν^40*δ + δ^2) := by linarith
      _ = _ := by simp only [E₁, E₂, A₂, Q₂]; ring
  -- the square of the loss there
  let E₃ := A₃*ν^54*δ + Q₃*δ^2
  have hE₃ : 0 ≤ E₃ := by positivity
  have hsq : ∫⁻ g, near.indicator (fun g => ENNReal.ofReal ((gap a N g)^2)) g ∂gaussLaw ≤
      ENNReal.ofReal E₃ := by
    obtain ⟨i1, e1⟩ := four N hN
    have h1 := split_count (F := near.indicator fun g => ENNReal.ofReal ((gap a N g)^2))
      (f := fun s => (loss 0 0 s (N-1))^2) (u := fun s => (osc N s)^4)
      hc hq hδ ((loss_meas 0 0 _).pow_const 2) (fun _ => sq_nonneg _)
      (fun s s' hs => by rw [loss_congr 0 0 fun l hl => hs l (by omega)]) i1
      ((osc_measurable N).pow_const 4) (fun s => pow_nonneg (osc_nonneg N s) 4)
      (fun g hg => ?_) (fun g => ?_) e1
    · refine h1.trans ((add_le_add (mul_le_mul_right (two N (ν^3) hN (one_le_pow₀ hν1)
        (by rw [← hν]; apply le_of_eq; ring)) _) le_rfl).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp only [E₃, A₃, Q₃]
      have : K₁*δ*(C₂*(N*(ν^3)^2)) = K₁*C₂*ν^54*δ := by rw [← hν]; ring
      rw [this]; ring
    · by_cases h2 : g ∈ near
      · have h3 : g ∈ {g | Under δ K w a N g} := hU g hg (by linarith [h2.1])
        rw [indicator_of_mem h2, indicator_of_mem h3]
        exact le_rfl
      · rw [indicator_of_notMem h2]; exact bot_le
    · refine (indicator_le_self' (fun _ _ => bot_le) g).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : gap a N g ≤ osc N (stepsFrom a g) := gap_le_osc N _
      have h3 := gap0 g
      have h4 : (gap a N g)^4 ≤ (osc N (stepsFrom a g))^4 := pow_le_pow_left₀ h3 h2 4
      have h5 : δ^2*(gap a N g)^4 + 1/δ^2 - 2*(gap a N g)^2 =
          (δ*(gap a N g)^2 - 1/δ)^2 := by field_simp; ring
      have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg δ)
      linarith [sq_nonneg (δ*(gap a N g)^2 - 1/δ), sq_nonneg (gap a N g)]
  -- the four claims
  unfold LevelErr
  dsimp only
  rw [elive]
  refine ⟨(mean a (N-1) m E₁ hn hm hE₁ hE).trans (small hKm.le (by linarith)), ?_, ?_, ?_⟩
  · rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal hE₂ hnear).trans (le_trans ?_ enough)
    have h1 : A₂*ν^40*δ ≤ A*ν^47*δ := by
      have : A₂ ≤ A := by
        have : 0 ≤ (Km + Kt + 1)*A₁ := by positivity
        simp only [A]; linarith
      gcongr
    have h2 : Q₂*δ^2 ≤ Q*δ^2 := by
      have h3 : 0 ≤ (Km + Kt + 1)*Ce := by positivity
      have h4 : Q₂ ≤ ν^7*Q₂ := le_mul_of_one_le_left hQ₂.le (one_le_pow₀ hν1)
      have : Q₂ ≤ Q := by simp only [Q]; linarith
      gcongr
    exact add_le_add h1 h2
  · let t := ν^7
    have ht : 0 < t := by positivity
    have h1 (g : ℕ → ℝ) : ENNReal.ofReal (near.indicator (gap a N) g) ≤
        ENNReal.ofReal t * near.indicator 1 g + ENNReal.ofReal (1/t) *
          near.indicator (fun g => ENNReal.ofReal ((gap a N g)^2)) g := by
      by_cases h2 : g ∈ near
      · rw [indicator_of_mem h2, indicator_of_mem h2, indicator_of_mem h2, Pi.one_apply, mul_one,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ht.le (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : t + 1/t*(gap a N g)^2 - 2*gap a N g = (gap a N g - t)^2/t := by field_simp; ring
        have h4 : 0 ≤ (gap a N g - t)^2/t := by positivity
        linarith [gap0 g]
      · rw [indicator_of_notMem h2, ENNReal.ofReal_zero]; exact bot_le
    have m1 : Measurable (near.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) := measurable_one.indicator mnear
    have m2 : Measurable (near.indicator fun g => ENNReal.ofReal ((gap a N g)^2)) :=
      (mgap.pow_const 2).ennreal_ofReal.indicator mnear
    have h2 : ∫⁻ g, ENNReal.ofReal (near.indicator (gap a N) g) ∂gaussLaw ≤
        ENNReal.ofReal (t*E₂ + 1/t*E₃) := by
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2,
        lintegral_indicator_one mnear, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul (by positivity)]
      exact add_le_add (mul_le_mul_right hnear _) (mul_le_mul_right hsq _)
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun g => indicator_nonneg (fun g _ => gap0 g) g)
      (mgap.indicator mnear).aestronglyMeasurable]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans (le_trans ?_ enough)
    have ht1 : 1 ≤ t := one_le_pow₀ hν1
    have h3 : t*E₂ + 1/t*E₃ = (A₂+A₃)*ν^47*δ + (ν^7*Q₂ + 1/t*Q₃)*δ^2 := by
      have hν' : ν ≠ 0 := by positivity
      simp only [E₂, E₃, t]; field_simp; ring
    have h4 : 1/t*Q₃ ≤ Q₃ := mul_le_of_le_one_left hQ₃.le ((div_le_one ht).mpr ht1)
    rw [h3]
    have h5 : 0 ≤ (Km + Kt + 1)*A₁ := by positivity
    have h6 : 0 ≤ (Km + Kt + 1)*Ce := by positivity
    have h7 : A₂ + A₃ ≤ A := by simp only [A]; linarith
    have h8 : ν^7*Q₂ + 1/t*Q₃ ≤ Q := by simp only [Q]; linarith
    gcongr
  · let G : Set (ℕ → ℝ) := {g | m g + h < highEven a N g ∧ T < gap a N g}
    have mG : MeasurableSet G := (measurableSet_lt (hmm.add_const h) mev).inter
      (measurableSet_lt measurable_const mgap)
    have h1 := tail a (N-1) m hn hm
    have h2 (g : ℕ → ℝ) : ENNReal.ofReal (G.indicator (gap a N) g) ≤
        {p : ℝ × (ℕ → ℝ) | T < loss 0 p.1 p.2 (N-1) ∧ Live p.1 p.2 (N-1) ∧
          firstUp p.1 p.2 < N-1}.indicator (lossFun (N-1)) (m g, stepsFrom a g) := by
      by_cases h3 : g ∈ G
      · have h4 : m g < topPar 0 0 (stepsFrom a g) (N-1) := by
          linarith [show m g + h < topPar 0 0 (stepsFrom a g) (N-1) from h3.1]
        have h5 : loss 0 (m g) (stepsFrom a g) (N-1) = gap a N g := loss_level (hm0 g) h4.le
        have h6 : (m g, stepsFrom a g) ∈ {p : ℝ × (ℕ → ℝ) | T < loss 0 p.1 p.2 (N-1) ∧
            Live p.1 p.2 (N-1) ∧ firstUp p.1 p.2 < N-1} :=
          ⟨by dsimp only; rw [h5]; exact h3.2, early (hm0 g) hodd h4⟩
        rw [indicator_of_mem h3, indicator_of_mem h6, ← h5]
        exact le_rfl
      · rw [indicator_of_notMem h3, ENNReal.ofReal_zero]; exact bot_le
    have h3 : 0 ≤ gaussLaw.real {g | Live (m g) (stepsFrom a g) (N-1)} := measureReal_nonneg
    have h4 : ∫⁻ g, ENNReal.ofReal (G.indicator (gap a N) g) ∂gaussLaw ≤ ENNReal.ofReal
        (x * gaussLaw.real {g | Live (m g) (stepsFrom a g) (N-1)} + Kt*E₁) := by
      refine (lintegral_mono h2).trans (h1.trans ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hKt.le]
      exact add_le_add le_rfl (mul_le_mul_right hE _)
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun g => indicator_nonneg (fun g _ => gap0 g) g)
      (mgap.indicator mG).aestronglyMeasurable]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h4).trans ?_
    exact add_le_add le_rfl (small hKt.le (by linarith))

end OracleCount.PhiFinite

module

public import PhiFinite.LevelDefs
public import PhiFinite.LossOver
import Mathlib.Tactic

/-! # Lemma 7 for a level that depends on the outside

9.7(b) of `oracle/notes/phi-law-finite.md`, the part without the count. The inside of the window is
a new bridge, and the level does not change with it. So the facts on the loss of a bridge over a
threshold hold with the mean over the outside (`inside_mean`). The error `lossErr` is a function of
the level and of the inside. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ### The error -/

/-- The error of Lemma 7 on one path: `passErr` and the overshoot `lastErr`. -/
def lossErr (m : ℝ) (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  open scoped Classical in
  if Live m s n then gapErr (n - firstUp m s) (psum s n - psum s (firstUp m s)) +
    (if Odd n ∧ firstUp m s = n then psum s n - m else 0) else 0

theorem lossErr_bridge {n : ℕ} (hn : 0 < n) (m x : ℝ) (g : ℕ → ℝ) :
    lossErr m n (bridge n x g) = passErr m x n g + lastErr m x n g := by
  classical
  unfold lossErr passErr lastErr
  dsimp only
  rw [bridge_end hn]
  by_cases h : Live m (bridge n x g) n
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [h, true_and]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h1 => h h1.2.1, add_zero]

theorem live_congr {m : ℝ} {n : ℕ} {s s' : ℕ → ℝ} (h : ∀ l < n, s l = s' l) :
    Live m s n ↔ Live m s' n := by
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [psum_congr h hj]

theorem first_congr {m : ℝ} {n : ℕ} {s s' : ℕ → ℝ} (h : ∀ l < n, s l = s' l) (hs : Live m s n) :
    firstUp m s' = firstUp m s := by
  obtain ⟨h1, h2, h3⟩ := first_iff.mp ⟨hs, rfl⟩
  refine (first_iff (n := n).mpr ⟨h1, ?_, fun j hj => ?_⟩).2
  · rwa [← psum_congr h h1]
  · rw [← psum_congr h (hj.le.trans h1)]; exact h3 j hj

theorem lossErr_congr (m : ℝ) {n : ℕ} {s s' : ℕ → ℝ} (h : ∀ l < n, s l = s' l) :
    lossErr m n s = lossErr m n s' := by
  classical
  unfold lossErr
  by_cases h1 : Live m s n
  · have h2 := (first_iff.mp ⟨h1, rfl⟩).1
    rw [ite_eq_left h1, ite_eq_left ((live_congr h).mp h1), first_congr h h1, psum_congr h le_rfl,
      psum_congr h h2]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ((live_congr h).mpr h2)]

theorem lossErr_nonneg (m : ℝ) (n : ℕ) (s : ℕ → ℝ) : 0 ≤ lossErr m n s := by
  unfold lossErr
  split_ifs with h h1
  · have := (first_iff.mp ⟨h, h1.2⟩).2.1
    exact add_nonneg (gapErr_nonneg _ _) (by linarith)
  · rw [add_zero]; exact gapErr_nonneg _ _
  · exact le_rfl

theorem lossErr_measurable (n : ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ) => lossErr p.1 n p.2 := by
  classical
  have h1 (k : ℕ) : Measurable fun p : ℝ × (ℕ → ℝ) => gapErr (n-k) (psum p.2 n - psum p.2 k) := by
    unfold gapErr
    exact (((continuous_abs.measurable.comp ((sum_joint n).sub (sum_joint k))).div_const
      _).const_add _).div_const _
  unfold lossErr
  refine Measurable.ite (live_measurable n) ((at_time h1 firstUp_measurable).add ?_)
    measurable_const
  exact Measurable.ite ((MeasurableSet.const _).inter
    ((measurableSet_singleton n).preimage firstUp_measurable))
    ((sum_joint n).sub measurable_fst) measurable_const

/-! ### The mean over the inside -/

/-- The level m is a function of the outside of the n steps from a on. -/
structure OuterLevel (a n : ℕ) (m : (ℕ → ℝ) → ℝ) : Prop where
  meas : Measurable m
  nonneg : ∀ g, 0 ≤ m g
  bend : ∀ g g', m (bend a n g g') = m g

/-- Φ depends on the first n steps. -/
def Inner (n : ℕ) (Φ : ℝ × (ℕ → ℝ) → ℝ≥0∞) : Prop :=
  ∀ (m : ℝ) (s s' : ℕ → ℝ), (∀ l < n, s l = s' l) → Φ (m, s) = Φ (m, s')

variable {a n : ℕ} {m : (ℕ → ℝ) → ℝ} {Φ Ψ : ℝ × (ℕ → ℝ) → ℝ≥0∞}

theorem steps_measurable (a : ℕ) : Measurable (stepsFrom a) := by
  unfold stepsFrom; fun_prop

theorem level_joint (hm : OuterLevel a n m) : Measurable fun g => (m g, stepsFrom a g) :=
  hm.meas.prodMk (steps_measurable a)

/-- The mean over the path is the mean over the outside of the mean over a new bridge. -/
theorem inside_mean (hm : OuterLevel a n m) (hΦ : Measurable Φ) (hn : Inner n Φ) :
    ∫⁻ g, Φ (m g, stepsFrom a g) ∂gaussLaw =
      ∫⁻ g, ∫⁻ h, Φ (m g, bridge n (psum g (a+n) - psum g a) h) ∂gaussLaw ∂gaussLaw := by
  have h1 : Measurable fun g => Φ (m g, stepsFrom a g) := hΦ.comp (level_joint hm)
  rw [← (window_fresh a n).lintegral_comp h1]
  refine (lintegral_prod _ (h1.comp (bend_measurable a n)).aemeasurable).trans ?_
  refine lintegral_congr fun g => lintegral_congr fun h => ?_
  change Φ (m (bend a n g h), stepsFrom a (bend a n g h)) = _
  rw [hm.bend]
  refine hn _ _ _ fun l hl => ?_
  refine (ite_eq_left (by omega)).trans ?_
  rw [Nat.add_sub_cancel_left]

/-- A bound for all bridges and all fixed levels holds for the level m. -/
theorem inside_mono (hm : OuterLevel a n m) (hΦ : Measurable Φ) (hn : Inner n Φ) (hΨ : Measurable Ψ)
    (hn' : Inner n Ψ) (h : ∀ m₀ x : ℝ, 0 ≤ m₀ → ∫⁻ h, Φ (m₀, bridge n x h) ∂gaussLaw ≤
      ∫⁻ h, Ψ (m₀, bridge n x h) ∂gaussLaw) :
    ∫⁻ g, Φ (m g, stepsFrom a g) ∂gaussLaw ≤ ∫⁻ g, Ψ (m g, stepsFrom a g) ∂gaussLaw := by
  rw [inside_mean hm hΦ hn, inside_mean hm hΨ hn']
  exact lintegral_mono fun g => h _ _ (hm.nonneg g)

/-! ### The functions of the inside -/

/-- The error, as a function of the level and of the inside. -/
def errFun (n : ℕ) (p : ℝ × (ℕ → ℝ)) : ℝ≥0∞ := ENNReal.ofReal (lossErr p.1 n p.2)

/-- The paths that pass the level. -/
def liveFun (n : ℕ) : ℝ × (ℕ → ℝ) → ℝ≥0∞ := {p : ℝ × (ℕ → ℝ) | Live p.1 p.2 n}.indicator 1

/-- The loss over the level. -/
def lossFun (n : ℕ) (p : ℝ × (ℕ → ℝ)) : ℝ≥0∞ := ENNReal.ofReal (loss 0 p.1 p.2 n)

theorem errFun_measurable (n : ℕ) : Measurable (errFun n) := (lossErr_measurable n).ennreal_ofReal

theorem errFun_inner (n : ℕ) : Inner n (errFun n) := fun m s s' h => by
  simp only [errFun]; rw [lossErr_congr m h]

theorem liveFun_measurable (n : ℕ) : Measurable (liveFun n) :=
  measurable_one.indicator (live_measurable n)

theorem ind_inner {A : Set (ℝ × (ℕ → ℝ))} {n : ℕ} (hΦ : Inner n Φ)
    (h : ∀ (m : ℝ) (s s' : ℕ → ℝ), (∀ l < n, s l = s' l) → ((m, s) ∈ A ↔ (m, s') ∈ A)) :
    Inner n (A.indicator Φ) := fun m s s' h1 => by
  by_cases h2 : (m, s) ∈ A
  · rw [indicator_of_mem h2, indicator_of_mem ((h m s s' h1).mp h2), hΦ m s s' h1]
  · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 ((h m s s' h1).mpr h3)]

theorem liveFun_inner (n : ℕ) : Inner n (liveFun n) :=
  ind_inner (fun _ _ _ _ => rfl) fun _ _ _ h => live_congr h

theorem lossFun_measurable (n : ℕ) : Measurable (lossFun n) := (loss_measurable 0 n).ennreal_ofReal

theorem lossFun_inner (n : ℕ) : Inner n (lossFun n) := fun m s s' h => by
  simp only [lossFun]; rw [loss_congr 0 m h]

theorem live_lint (m x : ℝ) (n : ℕ) : ∫⁻ h, liveFun n (m, bridge n x h) ∂gaussLaw =
    ENNReal.ofReal (gaussLaw.real {g | Live m (bridge n x g) n}) := by
  rw [ofReal_measureReal]
  exact lintegral_indicator_one (liveSet_measurable m x n)

theorem err_lint (hn : 0 < n) (m x : ℝ) : ∫⁻ h, errFun n (m, bridge n x h) ∂gaussLaw =
    ENNReal.ofReal (∫ g, passErr m x n g ∂gaussLaw + ∫ g, lastErr m x n g ∂gaussLaw) := by
  have i : Integrable (fun g => passErr m x n g + lastErr m x n g) gaussLaw :=
    (passErr_integrable m x n).add (lastErr_integrable m x n)
  rw [← integral_add (passErr_integrable m x n) (lastErr_integrable m x n),
    ofReal_integral_eq_lintegral_ofReal i
      (ae_of_all _ fun g => add_nonneg (passErr_nonneg _ _ _ _) (lastErr_nonneg _ _ _ _))]
  refine lintegral_congr fun g => ?_
  simp only [errFun]
  rw [lossErr_bridge hn]

theorem loss_lint (m x : ℝ) (n : ℕ) : ∫⁻ h, lossFun n (m, bridge n x h) ∂gaussLaw =
    ENNReal.ofReal (∫ g, loss 0 m (bridge n x g) n ∂gaussLaw) :=
  (ofReal_integral_eq_lintegral_ofReal (loss_integrable 0 n m x)
    (ae_of_all _ fun _ => loss_nonneg _ _ _ _)).symm

theorem combine_lint {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hΦ : Measurable Φ) (m x : ℝ) (n : ℕ)
    {I J : ℝ} (hJ : 0 ≤ J) (hI : 0 ≤ I)
    (h1 : ∫⁻ h, Φ (m, bridge n x h) ∂gaussLaw = ENNReal.ofReal I)
    (h2 : ∫⁻ h, Ψ (m, bridge n x h) ∂gaussLaw = ENNReal.ofReal J) (hΨ : Measurable Ψ) :
    ∫⁻ h, (ENNReal.ofReal c * Φ (m, bridge n x h) + ENNReal.ofReal d * Ψ (m, bridge n x h))
      ∂gaussLaw = ENNReal.ofReal (c*I + d*J) := by
  have hj : Measurable fun h : ℕ → ℝ => (m, bridge n x h) :=
    measurable_const.prodMk (bridge_measurable n x)
  have m1 : Measurable fun h => Φ (m, bridge n x h) := hΦ.comp hj
  have m2 : Measurable fun h => Ψ (m, bridge n x h) := hΨ.comp hj
  rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2,
    h1, h2, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul hd]

theorem combine_inner (hΦ : Inner n Φ) (hΨ : Inner n Ψ) (c d : ℝ≥0∞) :
    Inner n fun p => c * Φ p + d * Ψ p := fun m s s' h => by
  dsimp only
  rw [hΦ m s s' h, hΨ m s s' h]

theorem combine_split (hm : OuterLevel a n m) (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (c d : ℝ≥0∞) :
    ∫⁻ g, (c * Φ (m g, stepsFrom a g) + d * Ψ (m g, stepsFrom a g)) ∂gaussLaw =
      c * ∫⁻ g, Φ (m g, stepsFrom a g) ∂gaussLaw + d * ∫⁻ g, Ψ (m g, stepsFrom a g) ∂gaussLaw := by
  have m1 : Measurable fun g => Φ (m g, stepsFrom a g) := hΦ.comp (level_joint hm)
  have m2 : Measurable fun g => Ψ (m g, stepsFrom a g) := hΨ.comp (level_joint hm)
  rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2]

theorem live_total (hm : OuterLevel a n m) : ∫⁻ g, liveFun n (m g, stepsFrom a g) ∂gaussLaw =
    ENNReal.ofReal (gaussLaw.real {g | Live (m g) (stepsFrom a g) n}) := by
  rw [ofReal_measureReal]
  exact lintegral_indicator_one ((live_measurable n).preimage (level_joint hm))

/-! ### Lemma 7 with the level m -/

/-- The mean of the loss. c is a bound for the mean error. -/
theorem level_mean : ∃ K : ℝ, 0 < K ∧ ∀ (a n : ℕ) (m : (ℕ → ℝ) → ℝ) (c : ℝ), 0 < n →
    OuterLevel a n m → 0 ≤ c → ∫⁻ g, errFun n (m g, stepsFrom a g) ∂gaussLaw ≤ ENNReal.ofReal c →
      |∫ g, loss 0 (m g) (stepsFrom a g) n ∂gaussLaw -
        gammaTwo * gaussLaw.real {g | Live (m g) (stepsFrom a g) n}| ≤ K * c := by
  obtain ⟨K, hK, h⟩ := pass_mean
  refine ⟨K+1, by linarith, fun a n m c hn hm hc hE => ?_⟩
  have hK1 : 0 ≤ K+1 := by linarith
  have hγ := gammaTwo_pos.le
  let P := gaussLaw.real {g | Live (m g) (stepsFrom a g) n}
  have hP : 0 ≤ P := measureReal_nonneg
  let X := ∫⁻ g, lossFun n (m g, stepsFrom a g) ∂gaussLaw
  -- the two bounds for a fixed level
  have h0 (m₀ x : ℝ) : 0 ≤ ∫ g, passErr m₀ x n g ∂gaussLaw :=
    integral_nonneg fun _ => passErr_nonneg _ _ _ _
  have h0' (m₀ x : ℝ) : 0 ≤ ∫ g, lastErr m₀ x n g ∂gaussLaw :=
    integral_nonneg fun _ => lastErr_nonneg _ _ _ _
  have hL (m₀ x : ℝ) : 0 ≤ ∫ g, loss 0 m₀ (bridge n x g) n ∂gaussLaw :=
    integral_nonneg fun _ => loss_nonneg _ _ _ _
  have hR : ENNReal.ofReal (K+1) * ∫⁻ g, errFun n (m g, stepsFrom a g) ∂gaussLaw ≤
      ENNReal.ofReal ((K+1)*c) := by
    rw [ENNReal.ofReal_mul hK1]; exact mul_le_mul_right hE _
  have u1 : X ≤ ENNReal.ofReal (gammaTwo*P + (K+1)*c) := by
    have h1 := inside_mono (Ψ := fun p => ENNReal.ofReal gammaTwo * liveFun n p +
      ENNReal.ofReal (K+1) * errFun n p) hm (lossFun_measurable n) (lossFun_inner n)
      (((liveFun_measurable n).const_mul _).add ((errFun_measurable n).const_mul _))
      (combine_inner (liveFun_inner n) (errFun_inner n) _ _) fun m₀ x hm₀ => by
        rw [combine_lint hγ hK1 (liveFun_measurable n) m₀ x n (add_nonneg (h0 _ _) (h0' _ _))
          measureReal_nonneg (live_lint m₀ x n) (err_lint hn m₀ x) (errFun_measurable n),
          loss_lint]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [(abs_le.mp (h n x m₀ hm₀)).2, h0 m₀ x, h0' m₀ x,
          mul_nonneg hK.le (h0' m₀ x)]
    refine h1.trans ?_
    rw [combine_split hm (liveFun_measurable n) (errFun_measurable n), live_total hm,
      ENNReal.ofReal_add (mul_nonneg hγ hP) (mul_nonneg hK1 hc), ENNReal.ofReal_mul hγ]
    exact add_le_add le_rfl hR
  have u2 : ENNReal.ofReal (gammaTwo*P) ≤ X + ENNReal.ofReal ((K+1)*c) := by
    have h1 := inside_mono (Φ := fun p => ENNReal.ofReal gammaTwo * liveFun n p +
      ENNReal.ofReal 0 * liveFun n p) (Ψ := fun p => ENNReal.ofReal 1 * lossFun n p +
      ENNReal.ofReal (K+1) * errFun n p) hm
      (((liveFun_measurable n).const_mul _).add ((liveFun_measurable n).const_mul _))
      (combine_inner (liveFun_inner n) (liveFun_inner n) _ _)
      (((lossFun_measurable n).const_mul _).add ((errFun_measurable n).const_mul _))
      (combine_inner (lossFun_inner n) (errFun_inner n) _ _) fun m₀ x hm₀ => by
        rw [combine_lint hγ le_rfl (liveFun_measurable n) m₀ x n measureReal_nonneg
          measureReal_nonneg (live_lint m₀ x n) (live_lint m₀ x n) (liveFun_measurable n),
          combine_lint zero_le_one hK1 (lossFun_measurable n) m₀ x n
            (add_nonneg (h0 _ _) (h0' _ _)) (hL _ _) (loss_lint m₀ x n) (err_lint hn m₀ x)
            (errFun_measurable n)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [(abs_le.mp (h n x m₀ hm₀)).1, h0 m₀ x, h0' m₀ x,
          mul_nonneg hK.le (h0' m₀ x)]
    rw [combine_split hm (liveFun_measurable n) (liveFun_measurable n),
      combine_split hm (lossFun_measurable n) (errFun_measurable n), live_total hm,
      ENNReal.ofReal_zero, zero_mul, add_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul hγ] at h1
    exact h1.trans (add_le_add le_rfl hR)
  have hI : ∫ g, loss 0 (m g) (stepsFrom a g) n ∂gaussLaw = X.toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => loss_nonneg _ _ _ _)
      ((loss_measurable 0 n).comp (level_joint hm)).aestronglyMeasurable
  have hX : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top u1
  have v1 := ENNReal.toReal_le_of_le_ofReal (by positivity) u1
  have v2 : gammaTwo*P ≤ X.toReal + (K+1)*c := by
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX, ENNReal.ofReal_ne_top⟩) u2
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hX ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h2
  rw [hI, abs_sub_le_iff]
  constructor <;> linarith

/-- The paths that pass the level although the even times stay low. -/
theorem level_firm : ∃ K : ℝ, 0 < K ∧ ∀ (a n : ℕ) (m : (ℕ → ℝ) → ℝ) (b : ℝ), 0 < n →
    OuterLevel a n m → 0 ≤ b → gaussLaw {g | Live (m g) (stepsFrom a g) n ∧
      topPar 0 (m g) (stepsFrom a g) n ≤ m g + b} ≤
        ENNReal.ofReal (K*(1+b)) * ∫⁻ g, errFun n (m g, stepsFrom a g) ∂gaussLaw := by
  obtain ⟨K, hK, h⟩ := pass_firm
  refine ⟨K, hK, fun a n m b hn hm hb => ?_⟩
  let A : Set (ℝ × (ℕ → ℝ)) := {p | Live p.1 p.2 n ∧ topPar 0 p.1 p.2 n ≤ p.1 + b}
  have hA : MeasurableSet A := (live_measurable n).inter
    (measurableSet_le (fold_measurable _) (measurable_fst.add_const b))
  have hin : Inner n (A.indicator (1 : ℝ × (ℕ → ℝ) → ℝ≥0∞)) :=
    ind_inner (fun _ _ _ _ => rfl) fun m₀ s s' h1 =>
      and_congr (live_congr h1) (by dsimp only; rw [topPar_congr 0 m₀ h1])
  have h1 := inside_mono (Ψ := fun p => ENNReal.ofReal (K*(1+b)) * errFun n p) hm
    (measurable_one.indicator hA) hin ((errFun_measurable n).const_mul _)
    (fun m₀ s s' h1 => by dsimp only; rw [errFun_inner n m₀ s s' h1]) fun m₀ x hm₀ => by
      have m1 : Measurable fun h : ℕ → ℝ => (m₀, bridge n x h) :=
        measurable_const.prodMk (bridge_measurable n x)
      have m2 : Measurable fun h => errFun n (m₀, bridge n x h) := (errFun_measurable n).comp m1
      rw [lintegral_const_mul _ m2, err_lint hn, ← ENNReal.ofReal_mul (by positivity)]
      refine (lintegral_indicator_one (hA.preimage m1)).trans_le ?_
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((h n x m₀ b hm₀ hb).trans ?_)
      have h2 : 0 ≤ ∫ g, lastErr m₀ x n g ∂gaussLaw :=
        integral_nonneg fun _ => lastErr_nonneg _ _ _ _
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have m3 : Measurable fun g => errFun n (m g, stepsFrom a g) :=
    (errFun_measurable n).comp (level_joint hm)
  rw [lintegral_const_mul _ m3] at h1
  refine le_trans (le_of_eq ?_) h1
  exact (lintegral_indicator_one (hA.preimage (level_joint hm))).symm

/-- The large losses, if the first passage is before the end. -/
theorem level_steep : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (a n : ℕ) (m : (ℕ → ℝ) → ℝ), 0 < n → OuterLevel a n m →
      ∫⁻ g, {p : ℝ × (ℕ → ℝ) | T < loss 0 p.1 p.2 n ∧ Live p.1 p.2 n ∧
        firstUp p.1 p.2 < n}.indicator (lossFun n) (m g, stepsFrom a g) ∂gaussLaw ≤
          ENNReal.ofReal (ε * gaussLaw.real {g | Live (m g) (stepsFrom a g) n}) +
            ENNReal.ofReal K * ∫⁻ g, errFun n (m g, stepsFrom a g) ∂gaussLaw := by
  intro ε hε
  obtain ⟨T, hT, h⟩ := pass_tail ε hε
  obtain ⟨K, hK, h'⟩ := pass_steep
  refine ⟨T, hT, K, hK, fun a n m hn hm => ?_⟩
  let A : Set (ℝ × (ℕ → ℝ)) := {p | T < loss 0 p.1 p.2 n ∧ Live p.1 p.2 n ∧ firstUp p.1 p.2 < n}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const (loss_measurable 0 n)).inter
    ((live_measurable n).inter (measurableSet_lt firstUp_measurable measurable_const))
  have hin : Inner n (A.indicator (lossFun n)) :=
    ind_inner (lossFun_inner n) fun m₀ s s' h1 => by
      simp only [A, mem_ofPred_eq]
      rw [loss_congr 0 m₀ h1, ← live_congr h1]
      refine and_congr_right fun _ => and_congr_right fun h2 => ?_
      rw [first_congr h1 h2]
  have h1 := inside_mono (Ψ := fun p => ENNReal.ofReal ε * liveFun n p +
    ENNReal.ofReal K * errFun n p) hm ((lossFun_measurable n).indicator hA) hin
    (((liveFun_measurable n).const_mul _).add ((errFun_measurable n).const_mul _))
    (combine_inner (liveFun_inner n) (errFun_inner n) _ _) fun m₀ x hm₀ => by
      have h0 : 0 ≤ ∫ g, passErr m₀ x n g ∂gaussLaw :=
        integral_nonneg fun _ => passErr_nonneg _ _ _ _
      have h0' : 0 ≤ ∫ g, lastErr m₀ x n g ∂gaussLaw :=
        integral_nonneg fun _ => lastErr_nonneg _ _ _ _
      rw [combine_lint hε.le hK.le (liveFun_measurable n) m₀ x n (add_nonneg h0 h0')
        measureReal_nonneg (live_lint m₀ x n) (err_lint hn m₀ x) (errFun_measurable n)]
      let f (g : ℕ → ℝ) : ℝ := loss 0 m₀ (bridge n x g) n
      let y (g : ℕ → ℝ) : ℝ := |x - psum (bridge n x g) (firstUp m₀ (bridge n x g))|
      let k (g : ℕ → ℝ) : ℝ := ((n - firstUp m₀ (bridge n x g) : ℕ) : ℝ)
      let A₁ : Set (ℕ → ℝ) := {g | T < f g ∧ Live m₀ (bridge n x g) n ∧
        firstUp m₀ (bridge n x g) < n ∧ y g ≤ k g}
      let A₂ : Set (ℕ → ℝ) := {g | Live m₀ (bridge n x g) n ∧
        firstUp m₀ (bridge n x g) < n ∧ k g < y g}
      have mA₁ : MeasurableSet A₁ := (measurableSet_lt measurable_const (loss_path 0 n m₀ x)).inter
        ((liveSet_measurable m₀ x n).inter ((before_end m₀ x n).inter
          (measurableSet_le (rest_path m₀ x n) (left_path m₀ x n))))
      have mA₂ : MeasurableSet A₂ := (liveSet_measurable m₀ x n).inter ((before_end m₀ x n).inter
        (measurableSet_lt (left_path m₀ x n) (rest_path m₀ x n)))
      have i1 : Integrable (A₁.indicator f) gaussLaw := (loss_integrable 0 n m₀ x).indicator mA₁
      have i2 : Integrable (A₂.indicator f) gaussLaw := (loss_integrable 0 n m₀ x).indicator mA₂
      have hf (g : ℕ → ℝ) : 0 ≤ f g := loss_nonneg _ _ _ _
      have n1 (g : ℕ → ℝ) : 0 ≤ A₁.indicator f g := indicator_nonneg (fun _ _ => hf _) g
      have n2 (g : ℕ → ℝ) : 0 ≤ A₂.indicator f g := indicator_nonneg (fun _ _ => hf _) g
      have h2 (g : ℕ → ℝ) : A.indicator (lossFun n) (m₀, bridge n x g) ≤
          ENNReal.ofReal (A₁.indicator f g + A₂.indicator f g) := by
        by_cases h3 : (m₀, bridge n x g) ∈ A
        swap
        · rw [indicator_of_notMem h3]; exact bot_le
        rw [indicator_of_mem h3]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt (y g) (k g) with h4 | h4
        · have h5 : g ∈ A₁ := ⟨h3.1, h3.2.1, h3.2.2, h4⟩
          rw [indicator_of_mem h5]
          linarith [n2 g, show loss 0 (m₀, bridge n x g).1 (m₀, bridge n x g).2 n = f g from rfl]
        · have h5 : g ∈ A₂ := ⟨h3.2.1, h3.2.2, h4⟩
          rw [indicator_of_mem h5]
          linarith [n1 g, show loss 0 (m₀, bridge n x g).1 (m₀, bridge n x g).2 n = f g from rfl]
      refine (lintegral_mono h2).trans ?_
      have i3 : Integrable (fun g => A₁.indicator f g + A₂.indicator f g) gaussLaw := i1.add i2
      rw [← ofReal_integral_eq_lintegral_ofReal i3
        (ae_of_all _ fun g => add_nonneg (n1 g) (n2 g)), integral_add i1 i2]
      refine ENNReal.ofReal_le_ofReal (add_le_add (h n x m₀ hm₀) ((h' n x m₀ hm₀).trans ?_))
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_right h0')) hK.le
      refine integral_mono_of_nonneg (ae_of_all _ fun g => ?_) (passErr_integrable m₀ x n)
        (ae_of_all _ fun g => ?_)
      · exact indicator_nonneg (fun g _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) g
      · by_cases hg : g ∈ A₂
        · refine (indicator_of_mem hg _).trans_le ?_
          have h1 : 1 ≤ n - firstUp m₀ (bridge n x g) := by have := hg.2.1; omega
          rw [passErr_live hg.1, gapErr, add_div, div_div,
            Real.mul_self_sqrt (Nat.cast_nonneg _), max_eq_left h1]
          exact le_add_of_nonneg_left (by positivity)
        · refine (indicator_of_notMem hg _).trans_le (passErr_nonneg _ _ _ _)
  rw [combine_split hm (liveFun_measurable n) (errFun_measurable n), live_total hm,
    ← ENNReal.ofReal_mul hε.le] at h1
  exact h1

end OracleCount.PhiFinite

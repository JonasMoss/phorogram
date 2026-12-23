module

public import PhiFinite.LossEnd
public import PhiFinite.LossFirm
public import PhiFinite.LossPass
import Mathlib.Tactic

/-! # The loss over a threshold

Lemma 7 of `oracle/notes/phi-law-finite.md`, and (4.4) after the first passage. The path after the
first passage is a new bridge (`pass_fresh`) with the floor below 0, so the facts on the loss of a
bridge hold for almost every path that passes. For a first passage at the end see `loss_last`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

variable {m x : ℝ} {n : ℕ} {g : ℕ → ℝ}

theorem at_const (m x : ℝ) : Measurable fun g : ℕ → ℝ => ((m, x), g) :=
  measurable_const.prodMk measurable_id

theorem loss_integrable (r n : ℕ) (m x : ℝ) :
    Integrable (fun g => loss r m (bridge n x g) n) gaussLaw :=
  (loss_memLp r n m x).integrable one_le_two

theorem loss_path (r n : ℕ) (m x : ℝ) : Measurable fun g => loss r m (bridge n x g) n :=
  (loss_meas r m n).comp (bridge_measurable n x)

theorem live_real (m x : ℝ) (n : ℕ) : gaussLaw.real {g | Live m (bridge n x g) n} =
    gaussLaw.real (liveSet m x n) := rfl

/-- The error on a path that passes the threshold. -/
theorem passErr_live (hg : g ∈ liveSet m x n) : passErr m x n g =
    gapErr (n - firstUp m (bridge n x g)) (x - psum (bridge n x g) (firstUp m (bridge n x g))) :=
  ite_eq_left hg

theorem lastErr_nonneg (m x : ℝ) (n : ℕ) (g : ℕ → ℝ) : 0 ≤ lastErr m x n g := by
  unfold lastErr
  dsimp only
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    have h4 := (first_iff.mp ⟨h2, h3⟩).2.1
    rw [bridge_end h1.pos] at h4
    linarith
  · exact le_rfl

/-- The mean of the loss over the path after the first passage. -/
theorem pass_point : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x m : ℝ), 0 ≤ m → ∀ g ∈ liveSet m x n,
    |∫ h, loss 0 m (bridge n x (renew m x n g h)) n ∂gaussLaw - gammaTwo| ≤
      K * passErr m x n g + lastErr m x n g := by
  obtain ⟨K, hK, h⟩ := loss_mean
  refine ⟨K + gammaTwo, by linarith [gammaTwo_pos], fun n x m hm g hg => ?_⟩
  have h1 := first_iff.mp ⟨hg, rfl⟩
  have h2 := lastErr_nonneg m x n g
  have hγ := gammaTwo_pos
  have h3 := passErr_nonneg m x n g
  rcases h1.1.eq_or_lt with h4 | h4
  · have hn : 0 < n := h4 ▸ (firstUp_spec hm hg).1
    have h5 (h' : ℕ → ℝ) : loss 0 m (bridge n x (renew m x n g h')) n = lastErr m x n g := by
      obtain ⟨h6, h7⟩ := renew_first hg h'
      rw [loss_last hm h6 (h7.trans h4), bridge_end hn]
      unfold lastErr
      dsimp only
      by_cases h8 : Odd n
      · rw [ite_eq_left h8, ite_eq_left ⟨h8, hg, h4⟩]
      · rw [ite_eq_right h8, ite_eq_right fun h9 => h8 h9.1]
    simp only [h5, integral_const, probReal_univ, one_smul]
    have h6 : 1 ≤ passErr m x n g := by
      rw [passErr_live hg, h4, bridge_end hn, sub_self, Nat.sub_self]
      simp [gapErr]
    rw [abs_le]
    constructor <;> nlinarith
  · have h5 := h (n - firstUp m (bridge n x g)) (firstUp m (bridge n x g) % 2)
      (x - psum (bridge n x g) (firstUp m (bridge n x g)))
      (m - psum (bridge n x g) (firstUp m (bridge n x g))) (by omega) (Nat.mod_lt _ two_pos)
      (by linarith [h1.2.1])
    have h6 (h' : ℕ → ℝ) := renew_loss hg h'
    dsimp only at h6
    simp only [h6]
    rw [← passErr_live hg] at h5
    refine h5.trans ?_
    nlinarith

theorem renew_integrable (hg : g ∈ liveSet m x n) :
    Integrable (fun h => loss 0 m (bridge n x (renew m x n g h)) n) gaussLaw := by
  have h6 (h' : ℕ → ℝ) := renew_loss hg h'
  dsimp only at h6
  simp only [h6]
  exact loss_integrable _ _ _ _

theorem renew_lint (hg : g ∈ liveSet m x n) :
    ∫⁻ h, ENNReal.ofReal (loss 0 m (bridge n x (renew m x n g h)) n) ∂gaussLaw =
      ENNReal.ofReal (∫ h, loss 0 m (bridge n x (renew m x n g h)) n ∂gaussLaw) :=
  (ofReal_integral_eq_lintegral_ofReal (renew_integrable hg)
    (ae_of_all _ fun _ => loss_nonneg _ _ _ _)).symm

theorem live_const (m x : ℝ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ _g in liveSet m x n, ENNReal.ofReal c ∂gaussLaw =
      ENNReal.ofReal (c * gaussLaw.real {g | Live m (bridge n x g) n}) := by
  rw [setLIntegral_const, live_real, ENNReal.ofReal_mul hc, ofReal_measureReal]

/-- **Lemma 7.** The loss over a threshold is γ₂ times the probability to pass it. -/
theorem pass_mean : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x m : ℝ), 0 ≤ m →
    |∫ g, loss 0 m (bridge n x g) n ∂gaussLaw -
        gammaTwo * gaussLaw.real {g | Live m (bridge n x g) n}| ≤
      K * ∫ g, passErr m x n g ∂gaussLaw + ∫ g, lastErr m x n g ∂gaussLaw := by
  obtain ⟨K, hK, h⟩ := pass_point
  refine ⟨K, hK, fun n x m hm => ?_⟩
  have i1 := (passErr_integrable m x n).const_mul K
  have i2 := lastErr_integrable m x n
  let E (g : ℕ → ℝ) : ℝ := K * passErr m x n g + lastErr m x n g
  have hE0 (g : ℕ → ℝ) : 0 ≤ E g :=
    add_nonneg (mul_nonneg hK.le (passErr_nonneg _ _ _ _)) (lastErr_nonneg _ _ _ _)
  have hE : ∫ g, E g ∂gaussLaw =
      K * ∫ g, passErr m x n g ∂gaussLaw + ∫ g, lastErr m x n g ∂gaussLaw := by
    simp only [E]
    rw [integral_add i1 i2, integral_const_mul]
  have mE : Measurable fun g => ENNReal.ofReal (E g) :=
    ((((passErr_measurable n).comp (at_const m x)).const_mul K).add
      ((lastErr_measurable n).comp (at_const m x))).ennreal_ofReal
  have hEi : ∫⁻ g in liveSet m x n, ENNReal.ofReal (E g) ∂gaussLaw ≤
      ENNReal.ofReal (∫ g, E g ∂gaussLaw) := by
    have iE : Integrable E gaussLaw := i1.add i2
    rw [ofReal_integral_eq_lintegral_ofReal iE (ae_of_all _ hE0)]
    exact setLIntegral_le_lintegral _ _
  have hE1 : 0 ≤ ∫ g, E g ∂gaussLaw := integral_nonneg hE0
  let M (g : ℕ → ℝ) : ℝ := ∫ h, loss 0 m (bridge n x (renew m x n g h)) n ∂gaussLaw
  have hM0 (g : ℕ → ℝ) : 0 ≤ M g := integral_nonneg fun _ => loss_nonneg _ _ _ _
  have hγ := gammaTwo_pos.le
  have hI0 : 0 ≤ ∫ g, loss 0 m (bridge n x g) n ∂gaussLaw :=
    integral_nonneg fun _ => loss_nonneg _ _ _ _
  have hI : ENNReal.ofReal (∫ g, loss 0 m (bridge n x g) n ∂gaussLaw) =
      ∫⁻ g in liveSet m x n, ENNReal.ofReal (M g) ∂gaussLaw := by
    rw [ofReal_integral_eq_lintegral_ofReal (loss_integrable _ _ _ _)
      (ae_of_all _ fun _ => loss_nonneg _ _ _ _),
      pass_whole (loss_path 0 n m x).ennreal_ofReal m x n fun g hg => by
        rw [loss_dead hg, ENNReal.ofReal_zero]]
    exact setLIntegral_congr_fun (liveSet_measurable m x n) fun g hg => renew_lint hg
  have hL := liveSet_measurable m x n
  have hP : 0 ≤ gammaTwo * gaussLaw.real {g | Live m (bridge n x g) n} := by positivity
  rw [← hE, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← ENNReal.ofReal_le_ofReal_iff (by positivity), hI,
      ENNReal.ofReal_add hP hE1, ← live_const m x n hγ]
    refine le_trans ?_ (add_le_add le_rfl hEi)
    rw [← lintegral_add_left measurable_const]
    refine setLIntegral_mono' hL fun g hg => ?_
    rw [← ENNReal.ofReal_add hγ (hE0 g)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h n x m hm g hg)).2])
  · rw [sub_le_iff_le_add', ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_add hI0 hE1, hI, ← live_const m x n hγ]
    refine le_trans ?_ (add_le_add le_rfl hEi)
    rw [← lintegral_add_right _ mE]
    refine setLIntegral_mono' hL fun g hg => ?_
    rw [← ENNReal.ofReal_add (hM0 g) (hE0 g)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h n x m hm g hg)).1])

/-- **Lemma 7, the windows that are not firm.** The even times stay below m + a. -/
theorem pass_firm : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x m a : ℝ), 0 ≤ m → 0 ≤ a →
    gaussLaw.real {g | Live m (bridge n x g) n ∧ topPar 0 m (bridge n x g) n ≤ m + a} ≤
      K * (1 + a) * ∫ g, passErr m x n g ∂gaussLaw := by
  obtain ⟨K, hK, h⟩ := bridge_firm
  have hK0 : 0 < K := by linarith
  refine ⟨K, hK0, fun n x m a hm ha => ?_⟩
  let B : Set (ℕ → ℝ) := {g | topPar 0 m (bridge n x g) n ≤ m + a}
  have hB : MeasurableSet B := measurableSet_le
    (((topPar_measurable 0 m n).comp (bridge_measurable n x)) :
      Measurable fun g => topPar 0 m (bridge n x g) n) measurable_const
  have h0 : 0 ≤ ∫ g, passErr m x n g ∂gaussLaw := integral_nonneg fun _ => passErr_nonneg _ _ _ _
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have e1 : {g | Live m (bridge n x g) n ∧ topPar 0 m (bridge n x g) n ≤ m + a} =
      B ∩ liveSet m x n := by
    ext g; exact and_comm
  rw [e1, ← Measure.restrict_apply hB, ← lintegral_indicator_one hB,
    pass_fresh (measurable_one.indicator hB)]
  have h1 : ∀ g ∈ liveSet m x n, ∫⁻ h, B.indicator 1 (renew m x n g h) ∂gaussLaw ≤
      ENNReal.ofReal (K*(1+a)*passErr m x n g) := fun g hg => by
    have h2 := first_iff.mp ⟨hg, rfl⟩
    rw [passErr_live hg]
    refine le_trans (lintegral_mono fun h' => ?_) (h (n - firstUp m (bridge n x g))
      (firstUp m (bridge n x g) % 2) (x - psum (bridge n x g) (firstUp m (bridge n x g))) a
      (Nat.mod_lt _ two_pos) ha)
    by_cases h3 : renew m x n g h' ∈ B
    swap
    · rw [indicator_of_notMem h3]; exact bot_le
    refine le_of_eq_of_le ?_ (indicator_of_mem (s := lowSet _ _ a) (f := 1) ?_).ge
    · rw [indicator_of_mem h3]; rfl
    · intro j hj hj2
      have h4 := le_topPar (m := m) (s := bridge n x (renew m x n g h'))
        (show firstUp m (bridge n x g) + j ≤ n by omega)
        (show (firstUp m (bridge n x g) + j) % 2 = 0 by omega)
      have h5 := bridge_bend h2.1 x g h' hj
      rw [← renew] at h5
      rw [h5] at h4
      have h6 : topPar 0 m (bridge n x (renew m x n g h')) n ≤ m + a := h3
      linarith [h2.2.1]
  refine (setLIntegral_mono' (liveSet_measurable m x n) h1).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((passErr_integrable m x n).const_mul _)
    (ae_of_all _ fun g => mul_nonneg (by positivity) (passErr_nonneg _ _ _ _)),
    integral_const_mul]

/-- A bound for the mean of a function that is not negative and is zero without a passage. -/
theorem pass_bound {f u : (ℕ → ℝ) → ℝ} (hf : Measurable f) (h0 : ∀ g, 0 ≤ f g) (m x : ℝ) (n : ℕ)
    (h1 : ∀ g, g ∉ liveSet m x n → f g = 0) {c : ℝ} (hc : 0 ≤ c)
    (h2 : ∀ g ∈ liveSet m x n,
      ∫⁻ h, ENNReal.ofReal (f (renew m x n g h)) ∂gaussLaw ≤ ENNReal.ofReal (u g))
    (h3 : ∫⁻ g in liveSet m x n, ENNReal.ofReal (u g) ∂gaussLaw ≤ ENNReal.ofReal c) :
    ∫ g, f g ∂gaussLaw ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  rw [pass_whole hf.ennreal_ofReal m x n fun g hg => by rw [h1 g hg, ENNReal.ofReal_zero]]
  exact (setLIntegral_mono' (liveSet_measurable m x n) h2).trans h3

theorem time_path (m x : ℝ) (n : ℕ) : Measurable fun g => firstUp m (bridge n x g) :=
  (time_joint n).comp (at_const m x)

theorem rest_path (m x : ℝ) (n : ℕ) :
    Measurable fun g => |x - psum (bridge n x g) (firstUp m (bridge n x g))| :=
  continuous_abs.measurable.comp
    (at_time (fun k => (rest_joint n k).comp (at_const m x)) (time_path m x n))

theorem left_path (m x : ℝ) (n : ℕ) :
    Measurable fun g => ((n - firstUp m (bridge n x g) : ℕ) : ℝ) :=
  (measurable_from_top (f := fun k : ℕ => ((n-k : ℕ):ℝ))).comp (time_path m x n)

theorem before_end (m x : ℝ) (n : ℕ) : MeasurableSet {g | firstUp m (bridge n x g) < n} :=
  measurableSet_lt (time_path m x n) measurable_const

/-- **(4.4) after the first passage.** The tail of the loss on the paths with a moderate drift after
the first passage. The factor is the probability to pass the threshold. -/
theorem pass_tail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ (n : ℕ) (x m : ℝ), 0 ≤ m →
    ∫ g, {g | T < loss 0 m (bridge n x g) n ∧ Live m (bridge n x g) n ∧
        firstUp m (bridge n x g) < n ∧
        |x - psum (bridge n x g) (firstUp m (bridge n x g))| ≤
          ((n - firstUp m (bridge n x g) : ℕ) : ℝ)}.indicator
      (fun g => loss 0 m (bridge n x g) n) g ∂gaussLaw ≤
        ε * gaussLaw.real {g | Live m (bridge n x g) n} := by
  intro ε hε
  obtain ⟨T, hT, h⟩ := loss_tail ε hε
  refine ⟨T, hT, fun n x m _ => ?_⟩
  set E : Set (ℕ → ℝ) := {g | T < loss 0 m (bridge n x g) n ∧ Live m (bridge n x g) n ∧
        firstUp m (bridge n x g) < n ∧
        |x - psum (bridge n x g) (firstUp m (bridge n x g))| ≤
          ((n - firstUp m (bridge n x g) : ℕ) : ℝ)} with hEd
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const (loss_path 0 n m x)).inter ((liveSet_measurable m x n).inter
      ((before_end m x n).inter (measurableSet_le (rest_path m x n) (left_path m x n))))
  refine pass_bound (u := fun _ => ε) ((loss_path 0 n m x).indicator hE)
    (fun g => indicator_nonneg (fun _ _ => loss_nonneg _ _ _ _) g) m x n
    (fun g hg => indicator_of_notMem (fun h1 : g ∈ E => hg h1.2.1) _) (by positivity)
    (fun g hg => ?_)
    (live_const m x n hε.le).le
  by_cases h1 : firstUp m (bridge n x g) < n ∧
      |x - psum (bridge n x g) (firstUp m (bridge n x g))| ≤
        ((n - firstUp m (bridge n x g) : ℕ) : ℝ)
  swap
  · refine (lintegral_congr fun h' => ?_).trans_le (lintegral_zero.trans_le bot_le)
    rw [indicator_of_notMem, ENNReal.ofReal_zero]
    intro h2
    refine h1 ?_
    have h3 := h2.2.2
    rwa [(renew_first hg h').2, renew_psum hg h'] at h3
  set τ := firstUp m (bridge n x g) with hτ
  set S := psum (bridge n x g) τ with hS
  let D : Set (ℕ → ℝ) := {h | T < loss (τ%2) (m - S) (bridge (n-τ) (x - S) h) (n-τ)}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (loss_path _ _ _ _)
  have h2 (h' : ℕ → ℝ) : E.indicator (fun g => loss 0 m (bridge n x g) n) (renew m x n g h') =
      D.indicator (fun h => loss (τ%2) (m - S) (bridge (n-τ) (x - S) h) (n-τ)) h' := by
    have h3 := renew_loss hg h'
    dsimp only at h3
    rw [← hτ, ← hS] at h3
    by_cases h4 : h' ∈ D
    · have h5 : renew m x n g h' ∈ E := by
        refine ⟨?_, (renew_first hg h').1, ?_⟩
        · rw [h3]; exact h4
        · rw [(renew_first hg h').2, renew_psum hg h']; exact h1
      rw [indicator_of_mem h5, indicator_of_mem h4, h3]
    · have h5 : renew m x n g h' ∉ E := fun h6 => h4 (by
        have h7 := h6.1
        rw [h3] at h7; exact h7)
      rw [indicator_of_notMem h5, indicator_of_notMem h4]
  simp only [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal ((loss_integrable _ _ _ _).indicator hD)
    (ae_of_all _ fun g => indicator_nonneg (fun _ _ => loss_nonneg _ _ _ _) g)]
  exact ENNReal.ofReal_le_ofReal
    (h (n-τ) (τ%2) (x - S) (m - S) (by omega) (Nat.mod_lt _ two_pos) h1.2)

/-- The first moment of the loss of a bridge. -/
theorem loss_first : ∃ K : ℝ, 0 < K ∧ ∀ (n r : ℕ) (x m : ℝ), 1 ≤ n → r < 2 →
    ∫ g, loss r m (bridge n x g) n ∂gaussLaw ≤ K * (1 + |x| / n) := by
  obtain ⟨K, hK, h⟩ := loss_sq
  refine ⟨1 + K, by linarith, fun n r x m hn hr => ?_⟩
  let c := 1 + |x|/n
  have hc : 0 < c := by positivity
  have i1 := (loss_memLp r n m x).integrable_sq.div_const c
  have h1 := integral_mono (loss_integrable r n m x) ((integrable_const c).add i1) fun g => by
    have h2 := loss_nonneg r m (bridge n x g) n
    simp only [Pi.add_apply]
    rw [← sub_le_iff_le_add', le_div_iff₀ hc]
    nlinarith [sq_nonneg (loss r m (bridge n x g) n - c)]
  refine h1.trans ?_
  refine (integral_add (integrable_const c) i1).trans_le ?_
  rw [integral_div]
  simp only [integral_const, probReal_univ, one_smul]
  have h3 := h n r x m hn hr
  have h4 : (∫ g, (loss r m (bridge n x g) n)^2 ∂gaussLaw)/c ≤ K*c := by
    rw [div_le_iff₀ hc]; linarith
  linarith

/-- The loss on the paths with a steep drift after the first passage at the time τ < n. The other
case τ = n is in `loss_last`. -/
theorem pass_steep : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x m : ℝ), 0 ≤ m →
    let E : Set (ℕ → ℝ) := {g | Live m (bridge n x g) n ∧ firstUp m (bridge n x g) < n ∧
      ((n - firstUp m (bridge n x g) : ℕ) : ℝ) <
        |x - psum (bridge n x g) (firstUp m (bridge n x g))|}
    ∫ g, E.indicator (fun g => loss 0 m (bridge n x g) n) g ∂gaussLaw ≤
      K * ∫ g, E.indicator (fun g => |x - psum (bridge n x g) (firstUp m (bridge n x g))| /
        ((n - firstUp m (bridge n x g) : ℕ) : ℝ)) g ∂gaussLaw := by
  obtain ⟨K, hK, h⟩ := loss_first
  refine ⟨2*K, by positivity, fun n x m _ => ?_⟩
  intro E
  have hE : MeasurableSet E := (liveSet_measurable m x n).inter
    ((before_end m x n).inter (measurableSet_lt (left_path m x n) (rest_path m x n)))
  let q (g : ℕ → ℝ) : ℝ := |x - psum (bridge n x g) (firstUp m (bridge n x g))| /
        ((n - firstUp m (bridge n x g) : ℕ) : ℝ)
  have hq0 (g : ℕ → ℝ) : 0 ≤ E.indicator q g :=
    indicator_nonneg (fun g _ => by positivity) g
  have hq : Integrable (E.indicator q) gaussLaw := by
    refine (passErr_integrable m x n).mono'
      (((rest_path m x n).div (left_path m x n)).indicator hE).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (hq0 g)]
    by_cases hg : g ∈ E
    · have h1 : 1 ≤ n - firstUp m (bridge n x g) := by have := hg.2.1; omega
      rw [indicator_of_mem hg, passErr_live hg.1, gapErr, add_div, div_div,
        Real.mul_self_sqrt (Nat.cast_nonneg _), max_eq_left h1]
      exact le_add_of_nonneg_left (by positivity)
    · rw [indicator_of_notMem hg]; exact passErr_nonneg _ _ _ _
  refine pass_bound (u := fun g => 2*K*E.indicator q g) ((loss_path 0 n m x).indicator hE)
    (fun g => indicator_nonneg (fun _ _ => loss_nonneg _ _ _ _) g) m x n
    (fun g hg => indicator_of_notMem (fun h1 : g ∈ E => hg h1.1) _)
    (mul_nonneg (by positivity) (integral_nonneg hq0)) (fun g hg => ?_) ?_
  · by_cases h1 : g ∈ E
    swap
    · refine (lintegral_congr fun h' => ?_).trans_le (lintegral_zero.trans_le bot_le)
      rw [indicator_of_notMem, ENNReal.ofReal_zero]
      intro h2
      refine h1 ⟨hg, ?_⟩
      have h3 := h2.2
      rwa [(renew_first hg h').2, renew_psum hg h'] at h3
    · rw [indicator_of_mem h1]
      refine (lintegral_mono fun h' => ENNReal.ofReal_le_ofReal
        (indicator_le_self' (fun _ _ => loss_nonneg _ _ _ _) _)).trans ?_
      rw [renew_lint hg]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 (h' : ℕ → ℝ) := renew_loss hg h'
      dsimp only at h6
      simp only [h6]
      have h7 : 1 ≤ n - firstUp m (bridge n x g) := by have := h1.2.1; omega
      refine (h _ _ _ _ h7 (Nat.mod_lt _ two_pos)).trans ?_
      have h8 : 1 ≤ q g := by
        rw [one_le_div₀ (by exact_mod_cast h7)]; exact h1.2.2.le
      have h9 : K*(1 + q g) ≤ 2*K*q g := by nlinarith
      exact h9
  · refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal (hq.const_mul _)
      (ae_of_all _ fun g => mul_nonneg (by positivity) (hq0 g))]

end OracleCount.PhiFinite

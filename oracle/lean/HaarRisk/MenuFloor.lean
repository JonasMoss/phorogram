module
public import HaarRisk.ShiftFloor
public import HaarRisk.Reconstruction
public import HaarRisk.DictBase
import Mathlib.Tactic

/-! The floor for histograms pruned from a tree in a menu. The menu is fixed before the
sample is seen, or drawn independently of it. The tree and the pruning are chosen with
hindsight. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information GeneralPilot

variable {f : ℝ → ℝ} {η : ℝ}

private theorem loss_eq_bins {T : Tree} {l r : ℝ} (hv : T.Valid η l r) (g : ℝ → ℝ) {n : ℕ}
    (X : Fin n → ℝ) : T.loss g X l r = lossOf g X (T.bins l r) := by
  unfold Tree.loss lossOf
  induction T generalizing l r with
  | leaf => simp [Tree.fold,Tree.bins]
  | split t L R ih jh =>
    rw [Tree.fold,zero_add,Tree.bins,Finset.sum_union hv.bins_disjoint]
    rw [Tree.Valid] at hv
    rw [ih hv.2.2.2.2.1,jh hv.2.2.2.2.2]

/-- The fold over the leaves is the loss of the histogram on the bins of the tree. -/
theorem loss_ext_bins {T : Tree} (hv : T.Valid η 0 1) (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) :
    T.loss (ext f) X 0 1 = lossOf f X (T.bins 0 1) := by
  rw [loss_eq_bins hv]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hl,hw,hr⟩ := hv.bins_free.proper _ he
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hw.le]
  intro x hx
  simp only [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]

/-- One bound for all balanced menus. Off an event of probability at most
|menu|·exp(-κn^(1/3)), no tree in the menu does better than the floor, neither with a
pruned histogram nor with an arbitrary choice of coefficients. -/
theorem menu_uniform (hf : H1Density f) (hη : 0 < η) (hη' : η ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ 𝓜 : Finset Tree, (∀ T ∈ 𝓜, T.Valid η 0 1) →
      ∃ A : Set (Fin n → ℝ), MeasurableSet A ∧
        sampleLaw f n A ≤ ENNReal.ofReal (𝓜.card * Real.exp (-κ * widthScale n)) ∧
        ∀ X ∉ A, ∀ T ∈ 𝓜,
          (∀ U, Prunes U T → haarK * J f - ε ≤ widthScale n ^ 2 * lossOf f X (U.bins 0 1)) ∧
          ∀ keep, haarK * J f - ε ≤
            widthScale n ^ 2 * sqDist (T.reconstruct X keep 0 1) f := by
  have := hf.dens.prob
  obtain ⟨b,hb,hfloor⟩ := haar_floor hf hη (ε/2) (half_pos hε)
  have ha : 0 < 1/b := by positivity
  have hM : 0 ≤ b^5 := by positivity
  let c := bandConst η (1/b) b (b^5)
  have hc : 0 < c := by unfold c bandConst; positivity
  refine ⟨2*(ε/2)^2/c^2, by positivity, ?_⟩
  filter_upwards [hfloor, eventually_gt_atTop 0, scale_top.eventually (eventually_gt_atTop 0)]
    with n hfl hn hm 𝓜 hv
  set m := widthScale n
  have hmn : m^3 = n := scale_cube n
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (m*b) (by norm_num : (1:ℝ)<2)
  have hv' T (hT : T ∈ 𝓜) : (complete d 0 1 T).Valid η 0 1 := complete_valid (hv T hT) hη' d
  have hfine T (hT : T ∈ 𝓜) : (complete d 0 1 T).Fine m (1/b) 0 1 := by
    apply complete_fine (hv T hT) hm
    rw [sub_zero,mul_one,← mul_div_assoc,mul_one]
    exact (le_div_iff₀ hb).mpr hd.le
  let G (T : Tree) (X : Fin n → ℝ) := (complete d 0 1 T).score (ext f) m (1/b) b (b^5) X 0 1 / m
  have hG (T : Tree) : Measurable (G T) := (score_measurable _ _ _ _ _ _ _ _ _).div_const _
  have ht := family_tail (P := densLaw (ext f)) 𝓜 (G := G) (V := haarK * J f - ε/2) (v := ε/2)
    hc hm hmn (fun T _ => hG T)
    (fun T hT => ⟨b^5 * (m*(1-0)/(η*(1/b))) / m, fun X => by
      unfold G
      rw [abs_of_nonneg (div_nonneg (HaarRisk.score_nonneg hf.dens.cont (hv' T hT) hM) hm.le)]
      exact div_le_div_of_nonneg_right (score_upper (hv' T hT) hη hm ha hM) hm.le⟩)
    (fun T hT i X Y h => band_change (hv' T hT) hη hm ha hb hM hmn i h)
    (fun T hT => hfl _ (hv' T hT) (hfine T hT)) (half_pos hε).le
  rw [hf.law_ext] at ht
  refine ⟨_, Finset.measurableSet_biUnion _ fun T _ => measurableSet_le (hG T) measurable_const,
    ht, fun X hX T hT => ?_⟩
  have hGT : haarK * J f - ε ≤ G T X := by
    by_contra! h
    exact hX (mem_iUnion₂.mpr ⟨T,hT,show G T X ≤ haarK * J f - ε/2 - ε/2 by linarith⟩)
  have hscale {L : ℝ} (h : (complete d 0 1 T).score (ext f) m (1/b) b (b^5) X 0 1 ≤ n*L) :
      haarK * J f - ε ≤ m^2*L := by
    refine hGT.trans ?_
    unfold G
    rw [div_le_iff₀ hm, mul_right_comm, ← pow_succ, hmn]
    exact h
  constructor
  · intro U hU
    rw [← loss_ext_bins (hU.dict_valid (hv T hT))]
    exact hscale (score_le_loss hf.dens.cont (hv' T hT) (complete_prunes hU d 0 1))
  · intro keep
    rw [← ext_dist, ← contrastLoss_eq hf.dens.cont (hv T hT) hn X keep]
    exact hscale (score_le_contrasts hf.dens.cont (hv T hT) hη' hn keep d)

/-- Least squared error of a histogram pruned from a tree in the menu. -/
def bestPruned (f : ℝ → ℝ) (𝓜 : Finset Tree) {n : ℕ} (X : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (T ∈ 𝓜) (U : Tree) (_ : Prunes U T), ENNReal.ofReal (lossOf f X (U.bins 0 1))

/-- Least squared error when each coefficient of a tree in the menu is kept or dropped. -/
def bestKept (f : ℝ → ℝ) (𝓜 : Finset Tree) {n : ℕ} (X : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (T ∈ 𝓜) (keep : ℝ → ℝ → ℝ → Bool), ENNReal.ofReal (sqDist (T.reconstruct X keep 0 1) f)

private theorem exp_half {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(κ/2) * widthScale n))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp ?_)
  exact scale_top.const_mul_atTop_of_neg (by linarith)

private theorem menu_mean (hf : H1Density f) (hη : 0 < η) (hη' : η ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : ℕ → ℝ≥0∞, Tendsto p atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ 𝓜 : Finset Tree, (∀ T ∈ 𝓜, T.Valid η 0 1) → Real.log 𝓜.card ≤ δ * widthScale n →
      ENNReal.ofReal (haarK * J f - ε) * (1 - p n) ≤ ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
          ∫⁻ X, min (bestPruned f 𝓜 X) (bestKept f 𝓜 X) ∂sampleLaw f n := by
  obtain ⟨κ,hκ,h⟩ := menu_uniform hf hη hη' hε
  refine ⟨κ/2, half_pos hκ, _, exp_half hκ, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h hn 𝓜 hv hcard
  obtain ⟨A,hA,hp,hX⟩ := h 𝓜 hv
  have := hf.dens.prob
  rw [hf.law_ext] at this
  have hp' : sampleLaw f n A ≤ ENNReal.ofReal (Real.exp (-(κ/2) * widthScale n)) := by
    refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -(κ/2) * widthScale n = κ/2 * widthScale n + -κ * widthScale n by ring, Real.exp_add]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr hcard)
  have hs : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul_right (tsub_le_tsub_left hp' 1) _) (lower_integral hA fun X hXA => ?_)
  apply scale_le hs
  have H := hX X hXA
  rw [scale_sq] at H
  refine le_min ?_ ?_
  · exact le_iInf₂ fun T hT => le_iInf₂ fun U hU =>
      ENNReal.ofReal_le_ofReal ((div_le_iff₀' hs).mpr ((H T hT).1 U hU))
  · exact le_iInf₂ fun T hT => le_iInf fun keep =>
      ENNReal.ofReal_le_ofReal ((div_le_iff₀' hs).mpr ((H T hT).2 keep))

/-- **Deterministic menus.** The trees are finite, have child fractions at least η and may
depend on n. If log |menu| = o(n^(1/3)), then hindsight choice of the tree and of the pruning
does not beat the floor. The same holds for keeping an arbitrary set of coefficients. -/
theorem menu_floor (hf : H1Density f) (hη : 0 < η) (hη' : η ≤ 1/2) (𝓜 : ℕ → Finset Tree)
    (hv : ∀ n, ∀ T ∈ 𝓜 n, T.Valid η 0 1)
    (hcard : Tendsto (fun n : ℕ => Real.log (𝓜 n).card / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    ENNReal.ofReal (haarK * J f) ≤ liminf (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ X, min (bestPruned f (𝓜 n) X) (bestKept f (𝓜 n) X) ∂sampleLaw f n) atTop := by
  apply floor_liminf
  intro ε hε
  obtain ⟨δ,hδ,p,hp,h⟩ := menu_mean hf hη hη' hε
  refine ⟨p, hp, ?_⟩
  filter_upwards [h, hcard.eventually (gt_mem_nhds hδ),
    scale_top.eventually (eventually_gt_atTop 0)] with n h1 h2 h3
  exact h1 (𝓜 n) (hv n) ((div_lt_iff₀ h3).mp h2).le

/-- **Independent random menus.** The menu 𝓜 n ω is drawn from ν n, independently of the
sample. Its log size divided by n^(1/3) tends to zero in probability. -/
theorem random_menu_floor (hf : H1Density f) (hη : 0 < η) (hη' : η ≤ 1/2) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
    (𝓜 : ∀ n, Ω n → Finset Tree) (hv : ∀ n ω, ∀ T ∈ 𝓜 n ω, T.Valid η 0 1)
    (hm : ∀ n, Measurable fun ω => (𝓜 n ω).card)
    (hcard : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      ν n {ω | δ * (n:ℝ)^(1/3:ℝ) < Real.log (𝓜 n ω).card}) atTop (𝓝 0)) :
    ENNReal.ofReal (haarK * J f) ≤ liminf (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ ω, ∫⁻ X, min (bestPruned f (𝓜 n ω) X) (bestKept f (𝓜 n ω) X) ∂sampleLaw f n ∂ν n)
      atTop := by
  apply floor_liminf
  intro ε hε
  obtain ⟨δ,hδ,p,hp,h⟩ := menu_mean hf hη hη' hε
  refine ⟨fun n => p n + ν n {ω | δ * (n:ℝ)^(1/3:ℝ) < Real.log (𝓜 n ω).card},
    by simpa using hp.add (hcard δ hδ), ?_⟩
  filter_upwards [h] with n h1
  set A := {ω | δ * (n:ℝ)^(1/3:ℝ) < Real.log (𝓜 n ω).card}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (Real.measurable_log.comp (measurable_from_top.comp (hm n)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lower_integral hA (v := ENNReal.ofReal (haarK * J f - ε) * (1 - p n))
    fun ω hω => h1 (𝓜 n ω) (hv n ω) (not_lt.mp hω))
  rw [mul_assoc]
  gcongr
  rw [ENNReal.mul_sub fun _ _ => (tsub_le_self.trans_lt ENNReal.one_lt_top).ne, mul_one, ← tsub_tsub]
  exact tsub_le_tsub_left (mul_le_of_le_one_left zero_le tsub_le_self) _

end OracleCount.HaarRisk

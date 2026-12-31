import OneBin.Base
import OneBin.Affine
import Information.Positive

/-! # Greedy splitting from one bin, with random candidates

`one_bin` is the general statement: the limit from the single bin [0,1] is C_M ∫(f|f'|)^(2/3) if a first
cut that ignores the sample changes the mean loss of a window of length L by at most O(L^(3/4)).
`one_bin_linear` is the case of a density α + βx on [0,1] with β ≠ 0. The bias of a long bin pays for the
noise, so there is no need to follow the branches of the tree. See oracle/entries/greedy.md, section 5,
and oracle/notes/random-candidates-monotone.md, section 7. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts.OneBin
open SharpRisk GeneralPilot

variable {f g : ℝ → ℝ} {m : ℕ} {α β : ℝ}

/-- The forced cut costs O(L^(3/4)). -/
def Steps (m : ℕ) (f : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ (T : ℝ → ℝ → ℝ), Additive T → ∀ n : ℕ, 0 < n → ∀ a w, Bin a w → 1 ≤ scale n*w →
    ∃ μ, CutLaw m μ ∧ Falls (fun a w => |windowRisk (m+1) f n a w - T a w|) μ a w (D*(scale n*w)^(3/4:ℝ))

theorem target_additive (hi : ∀ a b, IntervalIntegrable (rate f g) volume a b) (C : ℝ) (n : ℕ) :
    Additive (target f g C n) := fun a w _ p _ => by
  unfold target
  rw [show a+p*w+(1-p)*w = a+w by ring, ← intervalIntegral.integral_add_adjacent_intervals (hi a (a+p*w)) (hi (a+p*w) (a+w))]
  ring

/-- The part of a window in Z. -/
def inZ (Z : Set ℝ) (a w : ℝ) : ℝ := volume.real (Z ∩ Ioc a (a+w))

theorem inZ_additive {Z : Set ℝ} (hZ : IsOpen Z) : Additive (inZ Z) := fun a w hb p hp => by
  have h1 : 0 < p*w := mul_pos hp.1 hb.2.1
  have h2 : 0 < (1-p)*w := mul_pos (sub_pos.mpr hp.2) hb.2.1
  have e : Z ∩ Ioc a (a+w) = (Z ∩ Ioc a (a+p*w)) ∪ (Z ∩ Ioc (a+p*w) (a+p*w+(1-p)*w)) := by
    rw [← inter_union_distrib_left, Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
    congr 2; ring
  have fin (s t : ℝ) : volume (Z ∩ Ioc s t) ≠ ∞ := ((measure_mono inter_subset_right).trans_lt (by simp)).ne
  unfold inZ
  rw [e, measureReal_union _ (hZ.measurableSet.inter measurableSet_Ioc) (fin _ _) (fin _ _)]
  exact Disjoint.mono inter_subset_right inter_subset_right (Ioc_disjoint_Ioc_of_le le_rfl)

theorem inZ_full {Z : Set ℝ} {a w : ℝ} (hw : 0 < w) (h : Ioo a (a+w) ⊆ Z) : inZ Z a w = w := by
  have e (S : Set ℝ) (h1 : Ioo a (a+w) ⊆ S) (h2 : S ⊆ Ioc a (a+w)) : volume.real S = w := by
    have fin : volume S ≠ ∞ := ((measure_mono h2).trans_lt (by simp)).ne
    have h3 := measureReal_mono (μ := volume) h1 fin
    have h4 := measureReal_mono (μ := volume) h2 (by simp)
    have h5 : volume.real (Ioo a (a+w)) = w := by simp [hw.le]
    have h6 : volume.real (Ioc a (a+w)) = w := by simp [hw.le]
    linarith
  exact e _ (fun x hx => ⟨h hx, hx.1, hx.2.le⟩) inter_subset_right

theorem single_start (hD : Dens f g) {n : ℕ} (hn : 0 < n) (M : ℕ) :
    scale n^2 * startRisk M f n 1 = windowRisk M f n 0 1 / scale n := by
  have h := (startRisk_eq (M := M) hD hn one_pos).2
  have e : ∫ x, windowRisk M f n ((⌊((1:ℕ):ℝ)*x⌋₊:ℝ)/(1:ℕ)) (1/(1:ℕ)) ∂unitVol = windowRisk M f n 0 1 := by
    have : ∀ᵐ x ∂unitVol, windowRisk M f n ((⌊((1:ℕ):ℝ)*x⌋₊:ℝ)/(1:ℕ)) (1/(1:ℕ)) = windowRisk M f n 0 1 := by
      filter_upwards [ae_hasDeriv hD] with x hx
      have : ⌊((1:ℕ):ℝ)*x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by simpa using hx.1.2)
      rw [this]; norm_num
    rw [integral_congr_ae this]
    simp [unitVol]
  rw [e, Nat.cast_one, div_one] at h
  have := (scale_pos hn).ne'
  rw [← h, ← scale_cube n]; field_simp

/-- **From one bin**, if a forced cut costs little. -/
theorem one_bin (hD : Dens f g) (hg : Measurable g) {b₀ G H D : ℝ} (hb₀ : 0 < b₀) (hG : 0 < G) (hH : 0 < H)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ H) (hgl : ∀ᵐ x ∂unitVol, b₀ ≤ |g x|) (hgu : ∀ x, |g x| ≤ G)
    (hD0 : 0 ≤ D) (hs : Steps m f D) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * startRisk (m+1) f n 1) atTop
      (𝓝 (greedyConst (m+1) (Nat.le_add_left 1 m) * ∫ x in (0:ℝ)..1, (f x*|g x|)^(2/3:ℝ))) := by
  set hM : 1 ≤ m+1 := Nat.le_add_left 1 m
  set C := greedyConst (m+1) hM
  have C0 : 0 < C := lt_trans (by norm_num) (greedyConst_spec hM).1
  have hr0 (x) : 0 ≤ rate f g x := Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _
  have hrm : Measurable (rate f g) := (hD.cont.measurable.mul (continuous_abs.measurable.comp hg)).pow_const _
  have hi (a b) : IntervalIntegrable (rate f g) volume a b := by
    have h1 : Continuous fun x => (f x*G)^(2/3:ℝ) := (hD.cont.mul_const G).rpow_const fun _ => Or.inr (by norm_num)
    refine (h1.intervalIntegrable a b).mono_fun hrm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hr0 x), Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (hD.nonneg x) hG.le) _)]
    exact Real.rpow_le_rpow (mul_nonneg (hD.nonneg x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hgu x) (hD.nonneg x)) (by norm_num)
  set R := (H*G)^(2/3:ℝ)
  have R0 : 0 ≤ R := by positivity
  have hrR (x) (hx : x ∈ Icc (0:ℝ) 1) : rate f g x ≤ R :=
    Real.rpow_le_rpow (mul_nonneg (hD.nonneg x) (abs_nonneg _)) (mul_le_mul (hf x hx) (hgu x) (abs_nonneg _) hH.le) (by norm_num)
  set K := G^2 + H + 2*(C*R) with hK
  have K0 : 0 < K := by positivity
  -- a crude bound
  have crude (n : ℕ) (hn : 0 < n) (a w : ℝ) (hb : Bin a w) :
      |windowRisk (m+1) f n a w - target f g C n a w| ≤ K*(1+(scale n*w)^3) := by
    obtain ⟨h1, h2, h3⟩ := hb
    have hsn := scale_pos hn
    set L := scale n*w with hL
    have L0 : 0 < L := by positivity
    have a1 := windowRisk_mem (M := m+1) hD n h2 h1 h3
    have a2 : rootBound f g n a w ≤ G^2*L^3 + H := by
      have b1 : ∫ u in a..(a+w), g u^2 ≤ G^2*w := by
        have := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ a+w by linarith) (hD.sq a (a+w))
          (intervalIntegrable_const (c := G^2)) fun x _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgu x) 2
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have b2 : prim f (a+w) - prim f a ≤ H*w := by
        rw [prim_sub hD.cont]
        have := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ a+w by linarith) (hD.cont.intervalIntegrable a (a+w))
          (intervalIntegrable_const (c := H)) fun x hx => hf x ⟨h1.trans hx.1, hx.2.trans h3⟩
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have b3 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ (n:ℝ)*w^2 by positivity)
      have b4 : (prim f (a+w) - prim f a)/w ≤ H := (div_le_iff₀ h2).mpr b2
      have b5 : (n:ℝ)*w^2*(G^2*w) = G^2*L^3 := by rw [hL, mul_pow, scale_cube]; ring
      unfold rootBound; linarith
    have a3 : 0 ≤ ∫ x in a..(a+w), rate f g x := intervalIntegral.integral_nonneg (by linarith) fun x _ => hr0 x
    have a4 : ∫ x in a..(a+w), rate f g x ≤ R*w := by
      have := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ a+w by linarith) (hi a (a+w))
        (intervalIntegrable_const (c := R)) fun x hx => hrR x ⟨h1.trans hx.1, hx.2.trans h3⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have a5 : 0 ≤ target f g C n a w := by unfold target; positivity
    have a6 : target f g C n a w ≤ C*R*L := by
      unfold target
      calc _ ≤ scale n*(C*(R*w)) := by gcongr
        _ = _ := by rw [hL]; ring
    have a7 : L ≤ 1+L^3 := by nlinarith [sq_nonneg (L-1), sq_nonneg L, sq_nonneg (L+1)]
    have a8 := mul_le_mul_of_nonneg_left a7 (show 0 ≤ C*R by positivity)
    have a9 : 0 ≤ L^3 := by positivity
    have a10 : 0 ≤ G^2 := by positivity
    have a11 : 0 ≤ C*R := by positivity
    rw [abs_le, hK]
    constructor <;> nlinarith [a1.1, a1.2]
  -- the limit
  suffices key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, |windowRisk (m+1) f n 0 1 - target f g C n 0 1| ≤ ε*scale n by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε/2) (by positivity), eventually_gt_atTop 0] with n h1 hn
    have hsn := scale_pos hn
    have e : (n:ℝ)^(2/3:ℝ) = scale n^2 := by
      rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    rw [e, single_start hD hn, Real.dist_eq]
    have e2 : windowRisk (m+1) f n 0 1/scale n - C*∫ x in (0:ℝ)..1, (f x*|g x|)^(2/3:ℝ) =
        (windowRisk (m+1) f n 0 1 - target f g C n 0 1)/scale n := by
      unfold target
      rw [zero_add]
      change _/_ - C*(∫ x in (0:ℝ)..1, rate f g x) = _
      field_simp
    rw [e2, abs_div, abs_of_pos hsn, div_lt_iff₀ hsn]
    nlinarith
  intro ε hε
  obtain ⟨A₀, hA₀, far⟩ := model_far hM hb₀ hG hH (show 0 < ε/8 by positivity)
  obtain ⟨A₁, hA₁, desc⟩ := descent m hD0 K0.le (show 0 < ε/2 by positivity) hA₀
  set V := K*(1+A₁^3) with hV
  have A1 : 0 < A₁ := by linarith
  have V0 : 0 < V := by positivity
  have good : ∀ᵐ x ∂unitVol, ∀ᶠ n : ℕ in atTop, ∀ a w, a < x → x < a+w → ¬Bad (m+1) f g C (ε/4) A₀ A₁ n a w := by
    have hj : ∀ᵐ x ∂unitVol, HasDerivAt (fun y => ∫ u in (0:ℝ)..y, rate f g u) (rate f g x) x := by
      unfold unitVol
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (hi 0 1).ae_hasDerivAt_integral] with x hx h
      exact h (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx) 0 left_mem_uIcc
    filter_upwards [ae_hasDeriv hD, hj, hgl] with x hx h1 h2
    refine point_good hD hA₀ (show ε/8 < ε/4 by linarith) hx.1.1 hx.1.2 hx.2.1 hx.2.2 h1 hi fun A hA => ?_
    have hv : 0 < f x := (hD.nonneg x).lt_of_ne fun h => by
      have := slope_zero hD hx.2.1 h.symm
      rw [this, abs_zero] at h2; linarith
    exact far A (g x) (f x) hA hv (hf x ⟨hx.1.1, hx.1.2.le⟩) h2 (hgu x)
  obtain ⟨Z, hZo, hZv, hZf, hZ⟩ := bad_small (show 0 < ε/2/V by positivity) good
  filter_upwards [hZ, eventually_gt_atTop 0, scale_atTop.eventually_ge_atTop A₀] with n h1 hn h2
  have hsn := scale_pos hn
  have inn (a w : ℝ) : 0 ≤ inZ Z a w := measureReal_nonneg
  have V' : 0 ≤ V*scale n := by positivity
  have hT := target_additive (f := f) (g := g) hi C n
  have hz := inZ_additive hZo
  classical
  have main := desc (scale n) (fun a w => |windowRisk (m+1) f n a w - target f g C n a w| - V*scale n*inZ Z a w)
    (fun a w => if h : Bin a w ∧ 1 ≤ scale n*w then (hs _ hT n hn a w h.1 h.2).choose else 0) hsn
    (fun a w hb => by
      have := crude n hn a w hb
      have := mul_nonneg V' (inn a w)
      linarith)
    (fun a w hb hL => by
      have hc : Bin a w ∧ 1 ≤ scale n*w := ⟨hb, by linarith⟩
      rw [dite_eq_left hc]
      obtain ⟨c1, c2⟩ := (hs _ hT n hn a w hc.1 hc.2).choose_spec
      refine ⟨c1, fun ψ hψ ⟨B, hB⟩ hle => ?_⟩
      have := c1.prob
      have iψ : Integrable ψ (hs _ hT n hn a w hc.1 hc.2).choose :=
        (integrable_const B).mono' hψ.aestronglyMeasurable (ae_of_all _ hB)
      have h3 := c2 (fun p => ψ p + V*scale n*inZ Z a w) (hψ.add_const _)
        ⟨B + |V*scale n*inZ Z a w|, fun p => (abs_add_le _ _).trans (add_le_add (hB p) le_rfl)⟩ fun p hp => by
          have h4 := hle p hp
          have h5 := congrArg (V*scale n*·) (hz a w hb p hp)
          dsimp only at h4 h5 ⊢
          linarith
      rw [integral_add iψ (integrable_const _)] at h3
      simp only [integral_const, probReal_univ, one_smul] at h3
      dsimp only
      linarith)
    (fun a w hb hl hu => by
      have hw := hb.2.1
      by_cases hbad : Bad (m+1) f g C (ε/4) A₀ A₁ n a w
      · have h4 := inZ_full hw (h1 a w hbad)
        have h5 := crude n hn a w hb
        have L1 : 1 ≤ scale n*w := by linarith
        have h6 : K*(1+(scale n*w)^3) ≤ V := by rw [hV]; gcongr
        have h7 : V ≤ V*(scale n*w) := le_mul_of_one_le_right V0.le L1
        have : 0 ≤ ε/2/2*(scale n*w) := by positivity
        rw [h4]; linarith
      · have h3 : |windowRisk (m+1) f n a w - target f g C n a w| ≤ ε/4*(scale n*w) := by
          by_contra h
          exact hbad ⟨hb, hl, hu, not_le.mp h⟩
        have := mul_nonneg V' (inn a w)
        linarith)
    0 1 ⟨le_rfl, one_pos, by norm_num⟩ (by linarith)
  have h3 : inZ Z 0 1 ≤ ε/2/V := (measureReal_mono inter_subset_left hZf.ne).trans hZv
  have h4 := mul_le_mul_of_nonneg_left h3 V'
  have h5 : V*scale n*(ε/2/V) = ε/2*scale n := by field_simp
  linarith

/-- **Greedy splitting from one bin, for a linear density.** Every bin gets M ≥ 1 fresh uniform
candidates and is cut at the best one while that lowers the loss. The density is α + βx on [0,1] with
β ≠ 0. The start is the single bin [0,1]. Then n^(2/3) times the mean loss tends to C_M ∫(f|f'|)^(2/3),
with the constant of the Brownian model. -/
theorem one_bin_linear (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = α + β*x) (hβ : β ≠ 0) {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * startRisk M f n 1) atTop
      (𝓝 (greedyConst M hM * ∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m+1 := ⟨M-1, by omega⟩
  have hD := h.dens
  have hl : Linear (ext f) α β := fun x hx => by rw [ext_eq hx, hf x hx]
  have hdo : ∀ x ∈ Ioo (0:ℝ) 1, deriv f x = β := fun x hx => by
    have e : f =ᶠ[𝓝 x] fun x => α + β*x := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hf y ⟨hy.1.le, hy.2.le⟩
    rw [e.deriv_eq]
    simp
  set H := |α|+|β|+1
  have hH0 : 0 < H := by positivity
  have hfH : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ H := fun x hx => by
    rw [hl x hx]
    have : β*x ≤ |β| := (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hx.1]; exact mul_le_of_le_one_right (abs_nonneg _) hx.2)
    linarith [le_abs_self α]
  set g := (Ioc (0:ℝ) 1).indicator (deriv f) with hgd
  have hg : Measurable g := (measurable_deriv f).indicator measurableSet_Ioc
  have hgl : ∀ᵐ x ∂unitVol, |β| ≤ |g x| := by
    unfold unitVol
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume 1)] with x hx hne
    rw [hgd, indicator_of_mem hx, hdo x ⟨hx.1, hx.2.lt_of_ne hne⟩]
  have hgu : ∀ x, |g x| ≤ |β| + |deriv f 1| := fun x => by
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · rw [hgd, indicator_of_mem hx]
      rcases hx.2.eq_or_lt with rfl | h1
      · linarith [abs_nonneg β]
      · rw [hdo x ⟨hx.1, h1⟩]; linarith [abs_nonneg (deriv f 1)]
    · rw [hgd, indicator_of_notMem hx, abs_zero]; positivity
  have hb := abs_pos.mpr hβ
  obtain ⟨D, hD0, hs⟩ := hl.falls hD hβ hfH hH0.le m
  have lim := one_bin (m := m) hD hg hb (show 0 < |β| + |deriv f 1| by positivity) hH0 hfH hgl hgu hD0
    fun T hT n hn a w hb hL => ⟨_, pick_cutLaw middle_meas, hs T hT n hn a w hb hL⟩
  rw [ext_integral] at lim
  exact lim.congr fun n => by rw [startRisk_ext h n 1 one_pos]

/-- An example: the density 1/2 + x, with one candidate per bin. The limit is positive. -/
theorem one_bin_example : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * startRisk 1 density n 1) atTop
      (𝓝 (greedyConst 1 le_rfl * ∫ x in (0:ℝ)..1, (density x*|deriv density x|)^(2/3:ℝ))) ∧
    0 < greedyConst 1 le_rfl * ∫ x in (0:ℝ)..1, (density x*|deriv density x|)^(2/3:ℝ) :=
  ⟨one_bin_linear density_h1 (α := 1/2) (β := 1) (fun x _ => by rw [density]; ring) one_ne_zero le_rfl,
    mul_pos (lt_trans (by norm_num) (greedyConst_spec le_rfl).1)
      (Information.J_pos density_h1 ⟨0, by simp, by norm_num [density]⟩)⟩

end OracleCount.RandomCuts.OneBin

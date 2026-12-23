module

public import GridH1.RareSet
public import Tolerance.RareStep
import Mathlib.Tactic

/-! # A second pass of the chain for a small set

`RareEvent.sign_test` once more, with the time in D within distance 2(C+1) 2^-j of the curve known
from the first pass. The rate is μ^(11/50) in place of μ^β with β < 1/6. -/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount.Dyadic OracleCount.GridH1
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {z u : ℝ → ℝ} {τ : Finset ℝ} {g : Rules} {C ε y μ A Q : ℝ} {j : ℕ} {D : Set ℝ}

/-- A test that lives on D and near the curve has a variance at most the time in D near the
curve. -/
theorem variance_near {a B : ℝ} {H : ℝ → ℝ} (hH : SupportedDiff z u a B H) :
    timeVariance (fun t => ind D t * H t) ≤ volume.real (D ∩ timeTubeSet z u (B*a)) := by
  have hs : D ∩ timeTubeSet z u (B*a) ⊆ Ioc (0:ℝ) 1 := inter_subset_right.trans inter_subset_left
  have hfin : volume (D ∩ timeTubeSet z u (B*a)) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (timeTubeSet_finite z u (B*a))
  rw [timeVariance, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hs (by
      intro x hx
      have h0 : ind D x * H x = 0 := by
        by_contra hn
        have h1 : x ∈ D := by
          by_contra h2
          exact hn (by simp [ind, h2])
        exact hx.2 ⟨h1, hx.1, (hH x (Ioc_subset_Icc_self hx.1)).2 (right_ne_zero_of_mul hn)⟩
      rw [h0, zero_pow two_ne_zero])]
  have h (x) (hx : x ∈ D ∩ timeTubeSet z u (B*a)) : ‖(ind D x * H x) ^ 2‖ ≤ 1 := by
    rw [norm_eq_abs, abs_pow, abs_mul]
    exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_left (abs_nonneg _)
      (ind_bound D x)).trans (hH x (Ioc_subset_Icc_self (hs hx))).1)
  have h' := norm_setIntegral_le_of_norm_le_const hfin h
  rw [norm_eq_abs, one_mul] at h'
  exact (le_abs_self _).trans h'

/-- One code of the catalogue, with the variance and the cell count known. -/
theorem second_code (h : RareEvent (ind D) z τ g C ε y μ) (hC : 1 ≤ C) (hy : 1 ≤ y)
    (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (hε0 : 0 ≤ ε) (he : ε ≤ C * width j) (hεμ : ε ≤ μ^(39/50:ℝ))
    {H : ℝ → ℝ} (hc : Encodes (codeRadius C) y u z H (g j) (previous g j) j)
    (hcount : CellBudget (cellConstant C A) y Q j (liveList u H j).card)
    (hV0 : 0 ≤ timeVariance (fun t => ind D t * H t))
    (hV : timeVariance (fun t => ind D t * H t) ≤ μ)
    (hV' : timeVariance (fun t => ind D t * H t) ≤ cellConstant C A * Q * width j * μ^(33/200:ℝ)) :
    |realization ε τ (fun t => ind D t * H t)| ≤
      44*cellConstant C A^3*y^2*Q^(5/6:ℝ)*μ^(11/50:ℝ)*((1+(j:ℝ))^3*((1/2:ℝ)^(1/6-33/200:ℝ))^j) := by
  obtain ⟨c, hc⟩ := hc
  have hc' : EqOn (fun t => ind D t * listed (g j) (previous g j) c z t) (fun t => ind D t * H t)
      (Ico 0 1) := fun t ht => congrArg (ind D t * ·) (hc ht)
  have h0 := h.catalogue _ _ c
  rw [realization_congr hτ hc', timeVariance_congr hc'] at h0
  have hL : 1000 * (C+1) ≤ cellConstant C A := le_mul_of_one_le_right (by linarith) hA
  refine h0.trans (second_bernstein hcount (by linarith) hy hQ ?_ ?_ hμ hμ1 hε0
    (he.trans (mul_le_mul_of_nonneg_right (by linarith) (width_pos _).le)) hεμ hV0 hV hV')
  · unfold listExponent codeRadius; linarith
  · unfold listExponent codeRadius; linarith

/-- The first level of the chain. -/
theorem second_base (h : RareEvent (ind D) z τ g C ε y μ) (hC : 1 ≤ C) (hy : 1 ≤ y)
    (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hχ : Weight (ind D))
    (hχV : ∀ H : ℝ → ℝ, (∀ t, |H t| ≤ 1) → timeVariance (fun t => ind D t * H t) ≤ μ)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (hε0 : 0 ≤ ε) (he : ε ≤ 1) (hεμ : ε ≤ μ^(39/50:ℝ))
    (hu : HasEnergyOn u 0 1 1) {v : ℕ → ℝ → ℝ} (hv : Rounded u 0 (v 0))
    (hv0 : ∀ t ∈ Icc (0:ℝ) 1, |v 0 t| ≤ 16*y) (hg : RuleBand (g 0) (C * width 0)) :
    |weightedValue ε (ind D) τ g v z 0| ≤ 44*cellConstant C A^3*y^2*Q^(5/6:ℝ)*μ^(11/50:ℝ)*
      ((1+((0:ℕ):ℝ))^3*((1/2:ℝ)^(1/6-33/200:ℝ))^0) := by
  have hab (s : ℝ) : |g 0 s| ≤ 1 := by
    rw [abs_of_nonneg (hg.1 s).1]
    exact (hg.1 s).2
  have hL : 64 ≤ cellConstant C A :=
    le_trans (by linarith) (le_mul_of_one_le_right (by linarith : 0 ≤ 1000*(C+1)) hA)
  have hc : Encodes (codeRadius C) y u z (evaluated g v z 0) (g 0) (previous g 0) 0 :=
    encode_base hu hv hy (by unfold codeRadius; linarith) hv0 hab
  have hb : CellBudget (cellConstant C A) y Q 0 (liveList u (evaluated g v z 0) 0).card := by
    obtain ⟨c, h1, h2⟩ := live_base_budget hu hL hy (evaluated g v z 0)
    refine ⟨c, h1, fun d hd => ?_⟩
    obtain ⟨w, hw, h3, h4⟩ := h2 d hd
    refine ⟨w, hw, h3, h4.trans ?_⟩
    have : 0 ≤ cellConstant C A := by linarith
    gcongr
  have hV := hχV (evaluated g v z 0) (fun t => hab _)
  refine second_code h hC hy hA hQ hμ hμ1 hτ hε0 (by simpa [width] using he.trans hC) hεμ
    hc hb (timeVariance_mem fun t _ => hχ.mul_le (hab _) t).1 hV (hV.trans ?_)
  have h1 := rpow_le_rpow_of_exponent_ge hμ hμ1 (show (33/200:ℝ) ≤ 1 by norm_num)
  rw [rpow_one] at h1
  simp only [width, pow_zero, mul_one]
  exact h1.trans (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (by linarith) hQ))

/-- One step of the chain, at every scale and for every curve. -/
theorem second_increment (h : RareEvent (ind D) z τ g C ε y μ) (hχ : Weight (ind D)) (hC : 1 ≤ C)
    (hy : 1 ≤ y) (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hχV : ∀ H : ℝ → ℝ, (∀ t, |H t| ≤ 1) → timeVariance (fun t => ind D t * H t) ≤ μ)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (hε0 : 0 ≤ ε) (he : ε ≤ 1) (hεμ : ε ≤ μ^(39/50:ℝ))
    (hz : z 0 = 0)
    (hε : ε ≤ C * width (j+1)) (hu : HasEnergyOn u 0 1 1) {v : ℕ → ℝ → ℝ}
    (hv : Rounded u (j+1) (v (j+1))) (hv' : Rounded u j (v j))
    (hg : RuleBand (g (j+1)) (C * width (j+1))) (hg' : RuleBand (g j) (C * width j))
    (ht : TimeTube z u (width (j+1)) (A * Q))
    (hrare : volume.real (D ∩ timeTubeSet z u (2*(C+1)*width (j+1))) ≤
      Q*(2*(C+1)*width (j+1))*μ^(33/200:ℝ))
    (hi : IntervalIntegrable (evaluated g v z (j+1)) volume 0 1)
    (hi' : IntervalIntegrable (evaluated g v z j) volume 0 1) :
    |weightedValue ε (ind D) τ g v z (j+1) - weightedValue ε (ind D) τ g v z j| ≤
      44*cellConstant C A^3*y^2*Q^(5/6:ℝ)*μ^(11/50:ℝ)*
        ((1+((j+1:ℕ):ℝ))^3*((1/2:ℝ)^(1/6-33/200:ℝ))^(j+1)) := by
  let H := fun t => evaluated g v z (j+1) t - evaluated g v z j t
  have hC0 : 0 ≤ C := by linarith
  have hB : 1 ≤ 2*(C+1) := by linarith
  have hH1 (t : ℝ) : |H t| ≤ 1 := by
    have h1 := hg.1 (z t - v (j+1) t)
    have h2 := hg'.1 (z t - v j t)
    simp only [H, evaluated]
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hH : SupportedDiff z u (width (j+1)) (2*(C+1)) H := by
    apply SupportedDiff.of_rules (width_pos _).le hC0 hg
    · rw [← width_succ]; exact hg'
    · intro x hx; rw [abs_sub_comm]; exact hv.approx x hx
    · intro x hx; rw [abs_sub_comm, ← width_succ]; exact hv'.approx x hx
  have hc : Encodes (codeRadius C) y u z H (g (j+1)) (previous g (j+1)) (j+1) :=
    encode_increment hu hv hv' hy hB le_rfl (fun _ ht => h.windows.global hy he hz ht)
      (fun t => rfl) hH
  have hA0 : 0 ≤ A := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hb := live_budget (D := 240*C) (L := 1000*(C+1)) hu hH ht
    (by linarith) hB (by positivity) (by positivity) hy (by linarith)
    (fun _ hd _ hk _ hx _ ht => h.windows.at_scale hy hC hε hd hk ht hx)
  have hV : timeVariance (fun t => ind D t * H t) ≤
      cellConstant C A * Q * width (j+1) * μ^(33/200:ℝ) := by
    refine ((variance_near hH).trans hrare).trans
      (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hμ.le _))
    have h1 : 2*(C+1) ≤ cellConstant C A := by
      unfold cellConstant
      exact (by linarith : 2*(C+1) ≤ 1000*(C+1)).trans
        (le_mul_of_one_le_right (by positivity) hA)
    calc Q*(2*(C+1)*width (j+1)) = 2*(C+1)*(Q*width (j+1)) := by ring
      _ ≤ cellConstant C A*(Q*width (j+1)) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hQ0 (width_pos _).le)
      _ = _ := by ring
  have heq : weightedValue ε (ind D) τ g v z (j+1) - weightedValue ε (ind D) τ g v z j =
      realization ε τ (fun t => ind D t * H t) := by
    unfold weightedValue
    rw [← realization_sub (hχ.integrable hi) (hχ.integrable hi')]
    congr 1; funext t; simp only [H]; ring
  rw [heq]
  exact second_code h hC hy hA hQ hμ hμ1 hτ hε0 hε hεμ hc (hb.rescale (by linarith) hA)
    (timeVariance_mem fun t _ => hχ.mul_le (hH1 t) t).1 (hχV H hH1) hV

/-- The sign test at the last level, for every curve that comes close to the path. The number Q
bounds the time in all tubes, with no set. -/
theorem second_sign {J l : ℕ} {b : ℝ}
    (h : RareEvent (ind D) z τ (terminalSign (J+l) b) C ε y μ) (hχ : Weight (ind D)) (hC : 1 ≤ C)
    (hy : 1 ≤ y) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hχV : ∀ H : ℝ → ℝ, (∀ t, |H t| ≤ 1) → timeVariance (fun t => ind D t * H t) ≤ μ)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (hε0 : 0 ≤ ε) (he : ε ≤ 1) (hεμ : ε ≤ μ^(39/50:ℝ))
    (hz : z 0 = 0)
    (hm : Measurable z) (hε : ε ≤ C * width (J+l)) (hb : |b| ≤ C * width (J+l))
    (hu : HasEnergyOn u 0 1 1)
    (ht : ∀ j ≤ J, volume.real (timeTubeSet z u (width j)) ≤ Q * width j)
    (hrare : ∀ j ≤ J+l, volume.real (D ∩ timeTubeSet z u (2*(C+1)*width j)) ≤
      Q*(2*(C+1)*width j)*μ^(33/200:ℝ))
    (hit : ∃ t ∈ Icc (0:ℝ) 1, |z t - u t| ≤ 2) {v : ℝ → ℝ} (hv : Rounded u (J+l) v) :
    |realization ε τ (fun t => ind D t * if b < z t - v t then 1 else 0)| ≤
      signConstant C (33/200) l*y^2*Q^(5/6:ℝ)*μ^(11/50:ℝ) := by
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨w, hw⟩ := rounded_chain hu
  let r (j : ℕ) := if j = J+l then v else w j
  have hr (j : ℕ) : Rounded u j (r j) := by
    unfold r; split
    · subst j; exact hv
    · exact hw j
  have hg := terminalSign_admissible hC hb
  have hi (p : ℕ) (hp : p ≤ J+l) :
      IntervalIntegrable (evaluated (terminalSign (J+l) b) r z p) volume 0 1 :=
    (hr p).rule_integrable hu (hg.meas p hp) (hg.band p hp).1 hm
  have h0 := initial_of_hit hu (fun _ ht => h.windows.global hy he hz ht) hit
  have hv0 := base_bound hu hy h0 (v := r 0) (by simpa [width] using (hr 0).approx)
  have hA := roundingCost_ge l
  have hA0 : 0 ≤ 44*cellConstant C (roundingCost l)^3*y^2*Q^(5/6:ℝ)*μ^(11/50:ℝ) := by
    unfold cellConstant; positivity
  have hsum := rare_chain (β := 33/200) (by norm_num) hA0
    (weightedValue ε (ind D) τ (terminalSign (J+l) b) r z) (J+l)
    (second_base h hC hy hA hQ hμ hμ1 hχ hχV hτ hε0 he hεμ hu (hr 0) hv0
      (hg.band 0 (Nat.zero_le _)))
    (fun j hj => second_increment h hχ hC hy hA hQ hμ hμ1 hχV hτ hε0 he hεμ hz
      (hε.trans (mul_le_mul_of_nonneg_left (width_anti.antitone hj) hC0)) hu (hr _) (hr _)
      (hg.band _ hj) (hg.band _ hj.le) (timeTube_extra hQ hj ht) (hrare _ hj) (hi _ hj)
      (hi _ hj.le))
  have hf : weightedValue ε (ind D) τ (terminalSign (J+l) b) r z (J+l) =
      realization ε τ (fun t => ind D t * if b < z t - v t then 1 else 0) := by
    simp [weightedValue, evaluated, terminalSign, r]
  rw [← hf]
  refine hsum.trans_eq ?_
  unfold signConstant
  ring

end OracleCount.Tolerance

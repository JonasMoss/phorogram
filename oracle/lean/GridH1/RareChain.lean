module

public import GridH1.RareEvent
public import GridH1.RarePower

/-! # Sign tests on a small set, for all curves at once

On the event of `RareEvent` the compensated sum of χ(t) 1{b < Z - v} is at most a constant times
μ^β, for every curve u of energy one, every approximation v of u at the last level, and every β <
1/6. The bound includes the first level of the chain, since that test is also multiplied by χ. -/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {χ z u : ℝ → ℝ} {τ : Finset ℝ} {g : Rules} {C ε y μ β A Q : ℝ} {j : ℕ}

/-- One code of the catalogue, with the variance and the cell count known. -/
theorem RareEvent.apply_code (h : RareEvent χ z τ g C ε y μ) (hC : 1 ≤ C) (hy : 1 ≤ y)
    (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hβ : 0 ≤ β) (hβ' : β < 1/6)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (hε0 : 0 ≤ ε) (he : ε ≤ C * width j) (hεμ : ε^2 ≤ μ)
    {H : ℝ → ℝ} (hc : Encodes (codeRadius C) y u z H (g j) (previous g j) j)
    (hcount : CellBudget (cellConstant C A) y Q j (liveList u H j).card)
    (hV0 : 0 ≤ timeVariance (fun t => χ t * H t)) (hV : timeVariance (fun t => χ t * H t) ≤ μ)
    (hV' : timeVariance (fun t => χ t * H t) ≤ cellConstant C A * Q * width j) :
    |realization ε τ (fun t => χ t * H t)| ≤
      44*cellConstant C A^3*y^2*Q^(5/6:ℝ)*μ^β*((1+(j:ℝ))^3*((1/2:ℝ)^(1/6-β))^j) := by
  obtain ⟨c, hc⟩ := hc
  have hc' : EqOn (fun t => χ t * listed (g j) (previous g j) c z t) (fun t => χ t * H t)
      (Ico 0 1) := fun t ht => congrArg (χ t * ·) (hc ht)
  have h0 := h.catalogue _ _ c
  rw [realization_congr hτ hc', timeVariance_congr hc'] at h0
  have hL : 1000 * (C+1) ≤ cellConstant C A := le_mul_of_one_le_right (by linarith) hA
  refine h0.trans (rare_bernstein hcount (by linarith) hy hQ ?_ ?_ hμ hμ1 hβ hβ'.le hε0
    (he.trans (mul_le_mul_of_nonneg_right (by linarith) (width_pos _).le)) hεμ hV0 hV hV')
  · unfold listExponent codeRadius; linarith
  · unfold listExponent codeRadius; linarith

/-- The first level of the chain. -/
theorem RareEvent.base (h : RareEvent χ z τ g C ε y μ) (hC : 1 ≤ C) (hy : 1 ≤ y)
    (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hβ : 0 ≤ β) (hβ' : β < 1/6)
    (hχ : Weight χ)
    (hχV : ∀ H : ℝ → ℝ, (∀ t, |H t| ≤ 1) → timeVariance (fun t => χ t * H t) ≤ μ)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (hε0 : 0 ≤ ε) (he : ε ≤ 1) (hεμ : ε^2 ≤ μ)
    (hu : HasEnergyOn u 0 1 1) {v : ℕ → ℝ → ℝ} (hv : Rounded u 0 (v 0))
    (hv0 : ∀ t ∈ Icc (0:ℝ) 1, |v 0 t| ≤ 16*y) (hg : RuleBand (g 0) (C * width 0)) :
    |weightedValue ε χ τ g v z 0| ≤ 44*cellConstant C A^3*y^2*Q^(5/6:ℝ)*μ^β*
      ((1+((0:ℕ):ℝ))^3*((1/2:ℝ)^(1/6-β))^0) := by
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
  refine h.apply_code hC hy hA hQ hμ hμ1 hβ hβ' hτ hε0 (by simpa [width] using he.trans hC) hεμ
    hc hb (timeVariance_mem fun t _ => hχ.mul_le (hab _) t).1 hV (hV.trans (hμ1.trans ?_))
  simp only [width, pow_zero, mul_one]
  exact one_le_mul_of_one_le_of_one_le (by linarith) hQ

/-- One step of the chain, at every scale and for every curve. -/
theorem RareEvent.increment (h : RareEvent χ z τ g C ε y μ) (hχ : Weight χ) (hC : 1 ≤ C)
    (hy : 1 ≤ y) (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hβ : 0 ≤ β)
    (hβ' : β < 1/6)
    (hχV : ∀ H : ℝ → ℝ, (∀ t, |H t| ≤ 1) → timeVariance (fun t => χ t * H t) ≤ μ)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (hε0 : 0 ≤ ε) (he : ε ≤ 1) (hεμ : ε^2 ≤ μ) (hz : z 0 = 0)
    (hε : ε ≤ C * width (j+1)) (hu : HasEnergyOn u 0 1 1) {v : ℕ → ℝ → ℝ}
    (hv : Rounded u (j+1) (v (j+1))) (hv' : Rounded u j (v j))
    (hg : RuleBand (g (j+1)) (C * width (j+1))) (hg' : RuleBand (g j) (C * width j))
    (ht : TimeTube z u (width (j+1)) (A * Q))
    (hi : IntervalIntegrable (evaluated g v z (j+1)) volume 0 1)
    (hi' : IntervalIntegrable (evaluated g v z j) volume 0 1) :
    |weightedValue ε χ τ g v z (j+1) - weightedValue ε χ τ g v z j| ≤
      44*cellConstant C A^3*y^2*Q^(5/6:ℝ)*μ^β*
        ((1+((j+1:ℕ):ℝ))^3*((1/2:ℝ)^(1/6-β))^(j+1)) := by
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
  have hH' : SupportedDiff z u (width (j+1)) (2*(C+1)) (fun t => χ t * H t) := fun x hx =>
    ⟨hχ.mul_le (hH1 x) x, fun hn => (hH x hx).2 (right_ne_zero_of_mul hn)⟩
  have hc : Encodes (codeRadius C) y u z H (g (j+1)) (previous g (j+1)) (j+1) :=
    encode_increment hu hv hv' hy hB le_rfl (fun _ ht => h.windows.global hy he hz ht)
      (fun t => rfl) hH
  have hA0 : 0 ≤ A := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hb := live_budget (D := 240*C) (L := 1000*(C+1)) hu hH ht
    (by linarith) hB (by positivity) (by positivity) hy (by linarith)
    (fun _ hd _ hk _ hx _ ht => h.windows.at_scale hy hC hε hd hk ht hx)
  have hV : timeVariance (fun t => χ t * H t) ≤ cellConstant C A * Q * width (j+1) := by
    refine (ht.variance (width_pos _).le hB hH').trans ?_
    unfold cellConstant
    linarith only [mul_le_mul_of_nonneg_right (show 2*(C+1) ≤ 1000*(C+1) by linarith)
      (mul_nonneg (mul_nonneg hA0 hQ0) (width_pos (j+1)).le)]
  have heq : weightedValue ε χ τ g v z (j+1) - weightedValue ε χ τ g v z j =
      realization ε τ (fun t => χ t * H t) := by
    unfold weightedValue
    rw [← realization_sub (hχ.integrable hi) (hχ.integrable hi')]
    congr 1; funext t; simp only [H]; ring
  rw [heq]
  exact h.apply_code hC hy hA hQ hμ hμ1 hβ hβ' hτ hε0 hε hεμ hc (hb.rescale (by linarith) hA)
    (timeVariance_mem fun t _ => hχ.mul_le (hH1 t) t).1 (hχV H hH1) hV

/-- The constant of the sign tests at level J + l. -/
def signConstant (C β : ℝ) (l : ℕ) : ℝ := 44*cellConstant C (roundingCost l)^3*rareSum β

theorem signConstant_nonneg (hC : 1 ≤ C) (hβ' : β < 1/6) (l : ℕ) : 0 ≤ signConstant C β l := by
  have h1 := rareSum_ge_one hβ'
  have h2 := roundingCost_ge l
  unfold signConstant cellConstant
  positivity

/-- The sign test at the last level, for every curve that comes close to the path. The number Q
bounds the time in all tubes, with no set. -/
theorem RareEvent.sign_test {J l : ℕ} {b : ℝ}
    (h : RareEvent χ z τ (terminalSign (J+l) b) C ε y μ) (hχ : Weight χ) (hC : 1 ≤ C)
    (hy : 1 ≤ y) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hβ : 0 ≤ β) (hβ' : β < 1/6)
    (hχV : ∀ H : ℝ → ℝ, (∀ t, |H t| ≤ 1) → timeVariance (fun t => χ t * H t) ≤ μ)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (hε0 : 0 ≤ ε) (he : ε ≤ 1) (hεμ : ε^2 ≤ μ) (hz : z 0 = 0)
    (hm : Measurable z) (hε : ε ≤ C * width (J+l)) (hb : |b| ≤ C * width (J+l))
    (hu : HasEnergyOn u 0 1 1)
    (ht : ∀ j ≤ J, volume.real (timeTubeSet z u (width j)) ≤ Q * width j)
    (hit : ∃ t ∈ Icc (0:ℝ) 1, |z t - u t| ≤ 2) {v : ℝ → ℝ} (hv : Rounded u (J+l) v) :
    |realization ε τ (fun t => χ t * if b < z t - v t then 1 else 0)| ≤
      signConstant C β l*y^2*Q^(5/6:ℝ)*μ^β := by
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
  have hA0 : 0 ≤ 44*cellConstant C (roundingCost l)^3*y^2*Q^(5/6:ℝ)*μ^β := by
    unfold cellConstant; positivity
  have hsum := rare_chain hβ' hA0 (weightedValue ε χ τ (terminalSign (J+l) b) r z) (J+l)
    (h.base hC hy hA hQ hμ hμ1 hβ hβ' hχ hχV hτ hε0 he hεμ hu (hr 0) hv0
      (hg.band 0 (Nat.zero_le _)))
    (fun j hj => h.increment hχ hC hy hA hQ hμ hμ1 hβ hβ' hχV hτ hε0 he hεμ hz
      (hε.trans (mul_le_mul_of_nonneg_left (width_anti.antitone hj) hC0)) hu (hr _) (hr _)
      (hg.band _ hj) (hg.band _ hj.le) (timeTube_extra hQ hj ht) (hi _ hj) (hi _ hj.le))
  have hf : weightedValue ε χ τ (terminalSign (J+l) b) r z (J+l) =
      realization ε τ (fun t => χ t * if b < z t - v t then 1 else 0) := by
    simp [weightedValue, evaluated, terminalSign, r]
  rw [← hf]
  refine hsum.trans_eq ?_
  unfold signConstant
  ring

end OracleCount.GridH1

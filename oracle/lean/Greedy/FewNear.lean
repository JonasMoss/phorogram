import Greedy.FewMany

/-!
# From Brownian paths to samples

The counts of a uniform sample are close to a Brownian path (`near_prob`). The error is small compared
to the growth that `Tame` allows, at every distance (`slack_small`). So if many windows of the path are
tame, many windows of the counts are tame, with twice the tolerance (`Many.near`).
-/

open MeasureTheory ProbabilityTheory Set Filter GreedyLimits
open scoped ENNReal NNReal Topology
noncomputable section
namespace GreedyFew
open GrownNoise

/-- The error of the coupling at the distance v. -/
def slack (D : ℝ) (n v : ℕ) : ℝ := D*Real.log n + √(8*Real.log n/n)*v

theorem scale_grows : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

theorem slack_small (D : ℝ) {C θ : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop, ∀ k v : ℕ, v ≤ n →
    (v:ℝ) ≤ 2^k*(C*scale n^2) → slack D n v ≤ θ*scale n*(5/3)^k := by
  have e1 := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).bound
    (show 0 < θ/(2*(|D|+1)) by positivity))
  have e2 := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/9)).bound
    (show 0 < θ^2/(32*C^2) by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually e1, tendsto_natCast_atTop_atTop.eventually e2,
    eventually_ge_atTop 1] with n h1 h2 hn k v hv hvk
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hg := one_growth k
  set S := (n:ℝ)^(1/9:ℝ) with hS
  have hS0 : 0 < S := Real.rpow_pos_of_pos hn0 _
  have eT : scale n = S^3 := by
    rw [scale, hS, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have en : (n:ℝ) = S^9 := by
    rw [hS, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h1 h2
  have hT : 0 < scale n := by rw [eT]; positivity
  have a1 : D*Real.log n ≤ θ/2*scale n*(5/3)^k := by
    have : D*Real.log n ≤ (|D|+1)*(θ/(2*(|D|+1))*scale n) :=
      mul_le_mul (by linarith [le_abs_self D]) h1 hl (by positivity)
    have e : (|D|+1)*(θ/(2*(|D|+1))*scale n) = θ/2*scale n := by field_simp
    rw [e] at this
    exact this.trans (le_mul_of_one_le_right (by positivity) hg)
  have a2 : (v:ℝ) ≤ (5/3)^k*(C*S^7) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    have b1 : (v:ℝ)^3 ≤ (2^k*(C*scale n^2))^2*n := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg v) hvk 2) (by exact_mod_cast hv) (Nat.cast_nonneg v) (by positivity)
    refine b1.trans ?_
    have b2 : ((2:ℝ)^k)^2 ≤ ((5/3)^k)^3 := by
      rw [← pow_mul, ← pow_mul, mul_comm k, mul_comm k, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have b3 : C^2 ≤ C^3 := pow_le_pow_right₀ hC (by norm_num)
    rw [eT, en]
    calc (2^k*(C*(S^3)^2))^2*S^9 = (2^k)^2*C^2*S^21 := by ring
      _ ≤ ((5/3)^k)^3*C^3*S^21 := by gcongr
      _ = _ := by ring
  have a3 : √(8*Real.log n/n)*(C*S^7) ≤ θ/2*scale n := by
    have b1 : √(8*Real.log n/n) ≤ θ/(2*C*S^4) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn0]
      calc 8*Real.log n ≤ 8*(θ^2/(32*C^2)*S) := by linarith
        _ = _ := by rw [en]; field_simp; norm_num
    refine (mul_le_mul_of_nonneg_right b1 (by positivity)).trans_eq ?_
    rw [eT]; field_simp
  have a4 : √(8*Real.log n/n)*v ≤ θ/2*scale n*(5/3)^k := by
    refine (mul_le_mul_of_nonneg_left a2 (Real.sqrt_nonneg _)).trans ?_
    have := mul_le_mul_of_nonneg_right a3 (by linarith : (0:ℝ) ≤ (5/3)^k)
    linarith
  unfold slack; linarith

variable {n V0 k0 I0 W m : ℕ} {T θ D z : ℝ} {y τ x : ℕ → ℝ} {s : ℕ → ℕ}

theorem Tame.near (h : Tame n V0 (Ici k0) I0 (I0+W) T θ y x) (hn : Near n (slack D n) τ x) (hI : I0+W ≤ n)
    (he : ∀ k v : ℕ, v ≤ n → (v ≤ 2^k*V0 ∨ k = 0 ∧ v ≤ W) → slack D n v ≤ θ*T*(5/3)^k) :
    Tame n V0 (Ici k0) I0 (I0+W) T (2*θ) y τ := by
  refine ⟨fun i i0 i1 => ?_, fun k hk v hv hvn => ?_, fun k hk v hv hv0 => ?_⟩
  · have a1 := hn I0 (i-I0) (by omega)
    rw [Nat.add_sub_cancel' i0] at a1
    have a2 := abs_le.mp (a1.trans (he 0 (i-I0) (by omega) (Or.inr ⟨rfl, by omega⟩)))
    have a3 := abs_le.mp (h.shape i i0 i1)
    rw [pow_zero, mul_one] at a2
    rw [abs_le]; constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]
  · have a2 := abs_le.mp ((hn (I0+W) v hvn).trans (he k v (by omega) (Or.inl hv)))
    have a3 := abs_le.mp (h.right k hk v hv hvn)
    rw [abs_le]; constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]
  · have a1 := hn (I0-v) v (by omega)
    rw [Nat.sub_add_cancel hv0] at a1
    have a2 := abs_le.mp (a1.trans (he k v (by omega) (Or.inl hv)))
    have a3 := abs_le.mp (h.left k hk v hv hv0)
    rw [abs_le]; constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]

theorem Many.near (h : Many n V0 k0 W T θ y s m z x) (hn : Near n (slack D n) τ x) (hI : ∀ j < m, s j+W ≤ n)
    (he : ∀ k v : ℕ, v ≤ n → (v ≤ 2^k*V0 ∨ k = 0 ∧ v ≤ W) → slack D n v ≤ θ*T*(5/3)^k) :
    Many n V0 k0 W T (2*θ) y s m z τ := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, h2, fun j hj => (h3 j hj).near hn (hI j (Finset.mem_range.mp (h1 hj))) he⟩

end GreedyFew

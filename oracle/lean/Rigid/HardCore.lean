module

public import Rigid.HardChain
import CountClt.PiecesZone
import CountClt.PiecesLower
import Mathlib.Tactic

/-!
# The core of a critical point

`core_cuts`: let z be a critical point of order α inside of (0,1). If the minimizers have a knot on
each side of z at a small constant distance, then they have knots on both sides at a distance of
order ρ ≥ c n^(-1/4), and the number of bins in between has moments of the order
n^(1/2-1/(12+6α)). The zones have radius ϑ₀/2^j, and the last j is the greatest one with
2^j ≤ n^(1/(4+2α)).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount OracleCount.CLT
  OracleCount.GeneralPilot OracleCount.AlmostSure
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid

variable {f φ : ℝ → ℝ} {n N : ℕ} {w : Batch} {t s c d p q z α : ℝ}

/-- Two knots around z in the zone of radius ρ, with few bins in between. -/
def CoreKnots (f : ℝ → ℝ) (n : ℕ) (z ρ : ℝ) (w : Batch) : Prop :=
  ∃ u v, u ∈ Ioo (z - ρ/2) (z - 3/8*ρ) ∧ v ∈ Ioo (z + 3/8*ρ) (z + ρ/2) ∧
    AllHave f n 0 1 w u ∧ AllHave f n 0 1 w v ∧ winHi f n u v w ≤ winHi f n (z-ρ) (z+ρ) w

/-- Knots in the outer zone give knots in the core. -/
def CoreStep (f : ℝ → ℝ) (n : ℕ) (z ϑ ρ : ℝ) (w : Batch) : Prop :=
  ∀ u₀ ∈ Icc (z - ϑ) (z - ϑ/2), ∀ v₀ ∈ Icc (z + ϑ/2) (z + ϑ), AllHave f n 0 1 w u₀ →
    AllHave f n 0 1 w v₀ → CoreKnots f n z ρ w

theorem core_step (hf : Continuous f) (hn : 0 < n) {ϑ : ℝ} (hϑ : 0 < ϑ) (h0 : ϑ < z)
    (h1 : ϑ < 1 - z) {J : ℕ} (hc : ∀ j ≤ J, ZoneCuts f n z (ϑ/2^j) w) :
    CoreStep f n z ϑ (ϑ/2^J) w := by
  intro u₀ hu v₀ hv hu' hv'
  have hr (j : ℕ) : 0 < ϑ/2^j := by positivity
  obtain ⟨u, v, h3, h4, h5, h6⟩ := chain hf hn (r := fun j => ϑ/2^j) hr
    (fun j => by rw [pow_succ]; field_simp) (by simpa using h0) (by simpa using h1) hc
    (by simpa using hu) (by simpa using hv) hu' hv' le_rfl
  have hJ := hr J
  refine ⟨u, v, h3.1, h4.1, h5, h6, ?_⟩
  exact hi_le hf hn (by linarith [h3.1.1]) (by linarith [h3.1.2, h4.1.1]) (by linarith [h4.1.2])
    (h3.2 _ _ le_rfl (by linarith) (by linarith) le_rfl)
    (h4.2 _ _ (by linarith [h3.1.1]) (by linarith [h3.1.2]) (by linarith) le_rfl)

/-- **The core of a critical point.** -/
theorem core_cuts (hr : Regular f) (hz : CritAt f z α) : ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ ∀ ϑ : ℝ, 0 < ϑ →
    ϑ ≤ ϑ₁ → ϑ < z → ϑ < 1 - z → ∃ M : ℕ → ℝ, ∀ q : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ ρ : ℝ, ϑ*(n:ℝ)^(-(1/4):ℝ) ≤ ρ ∧ ρ ≤ ϑ ∧
        Moments (poissonSample (densLaw f) n) (winHi f n (z-ρ) (z+ρ))
          (fun q => M q * ((n:ℝ)^(1/2-1/(12+6*α)))^q) ∧
        (poissonSample (densLaw f) n).real {w | ¬ CoreStep f n z ϑ ρ w} ≤ ((n:ℝ)^q)⁻¹ := by
  obtain ⟨ϑ₁, hϑ₁, h⟩ := exists_shell_density hr hz
  have hα : 0 < α := hz.2.1
  have hv : 0 < f z := hr.pos z hz.1
  refine ⟨ϑ₁, hϑ₁, fun ϑ hϑ hle hz0 hz1 => ?_⟩
  obtain ⟨S, κ, Λ, hκ, hΛ, h⟩ := h ϑ hϑ hle
  obtain ⟨b, C, c, hb, hC, hc, hrow⟩ := exists_zoom_row (lo := 1/4) (hi := 7/4) (S := S)
    (by norm_num) (by norm_num) hκ hΛ
  obtain ⟨N₀, hrow⟩ := eventually_atTop.mp hrow
  have he : 0 < 1/(12+6*α) := by positivity
  have hK : 0 < f z*ϑ/16 := by positivity
  set K := f z*ϑ*2^(1+α/3)
  refine ⟨fun q => (2*K)^q * |envCell (1/4) (7/4) S 1 q|, fun q => ?_⟩
  have := hr.h1.prob
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(1/(12+6*α))) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop N₀,
    hpow.eventually_ge_atTop (b/(f z*ϑ/16)), hpow.eventually_ge_atTop (1/(f z*ϑ/16)),
    exp_small (2*C) hc hK he q] with n hn8 hnN hb1 hb2 hexp
  rw [div_le_iff₀ hK, mul_comm] at hb1 hb2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hnp : 0 < n := by omega
  set E := (n:ℝ)^(1/(12+6*α))
  -- the last zone
  have hγ : 0 < 1/(4+2*α) := by positivity
  have hγ1 : 1/(4+2*α) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near (Real.one_le_rpow hn1 hγ.le) (one_lt_two (α := ℝ))
  have hJ3 : (2:ℝ)^J ≤ (n:ℝ)^(1/4:ℝ) :=
    hJ1.trans (Real.rpow_le_rpow_of_exponent_le hn1 hγ1)
  have hr0 (j : ℕ) : 0 < ϑ/2^j := by positivity
  have hr1 (j : ℕ) : ϑ/2^j ≤ ϑ := div_le_self hϑ.le (one_le_pow₀ one_le_two)
  -- the zones
  have zone (j : ℕ) (hj : j ≤ J) : ∃ φ, Tame φ S ∧
      KinkedAt φ κ Λ {y | f z/shellM α j*(ϑ/2^(j+2)) ≤ |y - 1/2|} ∧
      Zoomed f φ n (shellM α j*n) (1/2 - f z/shellM α j*z) (f z/shellM α j) (z-ϑ/2^j) (z+ϑ/2^j) ∧
      n ≤ shellM α j*n ∧
      f z*ϑ/2*E ≤ ((shellM α j*n:ℕ):ℝ)^(1/3:ℝ)*(f z/shellM α j*(ϑ/2^j)) := by
    obtain ⟨⟨φ, h1, h2, h3⟩, -⟩ := h j
    have h4 := h3 n hnp
    have e1 : zl z (ϑ/2^j) = z - ϑ/2^j := max_eq_right (by linarith [hr1 j])
    have e2 : zr z (ϑ/2^j) = z + ϑ/2^j := min_eq_right (by linarith [hr1 j])
    rw [e1, e2] at h4
    have h5 : (2:ℝ)^j ≤ (n:ℝ)^(1/(4+2*α)) := le_trans (by gcongr; exact one_le_two) hJ1
    obtain ⟨u1, -, -, u4, -⟩ := shell_units hα hv hϑ (by omega) h5 rfl rfl rfl rfl
    exact ⟨φ, h1, h2, h4, u1, u4⟩
  -- one side
  have side (j : ℕ) (hj : j ≤ J) (p q : ℝ) (hp : z - ϑ/2^j ≤ p) (hq : q ≤ z + ϑ/2^j)
      (hpq : q - p = ϑ/2^j/8) (hfar : ∀ x ∈ Icc p q, ϑ/2^j/4 ≤ |x - z|) :
      (poissonSample (densLaw f) n).real
        {w | ¬ ∃ τ, LocalCut f n w (z-ϑ/2^j) (z+ϑ/2^j) p q τ} ≤
        C*Real.exp (-(c*√(f z*ϑ/16*E))) := by
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := zone j hj
    have hs := h3.pos
    have h6 : f z*ϑ/16*E ≤ ((shellM α j*n:ℕ):ℝ)^(1/3:ℝ)*(f z/shellM α j*(q-p)) := by
      rw [hpq]; linarith
    refine (hrow _ (hnN.trans h4) f φ n _ _ _ _ _ h3 hr.h1 h1.bounds h1.cont h1.h1 h2 p q hp
      (by linarith [hr0 j]) hq (fun y hy => ?_) (hb1.trans h6)).trans (by gcongr)
    set s := f z/shellM α j
    have hx : (y - (1/2 - s*z))/s ∈ Icc p q := by
      constructor
      · rw [le_div_iff₀ hs]; linarith [hy.1]
      · rw [div_le_iff₀ hs]; linarith [hy.2]
    have h7 := hfar _ hx
    have h8 : y - 1/2 = s*((y - (1/2 - s*z))/s - z) := by field_simp; ring
    change s*(ϑ/2^(j+2)) ≤ |y - 1/2|
    rw [h8, abs_mul, abs_of_pos hs]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h7) hs.le
    rw [pow_add]; field_simp; norm_num
  refine ⟨ϑ/2^J, ?_, hr1 J, ?_, ?_⟩
  · rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    gcongr
  · obtain ⟨φ, h1, h2, h3, h4, h5⟩ := zone J le_rfl
    obtain ⟨-, -, -, -, u5⟩ := shell_units hα hv hϑ (by omega) hJ1 rfl rfl rfl rfl
    have u5 := u5 hJ2
    have hT8 : (2:ℝ) ≤ ((shellM α J*n:ℕ):ℝ)^(1/3:ℝ) := by
      calc (2:ℝ) = (8:ℝ)^(1/3:ℝ) := by
            rw [show (8:ℝ) = 2^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn8.trans h4) (by norm_num)
    have e : z + ϑ/2^J - (z - ϑ/2^J) = 2*(ϑ/2^J) := by ring
    have hsr : 0 < f z/shellM α J*(ϑ/2^J) := mul_pos h3.pos (hr0 J)
    refine (hi_moments h3 hr.cont hr.h1 h1.bounds h1.cont h1.h1 rfl (by linarith) (by nlinarith)
      (by linarith [hr0 J]) ?_).weaken fun q => ?_
    · rw [e]
      have : 1 ≤ f z*ϑ/2*E := by linarith
      nlinarith
    · rw [e]
      set T := ((shellM α J*n:ℕ):ℝ)^(1/3:ℝ)
      have k1 : T^2*(f z/shellM α J*(2*(ϑ/2^J))) = 2*(T^2*(f z/shellM α J*(ϑ/2^J))) := by ring
      have k2 : 0 ≤ T^2*(f z/shellM α J*(ϑ/2^J)) := mul_nonneg (sq_nonneg T) hsr.le
      rw [k1]
      calc _ ≤ (2*(T^2*(f z/shellM α J*(ϑ/2^J))))^q * |envCell (1/4) (7/4) S 1 q| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (by linarith) q)
        _ ≤ (2*(K*(n:ℝ)^(1/2-1/(12+6*α))))^q * |envCell (1/4) (7/4) S 1 q| :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) q)
              (abs_nonneg _)
        _ = _ := by rw [← mul_assoc, mul_pow]; ring
  · -- all zones
    refine le_trans ?_ hexp
    let F₁ (j : ℕ) : Set Batch :=
      {w | ¬ ∃ τ, LocalCut f n w (z-ϑ/2^j) (z+ϑ/2^j) (z-ϑ/2^j/2) (z-3/8*(ϑ/2^j)) τ}
    let F₂ (j : ℕ) : Set Batch :=
      {w | ¬ ∃ τ, LocalCut f n w (z-ϑ/2^j) (z+ϑ/2^j) (z+3/8*(ϑ/2^j)) (z+ϑ/2^j/2) τ}
    have h1 : {w | ¬ CoreStep f n z ϑ (ϑ/2^J) w} ⊆ ⋃ j ∈ Finset.range (J+1), F₁ j ∪ F₂ j := by
      intro w hw
      by_contra hnot
      refine hw (core_step hr.cont hnp hϑ hz0 hz1 fun j hj => ?_)
      have hj' : j ∈ Finset.range (J+1) := Finset.mem_range.mpr (by omega)
      exact ⟨by_contra fun h => hnot (mem_biUnion hj' (.inl h)),
        by_contra fun h => hnot (mem_biUnion hj' (.inr h))⟩
    refine (measureReal_mono h1 (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    set X := Real.exp (-(c*√(f z*ϑ/16*E)))
    have hX : 0 < X := Real.exp_pos _
    have h2 (j) (hj : j ∈ Finset.range (J+1)) :
        (poissonSample (densLaw f) n).real (F₁ j ∪ F₂ j) ≤ 2*C*X := by
      have hj : j ≤ J := by have := Finset.mem_range.mp hj; omega
      have h0 := hr0 j
      refine (measureReal_union_le _ _).trans ?_
      have h3 := side j hj (z-ϑ/2^j/2) (z-3/8*(ϑ/2^j)) (by linarith) (by linarith) (by ring)
        fun x hx => by rw [abs_sub_comm]; exact le_abs.mpr (.inl (by linarith [hx.2]))
      have h4 := side j hj (z+3/8*(ϑ/2^j)) (z+ϑ/2^j/2) (by linarith) (by linarith) (by ring)
        fun x hx => le_abs.mpr (.inl (by linarith [hx.1]))
      calc _ ≤ C*X + C*X := add_le_add h3 h4
        _ = _ := by ring
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h5 : ((J+1:ℕ):ℝ) ≤ n := by
      have h6 : ((J+1:ℕ):ℝ) ≤ 2^J := by exact_mod_cast Nat.lt_two_pow_self
      refine h6.trans (hJ3.trans ?_)
      calc (n:ℝ)^(1/4:ℝ) ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = n := Real.rpow_one _
    calc _ ≤ (n:ℝ)*(2*C*X) := by gcongr
      _ = _ := by ring

end Rigid

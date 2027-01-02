import ScanCount.Plan
import Mathlib.Tactic

/-! # A plan with a given number of bins -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {c F K : ℝ}

theorem ps_pos {ε p v : ℝ} (hF : 0 < F) (hε : 0 < ε) (hp : F/2 + ε ≤ p) (hv : v ≤ F) : 0 < ps p v := by
  unfold ps
  rcases le_total v p with h | h
  · rw [max_eq_right (by linarith)]; linarith
  · rw [max_eq_left (by linarith)]; linarith

/-- The number of bins per unit of the optimal plan at price p. -/
def total (J : ℕ) (ε : ℝ) (α v : ℕ → ℝ) (p : ℝ) : ℝ :=
  mid J fun j => wide (α j) (ps p (v j)) + ramp ε p (v j)*wide (α j) (ps p (v j))

theorem total_cont {J : ℕ} {ε P : ℝ} {α v : ℕ → ℝ} (hF : 0 < F) (hε : 0 < ε) (hv : ∀ j < J, v j ≤ F) :
    ContinuousOn (total J ε α v) (Icc (F/2+ε) P) := by
  unfold total mid
  refine continuousOn_finsetSum _ fun j hj => continuousOn_const.mul ?_
  have h1 : ContinuousOn (fun p => wide (α j) (ps p (v j))) (Icc (F/2+ε) P) := by
    unfold wide
    refine ContinuousOn.rpow_const (continuousOn_const.div ?_ fun p hp =>
      (ps_pos hF hε hp.1 (hv j (Finset.mem_range.mp hj))).ne') fun p _ => Or.inr (by norm_num)
    have : Continuous fun p => ps p (v j) := by unfold ps; fun_prop
    exact this.continuousOn
  have h2 : Continuous fun p => ramp ε p (v j) := by unfold ramp; fun_prop
  exact h1.add (h2.continuousOn.mul h1)

/-- Cells on which the slope and the density hardly change. -/
theorem Reg.cells (h : Reg f g c F K) {A P η ε₁ : ℝ} (hA : K^2/12 + 1 ≤ A) (hη : 0 < η) (hε : 0 < ε₁) :
    ∃ J : ℕ, 0 < J ∧ ∃ ζ > 0, ∃ α v : ℕ → ℝ,
      (∀ j < J, ∀ x ∈ Icc ((j:ℝ)/J) (((j+1:ℕ):ℝ)/J), g x^2/12 + ζ ≤ α j) ∧
      (∀ j < J, ∀ x ∈ Icc ((j:ℝ)/J) (((j+1:ℕ):ℝ)/J), v j ≤ f x) ∧
      (∀ j < J, 0 ≤ v j ∧ v j ≤ F ∧ 0 < α j ∧ α j ≤ A) ∧ (∃ i < J, F - ε₁ ≤ v i) ∧
      ∀ p, F ≤ 2*p → p ≤ P → (∀ j < J, 0 ≤ ps p (v j)) →
        mid J (fun j => psi (α j) (ps p (v j))) ≤ curve f g p + η := by
  have hK := h.K_pos
  obtain ⟨δ, hδ, h1⟩ := psi_unif A P hη
  set ζ := min (1/2) (δ/3) with hζ
  have hζ0 : 0 < ζ := by positivity
  set z := min c (min (δ/2) (ε₁/2)) with hz
  have hz0 : 0 < z := by have := h.c_pos; positivity
  obtain ⟨ρ, hρ, h2⟩ := h.unif (show 0 < 6*ζ/K by positivity)
  obtain ⟨J, hJ⟩ := exists_nat_gt (max (1/ρ) (K/z))
  have hJ1 : 1/ρ < J := (le_max_left _ _).trans_lt hJ
  have hJ2 : K/z < J := (le_max_right _ _).trans_lt hJ
  have hJR : (0:ℝ) < J := lt_trans (by positivity) hJ1
  have hJ0 : 0 < J := by exact_mod_cast hJR
  have k1 : 1/(J:ℝ) ≤ ρ := by rw [div_le_iff₀ hJR]; rw [div_lt_iff₀ hρ] at hJ1; linarith
  have k2 : K*(1/(J:ℝ)) ≤ z := by
    rw [mul_one_div, div_le_iff₀ hJR]; rw [div_lt_iff₀ hz0] at hJ2; linarith
  have hx0 : ∀ j < J, (j:ℝ)/J ∈ Icc (0:ℝ) 1 := fun j hj => cell_mem hj ⟨le_rfl, by gcongr; exact_mod_cast Nat.le_succ j⟩
  have hdist : ∀ j < J, ∀ x ∈ Icc ((j:ℝ)/J) (((j+1:ℕ):ℝ)/J), |x - (j:ℝ)/J| ≤ 1/J := fun j _ x hx => by
    have : ((j+1:ℕ):ℝ)/J = (j:ℝ)/J + 1/J := by push_cast; ring
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, show 0 < 1/(J:ℝ) by positivity]
  have hf : ∀ j < J, ∀ x ∈ Icc ((j:ℝ)/J) (((j+1:ℕ):ℝ)/J), |f x - f ((j:ℝ)/J)| ≤ z := fun j hj x hx =>
    ((h.lip (cell_mem hj hx) (hx0 j hj)).trans (mul_le_mul_of_nonneg_left (hdist j hj x hx) hK.le)).trans k2
  have hg : ∀ j < J, ∀ x ∈ Icc ((j:ℝ)/J) (((j+1:ℕ):ℝ)/J), |g x^2/12 - g ((j:ℝ)/J)^2/12| ≤ ζ := fun j hj x hx => by
    have m1 := h2 x (cell_mem hj hx) _ (hx0 j hj) ((hdist j hj x hx).trans k1)
    have m2 := h.slope x (cell_mem hj hx)
    have m3 := h.slope _ (hx0 j hj)
    have e : g x^2/12 - g ((j:ℝ)/J)^2/12 = (g x - g ((j:ℝ)/J))*(g x + g ((j:ℝ)/J))/12 := by ring
    rw [e, abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 12 by norm_num)]
    have m4 : |g x + g ((j:ℝ)/J)| ≤ 2*K := (abs_add_le _ _).trans (by linarith)
    calc _ ≤ (6*ζ/K)*(2*K)/12 := by gcongr
      _ = ζ := by field_simp; norm_num
  have z1 : z ≤ c := min_le_left _ _
  have z2 : z ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have z3 : z ≤ ε₁/2 := (min_le_right _ _).trans (min_le_right _ _)
  have ζ1 : ζ ≤ 1/2 := min_le_left _ _
  have ζ2 : ζ ≤ δ/3 := min_le_right _ _
  have hAj : ∀ j < J, g ((j:ℝ)/J)^2/12 + 2*ζ ≤ A := fun j hj => by
    have := abs_le.mp (h.slope _ (hx0 j hj))
    have := sq_le_sq' (by linarith [this.1]) this.2
    linarith
  refine ⟨J, hJ0, ζ, hζ0, fun j => g ((j:ℝ)/J)^2/12 + 2*ζ, fun j => f ((j:ℝ)/J) - z,
    fun j hj x hx => by linarith [(abs_le.mp (hg j hj x hx)).2],
    fun j hj x hx => by linarith [(abs_le.mp (hf j hj x hx)).1],
    fun j hj => ⟨by linarith [h.low _ (hx0 j hj)], by linarith [h.high _ (hx0 j hj)], by positivity, hAj j hj⟩, ?_, ?_⟩
  · obtain ⟨x, hx, hxF⟩ := h.top
    rcases hx.2.eq_or_lt with h' | h'
    · refine ⟨J-1, by omega, ?_⟩
      have := (abs_le.mp (hf (J-1) (by omega) x ⟨by rw [h', div_le_one hJR]; exact_mod_cast Nat.sub_le _ _, by
        rw [h', Nat.sub_add_cancel hJ0, div_self hJR.ne']⟩)).2
      linarith
    · have hlt : ⌊x*J⌋₊ < J := (Nat.floor_lt (by have := hx.1; positivity)).mpr (by nlinarith)
      refine ⟨⌊x*J⌋₊, hlt, ?_⟩
      have := (abs_le.mp (hf _ hlt x ⟨by rw [div_le_iff₀ hJR]; exact Nat.floor_le (by have := hx.1; positivity),
        by rw [le_div_iff₀ hJR]; push_cast; exact (Nat.lt_floor_add_one _).le⟩)).2
      linarith
  · intro p hp hP hs
    rw [curve, ← cell_sum hJ0 (h.phi_cont p), show η = mid J (fun _ => η) from (mid_const hJ0 η).symm, mid,
      mid, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    have e : ((j+1:ℕ):ℝ)/J - (j:ℝ)/J = 1/J := by push_cast; ring
    have hle : (j:ℝ)/J ≤ ((j+1:ℕ):ℝ)/J := by have : 0 < 1/(J:ℝ) := by positivity
                                             linarith
    have m1 := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const (c := psi (g ((j:ℝ)/J)^2/12 + 2*ζ) (ps p (f ((j:ℝ)/J) - z)) - η))
      (h.phi_int p (hx0 j hj) (cell_mem hj ⟨hle, le_rfl⟩)) fun x hx => by
        have n1 := abs_le.mp (hg j hj x hx)
        have n2 := abs_le.mp (hf j hj x hx)
        have hx1 := cell_mem hj hx
        have n3 := abs_le.mp (h.slope x hx1)
        have n4 := sq_le_sq' (by linarith [n3.1]) n3.2
        have n5 := (abs_le.mp (h1 (g ((j:ℝ)/J)^2/12 + 2*ζ) (g x^2/12) (ps p (f ((j:ℝ)/J) - z)) (ps p (f x))
          (by positivity) (by positivity) (hs j hj) (ps_nonneg hp (h.high x hx1) h.F_pos) (hAj j hj)
          (by linarith) ((ps_le _ _).trans hP) ((ps_le _ _).trans hP)
          (abs_le.mpr ⟨by linarith [n1.1, n1.2], by linarith [n1.1, n1.2]⟩)
          ((ps_lip _ _ _).trans (abs_le.mpr ⟨by linarith [n2.1, n2.2], by linarith [n2.1, n2.2]⟩)))).2
        change _ ≤ psi _ _
        linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, e] at m1
    linarith

/-- **A plan for every number of bins.** -/
theorem Reg.exists_plan (h : Reg f g c F K) {δ M η : ℝ} (hδ : 0 < δ) (hM : δ ≤ M) (hη : 0 < η) :
    ∃ P, F ≤ P ∧ ∃ J : ℕ, 0 < J ∧ ∃ ζ > 0, ∀ κ, δ ≤ κ → κ ≤ M → ∃ p, F ≤ 2*p ∧ p ≤ P ∧
      ∃ α v u y, Plan f g J α v u y ζ ∧ mid J (fun j => u j + y j) = κ ∧
        mid J (fun j => α j/u j^2) ≤ P*M ∧
        mid J (fun j => α j/u j^2) - mid J (fun j => v j*y j) ≤ curve f g p - p*κ + η := by
  have hF := h.F_pos
  have hM0 : 0 < M := hδ.trans_le hM
  set ε := min (η/(4*M)) (F/4) with hε
  have hε0 : 0 < ε := by positivity
  have hεM : ε*M ≤ η/4 := by
    calc ε*M ≤ η/(4*M)*M := by gcongr; exact min_le_left _ _
      _ = η/4 := by field_simp
  have hεF : ε ≤ F/4 := min_le_right _ _
  set A := K^2/12 + 1 with hA
  have hA0 : 0 < A := by positivity
  set P := F + 2*A/δ^3 with hP
  have hP1 : 2*A/δ^3 ≤ P := by linarith
  have hPF : F ≤ P := by have : 0 < 2*A/δ^3 := by positivity
                         linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨J, hJ, ζ, hζ, α, v, a1, a2, a3, ⟨i, hi, hiv⟩, a4⟩ := h.cells (P := P) (le_refl A)
    (show 0 < η/4 by positivity) hε0
  refine ⟨P, hPF, J, hJ, ζ, hζ, fun κ hκ1 hκ2 => ?_⟩
  have hJR : (0:ℝ) < J := by exact_mod_cast hJ
  have hsp : ∀ p, F/2 + ε ≤ p → ∀ j < J, 0 < ps p (v j) := fun p hp j hj => ps_pos hF hε0 hp (a3 j hj).2.1
  -- at price p the plan is optimal
  have opt : ∀ p, F/2 + ε ≤ p → p ≤ P → total J ε α v p ≤ κ →
      mid J (fun j => α j/wide (α j) (ps p (v j))^2) ≤ P*M/2 ∧
      mid J (fun j => α j/wide (α j) (ps p (v j))^2) -
        mid J (fun j => v j*(ramp ε p (v j)*wide (α j) (ps p (v j)))) ≤
        curve f g p - p*total J ε α v p + η/2 := by
    intro p hp hpP ht
    have hwd : mid J (fun j => wide (α j) (ps p (v j))) ≤ κ := by
      refine le_trans (mid_mono fun j hj => ?_) ht
      exact le_add_of_nonneg_right (mul_nonneg (ramp_mem _ _ _).1 (wide_opt (a3 j hj).2.2.1 (hsp p hp j hj)).1.le)
    constructor
    · have m1 : mid J (fun j => α j/wide (α j) (ps p (v j))^2) ≤ mid J (fun j => P/2*wide (α j) (ps p (v j))) := by
        refine mid_mono fun j hj => ?_
        obtain ⟨o1, _, o3⟩ := wide_opt (a3 j hj).2.2.1 (hsp p hp j hj)
        rw [o3]
        have := mul_le_mul_of_nonneg_right ((ps_le p (v j)).trans hpP) o1.le
        linarith
      rw [mid_mul] at m1
      have : P/2*mid J (fun j => wide (α j) (ps p (v j))) ≤ P/2*M := by gcongr; linarith
      linarith
    · have m1 := mid_mono fun j hj => cell_cost (ε := ε) (a3 j hj).2.2.1 hε0 (hsp p hp j hj)
      have e1 : mid J (fun j => α j/wide (α j) (ps p (v j))^2 - v j*(ramp ε p (v j)*wide (α j) (ps p (v j)))) =
          mid J (fun j => α j/wide (α j) (ps p (v j))^2) -
            mid J (fun j => v j*(ramp ε p (v j)*wide (α j) (ps p (v j)))) := by
        simp only [mid, mul_sub, Finset.sum_sub_distrib]
      have e2 : mid J (fun j => psi (α j) (ps p (v j)) -
          p*(wide (α j) (ps p (v j)) + ramp ε p (v j)*wide (α j) (ps p (v j))) + ε*wide (α j) (ps p (v j))) =
          mid J (fun j => psi (α j) (ps p (v j))) - p*total J ε α v p +
            ε*mid J (fun j => wide (α j) (ps p (v j))) := by
        rw [mid_add, mid_mul, total]
        congr 1
        simp only [mid, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, e2] at m1
      have m2 := a4 p (by linarith) hpP fun j hj => (hsp p hp j hj).le
      have m3 : ε*mid J (fun j => wide (α j) (ps p (v j))) ≤ ε*M := by gcongr; linarith
      linarith
  have hplan : ∀ p, F/2 + ε ≤ p → Plan f g J α v (fun j => wide (α j) (ps p (v j)))
      (fun j => ramp ε p (v j)*wide (α j) (ps p (v j))) ζ := fun p hp =>
    have ho := fun j hj => (wide_opt (a3 j hj).2.2.1 (hsp p hp j hj)).1
    ⟨a1, a2, fun j hj => (a3 j hj).1, ho, fun j hj => mul_nonneg (ramp_mem _ _ _).1 (ho j hj).le,
      fun j hj => mul_le_of_le_one_left (ho j hj).le (ramp_mem _ _ _).2⟩
  have hPM : P*M/2 ≤ P*M := by have : 0 < P*M := by positivity
                               linarith
  rcases le_total κ (total J ε α v (F/2+ε)) with hc | hc
  · -- the number of bins falls continuously in the price
    have hlow : total J ε α v P ≤ κ := by
      refine le_trans ?_ hκ1
      rw [← mid_const hJ δ]
      refine mid_mono fun j hj => ?_
      have hr : ramp ε P (v j) = 0 := by
        unfold ramp
        exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
          (by linarith [(a3 j hj).2.1]) hε0.le))
      rw [hr, zero_mul, add_zero]
      have hs : ps P (v j) = P := by unfold ps; rw [max_eq_right (by linarith [(a3 j hj).2.1])]; ring
      rw [hs]
      have h1 : 2*α j/P ≤ δ^3 := by
        rw [div_le_iff₀ (by positivity)] at hP1 ⊢
        linarith [(a3 j hj).2.2.2]
      calc wide (α j) P ≤ (δ^3)^(1/3:ℝ) := by
            unfold wide
            exact Real.rpow_le_rpow (by have := (a3 j hj).2.2.1; positivity) h1 (by norm_num)
        _ = δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
    obtain ⟨p, hp, hpe⟩ := intermediate_value_Icc' (show F/2+ε ≤ P by linarith)
      (total_cont (α := α) (P := P) hF hε0 fun j hj => (a3 j hj).2.1) ⟨hlow, hc⟩
    obtain ⟨o1, o2⟩ := opt p hp.1 hp.2 hpe.le
    refine ⟨p, by linarith [hp.1], hp.2, α, v, _, _, hplan p hp.1, hpe, by linarith, ?_⟩
    rw [hpe] at o2; linarith
  · -- more bins: put them at the highest cell
    set p := F/2 + ε with hp
    obtain ⟨o1, o2⟩ := opt p le_rfl (by linarith) hc
    set N := total J ε α v p with hN
    set u := fun j => wide (α j) (ps p (v j)) with hu
    set y := fun j => ramp ε p (v j)*wide (α j) (ps p (v j)) with hy
    set t := (κ - N)/2 with ht
    have ht0 : 0 ≤ t := by linarith
    have hN0 : 0 ≤ N := by
      rw [hN, total, ← mid_const hJ 0]
      exact mid_mono fun j hj => add_nonneg ((hplan p le_rfl).u_pos j hj).le ((hplan p le_rfl).y_nonneg j hj)
    set z := fun j => if j = i then (J:ℝ)*t else 0 with hz
    have hz0 : ∀ j, 0 ≤ z j := fun j => by simp only [hz]; split_ifs <;> positivity
    have hzm : mid J z = t := mid_single hJ hi t
    have hq := hplan p le_rfl
    refine ⟨p, by linarith, by linarith, α, v, fun j => u j + z j, fun j => y j + z j,
      ⟨a1, a2, fun j hj => (a3 j hj).1, fun j hj => add_pos_of_pos_of_nonneg (hq.u_pos j hj) (hz0 j),
        fun j hj => add_nonneg (hq.y_nonneg j hj) (hz0 j), fun j hj => add_le_add_left (hq.y_le j hj) _⟩, ?_, ?_, ?_⟩
    · have : (fun j => u j + z j + (y j + z j)) = fun j => (u j + y j) + 2*z j := by funext j; ring
      rw [this, mid_add, mid_mul, hzm]
      change N + 2*t = κ
      rw [ht]; ring
    · refine le_trans (mid_mono fun j hj => ?_) (o1.trans hPM)
      have := (a3 j hj).2.2.1
      have := hq.u_pos j hj
      have := hz0 j
      gcongr
      linarith
    · have m1 : mid J (fun j => α j/(u j + z j)^2) ≤ mid J (fun j => α j/u j^2) := by
        refine mid_mono fun j hj => ?_
        have := (a3 j hj).2.2.1
        have := hq.u_pos j hj
        have := hz0 j
        gcongr
        linarith
      have m2 : mid J (fun j => v j*(y j + z j)) = mid J (fun j => v j*y j) + v i*t := by
        have : (fun j => v j*(y j + z j)) = fun j => v j*y j + v i*z j := by
          funext j; simp only [hz]; split_ifs with hj
          · rw [hj]; ring
          · ring
        rw [this, mid_add, mid_mul, hzm]
      rw [m2]
      have m3 : (F-ε)*t ≤ v i*t := by gcongr
      have m4 : p*κ = p*N + 2*p*t := by rw [ht]; ring
      have m5 : 2*p*t = (F-ε)*t + 3*ε*t := by rw [hp]; ring
      have m6 : ε*t*3 ≤ η/4*(3/2) := by
        have : t ≤ M/2 := by linarith
        have : ε*t ≤ ε*(M/2) := by gcongr
        linarith
      linarith

end OracleCount.ScanCount

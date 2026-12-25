module

public import TameBins.CriticalHighEx
import Mathlib.Tactic

/-!
# The profile where there are many observations

Lemma 7 of `oracle/notes/contents-critical.md`. In the example density with index `5/4` the places
with `lam < n x f(x) < b` are a row of cells up to a short strip. The law of the row and the law of
`IsProfile` give the mean of `ρ k` over `(lam, b)`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
namespace High
open OracleCount OracleCount.SharpCount TameBins.Sparse.Ends TameBins.Sparse Row CritShape
open Real (exp log)
open Rho (ex spot far avg)

variable {n k : ℕ} {S : Set ℝ} {s v w x b lam M ζ η : ℝ}

/-- The sum of a row, compared with the observations between two places. -/
theorem row_weight (hs : 1 < s) (hn : 1 ≤ n) (h0 : 0 < lam) (h1 : lam < b) (h : b ≤ n * (s - 1))
    (hS : MeasurableSet S) (hsub : S ⊆ Icc (spot s n b) (spot s n lam)) (hζ : 0 < ζ)
    (ho : ∀ x ∈ S, 1 ≤ order (ex s) (fun x => |x|) x ∧ order (ex s) (fun x => |x|) x ≤ 1 + ζ) :
    b ^ (-(1 / 3) : ℝ) * (n * ∫ x in S, ex s x) ≤ weightOf (ex s) n S ∧
      weightOf (ex s) n S ≤ (1 + ζ) * lam ^ (-(1 / 3) : ℝ) * (n * ∫ x in S, ex s x) := by
  have hb : 0 < b := h0.trans h1
  refine weight_between (Rho.density_ex hs) hS fun x hx => ?_
  obtain ⟨g1, g2, g3⟩ := strength_mem hs hn h0 h1 h (hsub hx)
  obtain ⟨o1, o2⟩ := ho x hx
  have hf := Rho.ex_pos hs g1
  have hst := h0.trans_le g2
  rw [rate_eq hn (Rho.facts g1).1 hf, mul_comm (b ^ _), mul_comm ((1 + ζ) * _)]
  have h3 : 0 ≤ (n : ℝ) * ex s x := by positivity
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ h3
    rw [Real.rpow_neg hb.le, ← Real.inv_rpow hb.le, ← one_div]
    exact Real.rpow_le_rpow (by positivity) (div_le_div₀ (by linarith) o1 hst g3) (by norm_num)
  · refine mul_le_mul_of_nonneg_left ?_ h3
    calc _ ≤ ((1 + ζ) / lam) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity)
          (div_le_div₀ (by linarith) o2 h0 g2) (by norm_num)
      _ = (1 + ζ) ^ (1 / 3 : ℝ) * lam ^ (-(1 / 3) : ℝ) := by
          rw [Real.div_rpow (by linarith) h0.le, Real.rpow_neg h0.le, div_eq_mul_inv]
      _ ≤ _ := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
            (Real.rpow_one _)

theorem log_spot_top (hs : 1 < s) (hb : 0 < b) :
    Tendsto (fun n : ℕ => log (spot s n b)) atTop atTop := by
  have h1 := (tendsto_rpow_atTop (show 0 < 1 / s by positivity)).comp
    (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.2 hs)).atTop_div_const hb)
  refine h1.congr fun n => ?_
  rw [spot, Real.log_exp]; rfl

/-- **The row between two places.** `S` is the row, `R` is the rest, and `A` and `L` are the numbers
of bins and of observations. -/
theorem exists_row (h : RowGoal) (hs : 1 < s) (hη : 0 < η) (k : ℕ) : ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ lam b M : ℝ, Λ ≤ lam → lam < b → b < M → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ M ≤ n * (s - 1) ∧ ∃ S R : Set ℝ,
        Ioo (spot s n b) (spot s n lam) ⊆ S ∪ R ∧ S ⊆ Ioo (spot s n b) (spot s n lam) ∪ R ∧
        BoundD univ (ex s) n (fun X B => |(lastCount X B S k : ℝ) -
          countC * mass₀ k * weightOf (ex s) n S|) (η * weightOf (ex s) n S) ∧
        MeetD univ (ex s) n R b ∧
        b ^ (-(1 / 3) : ℝ) * (far s M lam n - far s M b n - b) ≤ weightOf (ex s) n S ∧
        weightOf (ex s) n S ≤ (1 + ζ) * lam ^ (-(1 / 3) : ℝ) * (far s M lam n - far s M b n) := by
  have hd := Rho.density_ex hs
  have hst := step_pos
  obtain ⟨Λ, v₀, h1⟩ := h (ex s) univ (ex_shape hs) (ex_logShape hs) (isDomain_univ _) top s
    (live_top hs) (lim_top hs) η hη k
  refine ⟨max 1 Λ, le_max_left _ _, fun lam b M hl hb hM ζ hζ => ?_⟩
  have h0 : 0 < lam := one_pos.trans_le ((le_max_left _ _).trans hl)
  have hb0 : 0 < b := h0.trans hb
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (order_near hs hζ)
  filter_upwards [Rho.eventually_reach hs M, (log_spot_top hs hb0).eventually_ge_atTop v₀,
    (Real.tendsto_exp_atTop.comp (log_spot_top hs hb0)).eventually_ge_atTop x₀,
    (Rho.long_ex hs h0 hb).eventually_ge_atTop 0] with n ⟨hn, hnM⟩ h2 h3 h4
  have hnb := hM.le.trans hnM
  have h3 : x₀ ≤ exp (log (spot s n b)) := h3
  rw [spot_exp] at h3
  set v := log (spot s n b) with hv
  set w := log (spot s n lam) with hw
  have ev : exp v = spot s n b := spot_exp _ _ _
  have ew : exp w = spot s n lam := spot_exp _ _ _
  have hvw : v ≤ w := by linarith
  set J := ⌊(w - v) / step⌋₊
  have j1 : J * step ≤ w - v := (le_div_iff₀ hst).1 (Nat.floor_le (div_nonneg h4 hst.le))
  have j2 : w - v < (J + 1) * step := (div_lt_iff₀ hst).1 (Nat.lt_floor_add_one _)
  have j0 : 0 ≤ J * step := by positivity
  have hstr : ∀ u ∈ Icc v w, lam ≤ strength (ex s) n 0 (exp u) ∧
      strength (ex s) n 0 (exp u) ≤ b := fun u hu =>
    (strength_mem hs hn h0 hb hnb ⟨ev ▸ Real.exp_le_exp.2 hu.1, ew ▸ Real.exp_le_exp.2 hu.2⟩).2
  obtain ⟨c1, c2⟩ := strip_union (e := top) (show v ≤ v + J * step by linarith)
    (show v + J * step ≤ w by linarith)
  set S := strip top v (v + J * step)
  set R := strip top (v + J * step) w
  have hall : S ∪ R = Ico (spot s n b) (spot s n lam) := by rw [← c1, strip_top, ev, ew]
  have hSm : MeasurableSet S := measurableSet_strip _ _ _
  have hRm : MeasurableSet R := measurableSet_strip _ _ _
  have hSI : S ⊆ Icc (spot s n b) (spot s n lam) :=
    (subset_union_left.trans hall.subset).trans Ico_subset_Icc_self
  have hR : n * (∫ x in R, ex s x) ≤ b := by
    refine (strip_mass hs (by linarith) fun u hu => (hstr u ⟨by linarith [hu.1], hu.2⟩).2).trans ?_
    exact mul_le_of_le_one_right hb0.le (by linarith [step_lt])
  -- the observations
  have hL : far s M lam n - far s M b n = n * (∫ x in S, ex s x) + n * ∫ x in R, ex s x := by
    obtain ⟨b1, b2, b3⟩ := Rho.far_bounds hs hn h0 hb hM
    rw [← Rho.total_one (Rho.frame_ex hs hn (by linarith) hnM) b1 b2.le b3, total,
      Rho.between_ex hs hn h0 hb hM hnM]
    simp only [one_mul]
    rw [integral_const_mul, ← integral_Ico_eq_integral_Ioo, ← hall,
      setIntegral_union c2 hRm hd.integrable.integrableOn hd.integrable.integrableOn, mul_add]
  have hR0 : 0 ≤ n * ∫ x in R, ex s x := mul_nonneg n.cast_nonneg (integral_nonneg hd.nonneg)
  obtain ⟨w1, w2⟩ := row_weight hs hn h0 hb hnb hSm hSI hζ fun x hx => hx₀ x (h3.trans (hSI hx).1)
  refine ⟨hn, hnM, S, R ∪ {spot s n b}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← union_assoc, hall]
    exact Ioo_subset_Ico_self.trans subset_union_left
  · intro x hx
    rcases (hSI hx).1.eq_or_lt with h5 | h5
    · exact .inr (.inr h5.symm)
    · exact .inl ⟨h5, (hall.subset (.inl hx)).2⟩
  · refine h1 n J v h2 fun j hj => ?_
    have h5 : 0 ≤ j * step := by positivity
    have h6 : (j : ℝ) * step ≤ J * step := by gcongr
    rw [psi_top]
    exact ((le_max_right _ _).trans hl).trans (hstr _ ⟨by linarith, by linarith⟩).1
  · refine ((MeetD.tally hd univ n hRm).union_null (S' := {spot s n b}) ?_ hd).mono subset_rfl hR
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (spot s n b))]
      with x hx h5 using (hx h5).elim
  · refine le_trans ?_ w1
    gcongr; linarith
  · refine w2.trans ?_
    gcongr; linarith

/-- **The means of the profile.** -/
theorem avg_bounds (h : RowGoal) {ρ : ℕ → ℝ → ℝ} (hρ : IsProfile ρ) (hη : 0 < η) (k : ℕ) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ lam b : ℝ, Λ ≤ lam → b ∈ Ioo lam (2 * lam) → ∀ ζ : ℝ, 0 < ζ →
      avg (5 / 4) lam b (ρ k) ≤
        (countC * mass₀ k + 4 * η) * ((1 + ζ) * lam ^ (-(1 / 3) : ℝ)) + ζ ∧
      countC * mass₀ k * b ^ (-(1 / 3) : ℝ) - 4 * η * ((1 + ζ) * lam ^ (-(1 / 3) : ℝ)) - ζ ≤
        avg (5 / 4) lam b (ρ k) := by
  have hs : (1 : ℝ) < 5 / 4 := by norm_num
  have hs' : (5 / 4 : ℝ) < 3 / 2 := by norm_num
  have hd := Rho.density_ex hs
  have hκ := countC_pos
  obtain ⟨m0, m1⟩ := mass_bounds k
  obtain ⟨Λ, hΛ, h1⟩ := exists_row h hs hη k
  refine ⟨Λ, hΛ, fun lam b hl hb ζ hζ => ?_⟩
  have hl1 := hΛ.trans hl
  have h0 : 0 < lam := one_pos.trans_le hl1
  have hb1 : 1 ≤ b := hl1.trans hb.1.le
  have hb0 : 0 < b := h0.trans hb.1
  have hlaw := (hρ.law lam (2 * lam) h0 (by linarith) _ _ _ _ _ _ _ _
    (Rho.window_ex hs hs' h0 hb.1 hb.2 le_rfl le_rfl) k (ζ / 2) (half_pos hζ)).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨n, ⟨hn, hnM, S, R, s1, s2, g1, g2, g3, g4⟩, g5, g6⟩ :=
    ((h1 lam b (2 * lam) hl hb.1 hb.2 ζ hζ).and (hlaw.and
      ((Rho.long_ex hs h0 hb.1).eventually_ge_atTop ((countC + 5) * b / (ζ / 2))))).exists
  have g7 := (mul_le_mul_of_nonneg_right hl1 (le_trans (by positivity) g6)).trans
    (Rho.far_ge hs hn h0 hb.1 hb.2 hnM)
  rw [one_mul] at g7
  rw [Rho.total_avg hs hn h0 hb.1 hb.2 hnM] at g5
  set L := far (5 / 4) (2 * lam) lam n - far (5 / 4) (2 * lam) b n
  set A := weightOf (ex (5 / 4)) n S
  have hLb : (countC + 5) * b ≤ ζ / 2 * L := (div_le_iff₀' (half_pos hζ)).1 (g6.trans g7)
  have hL : 0 < L := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hLb) (half_pos hζ).le
  have hA0 : 0 ≤ A := weight_nonneg hd _ _
  -- one sample with all three bounds; `A` may be zero, so `b` is added
  have p1 := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (bound_markov g1 (show 0 < 4 * η * A + b by positivity))
  have p2 := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (Sparse.Step.meet_markov hd (isDomain_univ _) g2 (show 0 < 4 * b by positivity))
  have p1' : η * A / (4 * η * A + b) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have p2' : b / (4 * b) = 1 / 4 := by field_simp
  obtain ⟨X, P, ⟨⟨a1, a2⟩, a3⟩, -⟩ := Rho.exists_fit hd (isDomain_univ _) (Q := fun _ => True)
    ((Rho.fail_and hd).trans_lt ((add_le_add ((Rho.fail_and hd).trans (add_le_add (p1.trans p1')
      (p2.trans_eq p2'))) g5).trans_lt (by norm_num))) (by simp)
  rw [tally_eq, Rho.between_ex hs hn h0 hb.1 hb.2 hnM] at a3
  have a4 := lastCount_close (X := X) (B := P) (k := k) s1 s2
  rw [abs_le] at a1 a3 a4
  have hbp : b * b ^ (-(1 / 3) : ℝ) ≤ b :=
    mul_le_of_le_one_right hb0.le (Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num))
  have hκm : 0 ≤ countC * mass₀ k := by positivity
  have hκm' : countC * mass₀ k ≤ countC := mul_le_of_le_one_right hκ.le m1
  have q1 := mul_le_mul_of_nonneg_left g4 hκm
  have q2 := mul_le_mul_of_nonneg_left g4 (show 0 ≤ 4 * η by positivity)
  have q3 := mul_le_mul_of_nonneg_left g3 hκm
  have q4 : countC * mass₀ k * (b * b ^ (-(1 / 3) : ℝ)) ≤ countC * b :=
    mul_le_mul hκm' hbp (by positivity) hκ.le
  constructor <;> refine le_of_mul_le_mul_left ?_ hL
  · linarith [a1.2, a2, a3.1, a4.2, mul_pos hκ hb0]
  · linarith [a1.1, a2, a3.2, a4.1]

end High

open High Row OracleCount.SharpCount in
/-- **Lemma 7**, from the rows of cells. -/
theorem high_of (h : RowGoal) : ProfileHigh := by
  intro ρ hρ k
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨Λ, hΛ, h1⟩ := avg_bounds h hρ (show 0 < ε / 8 by positivity) k
  refine ⟨Λ, fun lam hl => ?_⟩
  have h0 : 0 < lam := one_pos.trans_le (hΛ.trans hl)
  have hc : ContinuousOn (ρ k) (Ioi 0) := hρ.cont k
  have hm := mul_nonneg countC_pos.le (mass_bounds k).1
  set q := lam ^ (-(1 / 3) : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos h0 _
  have hz : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ζ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have up : ρ k lam ≤ (countC * mass₀ k + 4 * (ε / 8)) * q := by
    have h2 : Tendsto (fun ζ : ℝ => (countC * mass₀ k + 4 * (ε / 8)) * ((1 + ζ) * q) + ζ) (𝓝[>] 0)
        (𝓝 ((countC * mass₀ k + 4 * (ε / 8)) * q)) := by
      simpa using ((by fun_prop : Continuous fun ζ : ℝ =>
        (countC * mass₀ k + 4 * (ε / 8)) * ((1 + ζ) * q) + ζ).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
    refine ge_of_tendsto h2 (hz.mono fun ζ hζ => ?_)
    exact Rho.le_of_avg (s := 5 / 4) (M := 2 * lam) h0 (by linarith)
      (hc.mono fun x hx => h0.trans_le hx.1) fun b hb => (h1 lam b hl hb ζ hζ.1).1
  have low : countC * mass₀ k * q - 4 * (ε / 8) * q ≤ ρ k lam := by
    have h2 : Tendsto (fun ζ : ℝ => countC * mass₀ k * (lam * (1 + ζ)) ^ (-(1 / 3) : ℝ) -
        4 * (ε / 8) * ((1 + ζ) * q) - ζ) (𝓝[>] 0)
        (𝓝 (countC * mass₀ k * q - 4 * (ε / 8) * q)) := by
      have h3 : ContinuousAt (fun ζ : ℝ => countC * mass₀ k * (lam * (1 + ζ)) ^ (-(1 / 3) : ℝ) -
          4 * (ε / 8) * ((1 + ζ) * q) - ζ) 0 := by
        have h4 : ContinuousAt (fun ζ : ℝ => (lam * (1 + ζ)) ^ (-(1 / 3) : ℝ)) 0 :=
          ContinuousAt.rpow_const (by fun_prop) (.inl (by simpa using h0.ne'))
        fun_prop
      simpa [hq] using h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine le_of_tendsto h2 (hz.mono fun ζ hζ => ?_)
    have hlt : lam < lam * (1 + ζ) := by nlinarith [hζ.1]
    refine Rho.ge_of_avg (s := 5 / 4) (M := lam * (1 + ζ)) h0 hlt
      (hc.mono fun x hx => h0.trans_le hx.1) fun b hb => ?_
    refine le_trans ?_ (h1 lam b hl ⟨hb.1, hb.2.trans (by nlinarith [hζ.2])⟩ ζ hζ.1).2
    have h3 : (lam * (1 + ζ)) ^ (-(1 / 3) : ℝ) ≤ b ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (h0.trans hb.1) hb.2.le (by norm_num)
    have := mul_le_mul_of_nonneg_left h3 hm
    linarith
  have hr0 : 0 < lam ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h0 _
  have hrq : lam ^ (1 / 3 : ℝ) * q = 1 := by rw [hq, ← Real.rpow_add h0]; norm_num
  have u1 := mul_le_mul_of_nonneg_left up hr0.le
  have u2 := mul_le_mul_of_nonneg_left low hr0.le
  rw [mul_left_comm, hrq, mul_one] at u1
  rw [← sub_mul, mul_left_comm, hrq, mul_one] at u2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end TameBins.Profile.Tails

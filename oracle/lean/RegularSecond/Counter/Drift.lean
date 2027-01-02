module

public import RegularSecond.Counter.DriftCancel
public import RegularSecond.Counter.DriftStage
public import RegularSecond.Spline.RhoLikely

/-! # The spline criterion cannot see the risk dip

For any fixed Lipschitz reference slope g the deterministic part of the spline
criterion, after perturbation by a resonant wave and a small tail, is flat to
o(γₙ) between N and N + √N. This uses no cancellation between different waves.
-/

open MeasureTheory Set Filter Real
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline Values

variable {g h : ℝ → ℝ} {N m n J : ℕ} {A ε c : ℝ}

private theorem lead_close (hA : 0 < A) (hn : 1 ≤ (N:ℝ)) (hm : (N:ℝ) ≤ m)
    (hm' : (m:ℝ) ≤ N + √N) :
    |lead A N m - A / (4 * N ^ 2)| ≤ A * (√N / N ^ 3) := by
  have hn' : (0:ℝ) < N := by linarith
  have hs := one_le_sqrt.mpr hn
  have hm0 : (0:ℝ) < m := by linarith
  have hx : 1 ≤ (m:ℝ) / N := (one_le_div hn').mpr hm
  have hx' : (m:ℝ) / N ≤ 2 := by
    rw [div_le_iff₀ hn']
    nlinarith [sq_sqrt hn'.le]
  have hy : ((m:ℝ) / N - 1)^2 ≤ 1 / N := by
    calc
      _ ≤ (√N / N)^2 := by
        gcongr
        rw [sub_le_iff_le_add, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
        linarith
      _ = _ := by rw [div_pow, sq_sqrt hn'.le]; field_simp
  rw [lead_sub (by exact_mod_cast hn) hm0, abs_of_nonneg (by positivity)]
  calc
    _ ≤ A / (12 * N ^ 2) * (1 / N * 5 / 1) := by
      gcongr
      · linarith
      · exact one_le_pow₀ hx
    _ = A * (5/12 / (N:ℝ)^3) := by field_simp
    _ ≤ _ := by gcongr; linarith

private theorem trend_close (hg : Good g) (hh : Adm h)
    (hJ : 0 < J) (hn : 1 ≤ (N:ℝ)) (hm : N ≤ m)
    (h₁ : (∫ x, esl (dens g) g J (hatCoef J (dens h)) x ^ 2 ∂unitVol) ≤ 1 / N)
    (h₂ : (∫ x, (h x - g x)^2 ∂unitVol) ≤ 1 / √N) :
    |trend (dens h) J n m - rough g n m| ≤
      (slopeEnergy g + 4) * (√N / N ^ 3) := by
  have hs := one_le_sqrt.mpr hn
  have h0 : (0:ℝ) < N := by linarith
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le h0 (by exact_mod_cast hm)
  have ha := hg.energy
  refine (trend_compare hg.unitH1 hh.unitH1 (by exact_mod_cast hm0) hJ n
    (show 0 < 1 / √N by positivity)).trans ?_
  rw [one_div_one_div]
  calc
    _ ≤ 1 / (N:ℝ)^2 * (1 / √N * slopeEnergy g + (√N + √N) * (1 / N) + 2 * (1 / √N)) := by
      have hp : 0 ≤ (∫ x, esl (dens g) g J (hatCoef J (dens h)) x ^ 2 ∂unitVol) :=
        integral_nonneg fun _ => sq_nonneg _
      have hv : 0 ≤ ∫ x, (h x - g x)^2 ∂unitVol := integral_nonneg fun _ => sq_nonneg _
      gcongr
    _ = _ := by
      have e : 1 / √N = √N / (N:ℝ) := by
        rw [div_eq_div_iff (by positivity) h0.ne', mul_self_sqrt h0.le, one_mul]
      rw [e]; ring

/-- The deterministic score of the spline is flat throughout a polynomial
window at the perturbed risk minimizer. -/
theorem trend_flat (hg : Good g) (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℝ → ℝ, Adm h →
      (∫ x in Ioc (0:ℝ) 1, (h x - (g x + wk N x))^2) ≤ (1 / (N:ℝ)^5)^2 →
      ∀ m : ℕ, N ≤ m → (m:ℝ) ≤ N + √N →
        let n := size (slopeEnergy g) N
        |trend (dens h) (Spline.cells c n) n m - trend (dens h) (Spline.cells c n) n N| ≤ ε * Values.scale N := by
  obtain ⟨C, hC, hrough⟩ := rough_base hg
  let A := slopeEnergy g
  have ha : 0 < A := hg.energy
  let D := A + 4 + C + A
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [eventually_ge_atTop 100, stage_comparison hg hc,
    eventually_log_ge ((2 * D / ε)^2)] with N h100 hstage hl h hh ht m hm hm'
  have hn : (100:ℝ) ≤ N := by exact_mod_cast h100
  have hn1 : (1:ℝ) ≤ N := by linarith
  have hn0 : (0:ℝ) < N := by linarith
  let n := size A N
  obtain ⟨hj, h₁, h₂⟩ := hstage h hh ht
  have each (k : ℕ) (hk : N ≤ k) (hk' : (k:ℝ) ≤ N + √N) :
      |trend (dens h) (Spline.cells c n) n k - A / (4 * N ^ 2)| ≤ D * (√N / N ^ 3) := by
    have hkn : (N:ℝ) ≤ k := by exact_mod_cast hk
    have hw : Win N k := by
      refine ⟨by omega, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hkn)]
      have hs : 10 ≤ √(N:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [sq_sqrt hn0.le]
    have hq := trend_close (n := n) hg hh hj hn1 hk h₁ h₂
    have hb := hrough N k (by omega) hw
    have he := lead_close ha hn1 hkn hk'
    refine (abs_sub_le _ (rough g n k) _).trans ?_
    refine (add_le_add hq ((abs_sub_le _ (lead A N k) _).trans (add_le_add hb he))).trans_eq ?_
    unfold D A; ring
  change |trend (dens h) (Spline.cells c n) n m - trend (dens h) (Spline.cells c n) n N| ≤ _
  refine (abs_sub_le _ (A / (4 * N ^ 2)) _).trans ?_
  rw [abs_sub_comm _ (trend (dens h) (Spline.cells c n) n N)]
  refine (add_le_add (each m hm hm') (each N le_rfl (by simp))).trans ?_
  have hd' : 2 * D ≤ ε * √(log N) := by
    have := Real.le_sqrt_of_sq_le hl
    rw [div_le_iff₀ hε] at this
    linarith
  unfold Values.scale
  rw [sqrt_mul hn0.le]
  calc _ = (2 * D) * (√N / (N:ℝ)^3) := by ring
    _ ≤ (ε * √(log N)) * (√N / (N:ℝ)^3) := by gcongr
    _ = _ := by ring

end OracleCount.RegularSecond.Counter

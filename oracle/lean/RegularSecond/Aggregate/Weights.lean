module

public import RegularSecond.Aggregate.Control

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {h : ℝ → ℝ} {w : Draw → ℝ}

def rate (h : ℝ → ℝ) (d : Draw) : ℝ :=
  (1 + 2 / (N d - 1)) * emp d h ^ 2

structure Admissible (h : ℝ → ℝ) (w : Draw → ℝ) : Prop where
  pos : ∀ d, 0 ≤ w d
  cap : ∀ d, 2 ≤ N d → w d ≤ exp (1/2) * exp (N d * rate h d / 4)

theorem rate_limit_on {l : Filter Draw} (hg : Tendsto N l atTop)
    (hm : Tendsto (fun d => emp d h) l (𝓝 (pop f h))) :
    Tendsto (rate h) l (𝓝 (pop f h ^ 2)) := by
  have hN : Tendsto (fun d => N d - 1) l atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hg.eventually (eventually_ge_atTop (a+1))] with d hd
    linarith
  have hz := tendsto_const_nhds (x := (1:ℝ)) (f := l) |>.add
    (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop hN)
  unfold rate
  simpa only [add_zero, one_mul] using hz.mul (hm.pow 2)

theorem rate_limit (hf : UnitH1 f f') (hh : Feature h) :
    Tendsto (rate h) (typical f) (𝓝 (pop f h ^ 2)) := by
  exact rate_limit_on (grows f) (mean_limit hf hh)

theorem suppressed_on {l : Filter Draw} (hs : Tendsto Draw.n l atTop)
    (hr : ∀ E : ℝ, E < energy f - 1 → ∀ᶠ d in l, exp (N d * E / 4) ≤ resolutions.card * W d)
    (hlm : Tendsto (rate h) l (𝓝 (pop f h ^ 2))) (hw : Admissible h w)
    (hbad : pop f h ^ 2 < energy f - 1) {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ d in l, w d * B ≤ ε / N d * W d := by
  have hg : Tendsto N l atTop := tendsto_natCast_atTop_atTop.comp hs
  obtain ⟨E, ha, hb'⟩ := exists_between hbad
  obtain ⟨D, ha', hD⟩ := exists_between ha
  let c := (E-D)/4
  have hc : 0 < c := by unfold c; linarith
  have hz : Tendsto (fun d => N d * exp (-(c*N d))) l (𝓝 0) := by
    simpa only [rpow_one, Function.comp_def, N] using
      (tendsto_mul_exp (r := 1) one_pos hc).comp hs
  have hl := hz.const_mul (exp (1/2) * resolutions.card * B)
  rw [mul_zero] at hl
  filter_upwards [hr E hb', hlm.eventually (gt_mem_nhds ha'),
    hg.eventually (eventually_ge_atTop 2), hl.eventually (gt_mem_nhds he)]
    with d href hd hn hsmall
  have hn0 : 0 < N d := by linarith
  have h1 : exp (N d * rate h d / 4) ≤ exp (-(c*N d)) * (resolutions.card * W d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left href (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    unfold c
    linarith [mul_le_mul_of_nonneg_left hd.le hn0.le]
  have hW := wpos d
  calc w d * B ≤ (exp (1/2) * (exp (-(c*N d)) * (resolutions.card * W d))) * B :=
          mul_le_mul_of_nonneg_right ((hw.cap d hn).trans
            (mul_le_mul_of_nonneg_left h1 (exp_pos _).le)) hb
       _ = (exp (1/2) * resolutions.card * B * (N d * exp (-(c*N d)))) / N d * W d := by
          field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsmall.le hn0.le) hW.le

theorem suppressed (hf : UnitDensity f f') (hh : Feature h) (hw : Admissible h w)
    (hbad : pop f h ^ 2 < energy f - 1) {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ d in typical f, w d * B ≤ ε / N d * W d := by
  exact suppressed_on (sizes f) (fun _ => reference hf) (rate_limit hf.toUnitH1 hh) hw hbad hb he

theorem controlled (hf : UnitDensity f f') (hh : Feature h) (hw : Admissible h w) :
    Controlled f (component h w) := by
  rcases le_or_gt (energy f - 1) (pop f h ^ 2) with he | he
  · exact controlled_true hf.toUnitH1 hh he hw.pos
  intro ε hε
  obtain ⟨B, hb⟩ := hh.bdd
  obtain ⟨F, hF, hf'⟩ := hf.toUnitH1.bounded
  let K := 1 + B*B + F
  have hb0 := (abs_nonneg _).trans (hb 0)
  have hk : 0 ≤ K := by unfold K; nlinarith
  filter_upwards [inside hf.toUnitH1, (sizes f).eventually menu_pos,
    (sizes f).eventually (eventually_gt_atTop 0), suppressed hf hh hw he
      (by positivity : 0 ≤ 2*K) hε] with d hx hp hn hs
  let g := model h (emp d h)
  have hn' : 0 < N d := by unfold N; exact_mod_cast hn
  have ha : |emp d h| ≤ B := by
    rw [emp, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [N, mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun i => fun _ => hb (d.X i))
  have hg (x) : |(g-f) x| ≤ K := by
    refine (abs_sub (1 + emp d h * h x) (f x)).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul]
      exact add_le_add le_rfl (mul_le_mul ha (hb x) (abs_nonneg _) hb0)
    · rw [abs_of_nonneg (hf.nonneg x)]; exact hf' x
  refine ⟨w d, hw.pos d, w d * (energy g - energy f), fun m hm => ?_⟩
  rw [component, expand hf.toUnitH1 (model_mem hh _) hx (hp m hm)]
  change |w d * (lossAt f m d.X + (energy g - energy f) - 2 * pairing d m (g-f)) -
    w d * lossAt f m d.X - w d * (energy g - energy f)| ≤ _
  have ht := pairing_bdd hn (hp m hm) hg
  rw [show w d * (lossAt f m d.X + (energy g - energy f) - 2 * pairing d m (g-f)) -
    w d * lossAt f m d.X - w d * (energy g - energy f) =
    -(w d * (2 * pairing d m (g-f))) by ring, abs_neg, abs_mul, abs_of_nonneg (hw.pos d),
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (hw.pos d)).trans (hs.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hw.pos d)) (by positivity)))

end OracleCount.RegularSecond.Aggregate

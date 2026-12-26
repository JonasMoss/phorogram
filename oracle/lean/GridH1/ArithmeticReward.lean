module

public import GridH1.PointHit

/-! Split trials for either target slope, away from rational resonances. -/
open MeasureTheory Set Real
open scoped ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridFine

theorem arithmetic_reward (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ c S₀ : ℝ, 1 < c ∧ 1 ≤ S₀ ∧ ∀ (d : Walker) (v : ℝ),
      Clock d.τ d.n d.G c₁ c₂ → 0 < d.Q → (d.σ = 1 ∨ d.σ = -1) →
      0 < d.h → d.h ≤ 1/4 → 32 ≤ d.h*d.Q →
      1 ≤ d.h*√((d.Q:ℝ)/((d.n:ℝ)/d.G)) → S₀ ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ) →
      d.a ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ) → d.c = ENNReal.ofReal c →
      ¬ BadHeight d.h d.Q v → d.GoodAt c₁ c₂ v := by
  obtain ⟨p,T,hp,hp1,hT,avoid⟩ := clock_avoid_points c₁ c₂ 3 hc₁ hc₂ (by norm_num)
  refine ⟨1/(1-p),max T (20/c₁),(one_lt_div (by linarith)).mpr (by linarith),
    hT.trans (le_max_left _ _),?_⟩
  intro d v clk hQ hσ hh0 hh hhQ hμ hbig ha hc hb
  refine ⟨clk,hQ,hc ▸ ENNReal.one_le_ofReal.mpr
    ((one_lt_div (by linarith : 0 < 1-p)).mpr (by linarith)).le,?_⟩
  intro dir o y z U hyz hf
  have hc0 : 0 ≤ 1/(1-p) := by apply div_nonneg <;> linarith
  unfold Walker.reward
  split
  swap
  · simp
  next hnear =>
  obtain ⟨hbr,hdr⟩ := hnear
  have hn := clk.npos
  have hG := clk.gpos
  have hQ' : (0:ℝ) < d.Q := by positivity
  set ν := (d.n:ℝ)/d.G
  have hν : 0 < ν := by unfold ν; positivity
  set S := √ν*√(d.Q:ℝ) with hS
  have hSS : S^2 = ν*d.Q := by rw [hS,mul_pow,sq_sqrt hν.le,sq_sqrt hQ'.le]
  have hT' := (le_max_left _ _).trans hbig
  have hs : 1 ≤ S := hT.trans hT'
  have hs' : 20 ≤ c₁*S := (div_le_iff₀' hc₁).mp ((le_max_right _ _).trans hbig)
  have low (i : ℕ) (hi : i ≤ d.Q) :
      c₁*(ν*i) ≤ dirRate d.τ d.n dir o y (y+i) := by
    have h := (dirRate_bounds clk (show y ≤ y+i by omega) (show y+i ≤ z by omega) hf).1
    simpa only [Nat.cast_add,add_sub_cancel_left] using h
  have hvQ : 16*S ≤ v*d.Q := by
    have h := low d.Q le_rfl
    rw [← hSS] at h
    nlinarith only [h, (abs_le.mp (hdr d.Q le_rfl)).1, ha,
      mul_le_mul_of_nonneg_right hs' (show 0 ≤ S by linarith),hs]
  have hv0 : 0 < v := pos_of_mul_pos_left (by linarith : 0 < v*d.Q) hQ'.le
  have hsmall : v ≤ d.h/4 → d.h/v ≤ d.h*√((d.Q:ℝ)/ν) := by
    intro _
    have e : √((d.Q:ℝ)/ν)*S = d.Q := by
      rw [hS,sqrt_div hQ'.le]
      have := sqrt_pos.mpr hν
      field_simp
      rw [sq_sqrt hQ'.le]
    have h2 : 1 ≤ √((d.Q:ℝ)/ν)*v := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < S)
      rw [mul_right_comm, e]
      linarith
    rw [div_le_iff₀ hv0,mul_assoc]
    exact le_mul_of_one_le_right hh0.le h2
  let side := if d.σ = 1 then dir else !dir
  let I := sites d.h side v y d.Q
  let μ := d.h*√((d.Q:ℝ)/ν)
  have hμS : μ*S = d.h*d.Q := by
    unfold μ
    rw [hS,sqrt_div hQ'.le]
    have h0 : 0 < √ν := sqrt_pos.mpr hν
    have h1 : √(d.Q:ℝ)*√(d.Q:ℝ) = d.Q := mul_self_sqrt hQ'.le
    calc _ = d.h*(√(d.Q:ℝ)*√(d.Q:ℝ)) := by field_simp
      _ = _ := by rw [h1]
  let t (i : ℕ) : ℕ := (siteCount side v y i-U).toNat
  have close (i) (hi : i ∈ I) :
      |((siteCount side v y i:ℝ)-U) - dirRate d.τ d.n dir o y (y+i)| ≤ 3*S := by
    have h1 := siteCount_near side v y i
    have h2 := hdr i (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).2
    have h3 : |v*y-U| ≤ d.a := by
      cases dir <;> simp only [bridge,Bool.false_eq_true,ite_false,ite_true] at hbr
      · rwa [abs_sub_comm]
      · exact hbr
    rw [abs_le] at h1 h2 h3 ⊢
    push_cast at h1
    constructor <;> linarith only [ha,hs,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  have htc (i) (hi : i ∈ I) : (t i:ℤ) = siteCount side v y i-U := by
    refine Int.toNat_of_nonneg ?_
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1
    have h3 : (d.Q:ℝ) ≤ 2*i := by exact_mod_cast (by omega : d.Q ≤ 2*i)
    have h4 : c₁*S^2 ≤ 2*dirRate d.τ d.n dir o y (y+i) := by
      rw [hSS]
      linarith only [low i h2,mul_le_mul_of_nonneg_left h3 (mul_pos hc₁ hν).le]
    have h5 : (0:ℝ) ≤ (siteCount side v y i:ℝ)-U := by
      nlinarith only [hs,(abs_le.mp (close i hi)).1,h4,
        mul_le_mul_of_nonneg_right hs' (show 0 ≤ S by linarith)]
    exact_mod_cast h5
  have h₁ := avoid d.τ d.n d.G d.Q dir o y z I t μ clk hQ hyz hf (Finset.filter_subset _ _) hμ
    (by rw [hμS]; exact sites_card hh0 hh hhQ (by linarith) hb side y)
    (fun i hi => sites_crowd hh0 hh hν hv0 hμ hb hsmall side y hi) hT'
    (fun i hi => by
      have e : (t i:ℝ) = (siteCount side v y i:ℝ)-U := by exact_mod_cast htc i hi
      rw [e]; exact close i hi)
  have hm : MeasurableSet {w | d.Avoids dir o v y U w} := by
    rw [avoids_eq]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurable_countIn (dirCell_meas _ _ _ _ _) MeasurableSet.of_discrete
  have hsub : {w | d.Avoids dir o v y U w} ⊆
      {w | ∀ i ∈ I, countIn (dirCell d.τ dir o y (y+i)) w ≠ t i} := by
    intro w hw i hi he
    apply hw i (Finset.mem_filter.mp hi).1
    rw [he]
    have e : d.σ * bridge dir v (y+i) (U+t i) = bridge side v (y+i) (U+t i) := by
      unfold side
      rcases hσ with h|h <;> cases dir <;> norm_num [h,bridge]
    rw [e]
    apply site_bridge hi
    push_cast
    rw [htc i hi]
    ring
  have e2 : ∫⁻ w, (if d.Avoids dir o v y U w then d.c else 0)
      ∂poissonSample uniformTime d.n = d.c *
        (poissonSample uniformTime d.n) {w | d.Avoids dir o v y U w} :=
    lintegral_indicator_const hm _
  rw [e2,hc,← ofReal_measureReal,← ENNReal.ofReal_mul hc0,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ 1/(1-p)*(1-p) := mul_le_mul_of_nonneg_left
        ((measureReal_mono hsub (measure_ne_top _ _)).trans h₁) hc0
    _ = 1 := by field_simp [show 1-p ≠ 0 by linarith]

end OracleCount.GridH1

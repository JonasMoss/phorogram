module

public import TameBins.WindowImage
import Mathlib.Tactic

/-!
# The law of the bins inside a window

`window_goal` is part A of the count law: for every density, in a window near which it is positive
and smooth with `f' ≠ 0`, the number and the contents of the bins inside the window follow the known
law. The proof is that of `LineCount.Window`, for the loss `∫ H² - 2 ∫ H f`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount OracleCount.LineCount GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ} {D : Set ℝ} {u w v : ℝ}

/-- A function with `f' ≠ 0` is not constant on an interval. -/
theorem not_const {p q : ℝ} (hpq : p < q) (h : ∀ x ∈ Ioo p q, deriv f x ≠ 0) (c : ℝ) :
    ∃ x ∈ Icc p q, f x ≠ c := by
  by_contra! hc
  have hm : (p+q)/2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  refine h _ hm ?_
  have h1 : f =ᶠ[𝓝 ((p+q)/2)] fun _ => c := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with x hx using hc x (Ioo_subset_Icc_self hx)
  rw [h1.deriv_eq]; simp

set_option maxHeartbeats 400000 in
/-- **The law in a window**, from cheap cuts at both ends. -/
theorem inside_law (h : Density f) (hD : D.OrdConnected) (huD : u ∈ D) (hvD : u+w ∈ D)
    (hW : Win f u w (∫ x in u..u+w, f x))
    (hu : ∀ d > 0, ∃ x ∈ Icc u (u+d), f x ≠ f u)
    (hv : ∀ d > 0, ∃ x ∈ Icc (u+w-d) (u+w), f x ≠ f (u+w))
    (hcut₁ : ∀ κ : ℝ, 0 < κ → LWHP f fun n X => CutOK univ f X u (κ/cube n^2))
    (hcut₂ : ∀ κ : ℝ, 0 < κ → LWHP f fun n X => CutOK univ f X (u+w) (κ/cube n^2))
    {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    LWHP f fun _ X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → InsideLaw f u w ε K X B := by
  have hw := hW.hw
  have hq := hW.hq
  set q := ∫ x in u..u+w, f x
  set φ := unitFun f u w q with hφdef
  have hφ := hW.h1
  refine LWHP.of_mostly fun δ hδ => ?_
  have hI : 0 ≤ countC*∫ x in u..u+w, rate f x := mul_nonneg countC_pos.le
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun x =>
      Real.rpow_nonneg (mul_nonneg (h.nonneg x) (abs_nonneg _)) _)
  let ε₁ := ε/4
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨d, e, hd, hd1, he, hlaw⟩ := unit_law hφ hε₁ (show 0 < δ/16 by positivity) K
  obtain ⟨M, hM, hbud⟩ := budget_tight hφ (show 0 < δ/16 by positivity)
  obtain ⟨ε₀, hε₀, hexc⟩ := excess_of_near hφ hM he
  let F := ∫ x in (0:ℝ)..1, φ x ^ 2
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  -- the ends
  have hval (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ext φ x = w/q*f (u+w*x) := ext_eq hx
  have hwq : w/q ≠ 0 := by positivity
  obtain ⟨ρ₂, hρ₂, hend₂⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, ρ ≤ ∫ x in (1-d)..1, (c - ext φ x)^2 := by
    refine nonconst_pos hφ.dens.cont (by linarith) ?_
    obtain ⟨x, hx, hne⟩ := hv (w*d) (by positivity)
    refine ⟨(x-u)/w, ⟨?_, ?_⟩, 1, ⟨by linarith, le_rfl⟩, ?_⟩
    · rw [le_div_iff₀ hw]; linarith [hx.1]
    · rw [div_le_iff₀ hw]; linarith [hx.2]
    · have h1 : 0 ≤ (x-u)/w := by
        rw [le_div_iff₀ hw]
        have : w*d ≤ w*1 := by gcongr; linarith
        linarith [hx.1]
      have h2 : (x-u)/w ≤ 1 := by rw [div_le_iff₀ hw]; linarith [hx.2]
      rw [hval _ ⟨h1, h2⟩, hval _ ⟨zero_le_one, le_rfl⟩, mul_one,
        show u+w*((x-u)/w) = x by field_simp; ring]
      exact fun h3 => hne (mul_left_cancel₀ hwq h3)
  obtain ⟨ρ₁, hρ₁, hend₁⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, ρ ≤ ∫ x in (0:ℝ)..d, (c - ext φ x)^2 := by
    refine nonconst_pos hφ.dens.cont hd ?_
    obtain ⟨x, hx, hne⟩ := hu (w*d) (by positivity)
    have h1 : 0 ≤ (x-u)/w := by rw [le_div_iff₀ hw]; linarith [hx.1]
    have h2 : (x-u)/w ≤ d := by rw [div_le_iff₀ hw]; linarith [hx.2]
    refine ⟨(x-u)/w, ⟨h1, h2⟩, 0, ⟨le_rfl, hd.le⟩, ?_⟩
    rw [hval _ ⟨h1, h2.trans (by linarith)⟩, hval _ ⟨le_rfl, zero_le_one⟩, mul_zero, add_zero,
      show u+w*((x-u)/w) = x by field_simp; ring]
    exact fun h3 => hne (mul_left_cancel₀ hwq h3)
  -- the cuts
  let κ := ε₀*q^2/(16*w)
  have hκ : 0 < κ := by positivity
  have c1 : LWHP f fun n X => CutOK univ f X (u+w) (κ/cube n^2) := hcut₂ κ hκ
  have c2 : LWHP f fun n X => CutOK univ f X u (κ/cube n^2) := hcut₁ κ hκ
  -- the numbers of observations
  let η := min (1/2) (ε₁/(countC*(∫ x in u..u+w, rate f x)+1))
  have hη : 0 < η := by positivity
  have hηε : countC*(∫ x in u..u+w, rate f x)*η ≤ ε₁ := by
    have h1 : η ≤ ε₁/(countC*(∫ x in u..u+w, rate f x)+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    ((cube_atTop.eventually_ge_atTop 1).and ((cube_atTop.eventually_ge_atTop (32*F/(δ*ε₀))).and
      ((cube_atTop.eventually_gt_atTop ((M+e)/ρ₁)).and
        (cube_atTop.eventually_gt_atTop ((M+e)/ρ₂))))))
  have hδ8 : 0 < δ/8 := by positivity
  have hunit := win_transfer hW h hδ8 (hlaw.and (SharpCount.Mostly.of_bad (P := Budget φ M) hbud))
    (by positivity)
  refine (hunit.and ((win_count hW h hδ8).and ((win_count_large hW h hδ8 N₀).and ((c1.mostly hδ8).and
    (c2.mostly hδ8) hδ8.le hδ8.le) hδ8.le (by positivity)) hδ8.le (by positivity))
      (by positivity) (by positivity)).transfer (by linarith) ?_
  have hnq : Tendsto (fun n : ℕ => (n:ℝ)*q) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hq
  filter_upwards [eventually_gt_atTop 0, hnq.eventually_ge_atTop (16/(δ*η^2)),
    cube_atTop.eventually_ge_atTop 1, (((tendsto_pow_atTop two_ne_zero).comp
      cube_atTop).eventually_ge_atTop (32/ε))] with n hn hnη hT1 hTε X
    ⟨⟨g1, g2⟩, g3, g4, g5, g6⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < cube n := by linarith
  have hnq0 : 0 < n*q := by positivity
  have hS := sub_subSample X u hw
  set N := (inside X (Ico u (u+w))).card with hNdef
  have hNt : tally X (Ico u (u+w)) = N := rfl
  rw [hNt] at g3 g4
  set Y := sub u w (inside X (Ico u (u+w))) X
  obtain ⟨t0, t1, t2, t3, t4⟩ := hN₀ N g4
  have hN' : (0:ℝ) < N := by exact_mod_cast t0
  have hNn : (N:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hTN : 0 < cube N := by linarith
  -- N is close to nq
  have r1 : ((N:ℝ) - n*q)^2 ≤ 16*(n*q)/δ := g3.trans_eq (by field_simp; ring)
  have r2 : |(N:ℝ)/(n*q) - 1| ≤ η := by
    rw [show (N:ℝ)/(n*q) - 1 = (N - n*q)/(n*q) by field_simp]
    refine abs_le_of_sq_le_sq ?_ hη.le
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine r1.trans ?_
    rw [div_le_iff₀ (by positivity)] at hnη
    rw [div_le_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left hnη hnq0.le]
  have r3 : |(N:ℝ)/(n*q) - 1| ≤ 1/2 := r2.trans (min_le_left _ _)
  rw [abs_le, div_sub_one hnq0.ne', div_le_div_iff₀ hnq0 two_pos,
    neg_le_iff_add_nonneg, div_add_div _ _ hnq0.ne' two_ne_zero, le_div_iff₀ (by positivity)] at r3
  have hlo : n*q/2 ≤ N := by linarith [r3.1]
  have hhi : (N:ℝ) ≤ 2*(n*q) := by linarith [r3.2]
  -- the tolerance
  let W := (n/N:ℝ)^2*w
  have hWp : 0 < W := by positivity
  let τ := min (κ/cube n^2) (1/((N:ℝ)^3*W+1))
  have hτ : 0 < τ := by positivity
  refine ⟨τ, hτ, fun B hB => ?_⟩
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := hB.image hD h hW huD hvD (by positivity) g6 g5
  have hpilot := hW.pilot_near hS hn t0 p1 p2
  change PilotNear (fun x => q*n/N*φ x) Y P (W*(τ+2*(κ/cube n^2))) at hpilot
  -- the excess
  have hcubeN : cube N^2 ≤ cube n^2 := by
    refine pow_le_pow_left₀ hTN.le ?_ 2
    exact Real.rpow_le_rpow hN'.le hNn (by norm_num)
  have hexcess : Excess φ Y P e := by
    refine hexc N Y t1 g2 _ P _ ((h1_memLp hφ).const_mul _) (by positivity) hpilot ?_ ?_
    · rw [sqDist_mul]
      have s1 : (q*n/N-1)^2 ≤ 32/(δ*N) := by
        rw [show q*n/N-1 = -((N:ℝ) - n*q)/N by field_simp; ring, div_pow, neg_sq,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have s2 : 16*(n*q)/δ ≤ 32*N/δ := by gcongr ?_/_; linarith
        calc _ ≤ 32*N/δ*(δ*N) := by gcongr; exact r1.trans s2
          _ = _ := by field_simp
      calc cube N^2*((q*n/N-1)^2*F) ≤ cube N^2*(32/(δ*N)*F) := by gcongr
        _ = 32*F/δ/cube N := by rw [← cube_pow N]; field_simp
        _ ≤ ε₀ := by
          rw [div_le_iff₀ (by positivity)] at t2
          rw [div_div, div_le_iff₀ (by positivity)]; linarith
    · have s1 : (n/N:ℝ)^2 ≤ 4/q^2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_self_le_mul_self (by positivity) hlo]
      have s2 : τ ≤ κ/cube n^2 := min_le_left _ _
      calc cube N^2*(W*(τ+2*(κ/cube n^2))) ≤ cube n^2*(4/q^2*w*(κ/cube n^2+2*(κ/cube n^2))) := by
            simp only [W]; gcongr
        _ = 12*w*κ/q^2 := by field_simp; ring
        _ = 3/4*ε₀ := by simp only [κ]; field_simp; ring
        _ ≤ ε₀ := by linarith
  -- the loss is small
  have hloss : cube N^2*histLoss φ Y P ≤ M+e := by
    have s1 : (N:ℝ)*histLoss φ Y P ≤ N*oracleLoss φ Y + e*cube N := hexcess.2
    have s2 := g2.1
    have s3 : cube N*(cube N^2*histLoss φ Y P) ≤ cube N*(M+e) := by
      calc _ = cube N^3*histLoss φ Y P := by ring
        _ = (N:ℝ)*histLoss φ Y P := by rw [cube_pow]
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left s3 hTN
  have hsmall {ρ : ℝ} (hρ : 0 < ρ) (ht : (M+e)/ρ < cube N) : histLoss φ Y P < ρ := by
    rw [div_lt_iff₀ hρ] at ht
    have s1 : cube N ≤ cube N^2 := le_self_pow₀ t1 two_ne_zero
    have s2 : cube N*ρ ≤ cube N^2*ρ := by gcongr
    exact lt_of_mul_lt_mul_left (by linarith : cube N^2*histLoss φ Y P < cube N^2*ρ)
      (by positivity)
  obtain ⟨b, hb1, hb2, hPb⟩ := last_knot hφ p1 hd (by linarith) hend₂ (hsmall hρ₂ t4)
  have hBb := p3 b (by linarith) hb2 hPb
  obtain ⟨a, ha0, ha1, hPa, hBa⟩ : ∃ a, 0 ≤ a ∧ a ≤ d ∧ OracleCount.IsKnot P a ∧
      OracleCount.IsKnot B (u+w*a) := by
    obtain ⟨a, a1, a2, a3⟩ := first_knot hφ p1 hd (by linarith) hend₁ (hsmall hρ₁ t3)
    exact ⟨a, a1.le, a2, a3, p3 a a1 (by linarith) a3⟩
  have hbet := hB.between hD h hW huD hvD hS hn t0 p1 ha0 (by linarith) hb2.le hPa hPb hBa hBb
    (fun e he => p4 (by
      obtain ⟨x1, x2, x3⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨x1, le_trans ?_ x2, x3.trans ?_⟩
      · have := mul_nonneg hw.le ha0; linarith
      · nlinarith))
  have hlawP := g1 P ⟨hexcess, q*n/N, a, b, W*τ, ?_, ?_, ha0, ha1, hb1, hb2.le, ?_, hbet⟩
  · refine unit_to_inside hW hS hn t0 p1 r2 hηε hI ?_ p5 hε₁.le hlawP
    rw [cube_sq]
    have s1 : 4/cube n^2 ≤ ε/8 := by
      have s2 : 32/ε ≤ cube n^2 := hTε
      rw [div_le_iff₀ hε] at s2
      rw [div_le_iff₀ (by positivity)]; linarith
    simp only [ε₁]; linarith
  · rw [div_le_div_iff₀ two_pos hN']; linarith
  · rw [div_le_iff₀ hN']; linarith
  · have s1 : τ ≤ 1/((N:ℝ)^3*W+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at s1
    linarith

/-- **Part A.** -/
theorem window_goal : WindowGoal := by
  intro f D h hD u w ρ hw hρ hs hf ε hε K
  have hpos : ∀ x ∈ Ioo (u-ρ) (u+w+ρ), 0 < f x := fun x hx => (hf x hx).1
  have m1 : u ∈ Ioo (u-ρ) (u+w+ρ) := ⟨by linarith, by linarith⟩
  have m2 : u+w ∈ Ioo (u-ρ) (u+w+ρ) := ⟨by linarith, by linarith⟩
  refine inside_law h hD.interval (hD.mem (hpos _ m1).ne') (hD.mem (hpos _ m2).ne')
    (win_of_smooth hs hpos m1.1 hw m2.2) (fun d hd => ?_) (fun d hd => ?_)
    (fun κ hκ => cut_cheap h hs hpos m1 hκ) (fun κ hκ => cut_cheap h hs hpos m2 hκ) hε K
  · have h0 : 0 < min d w := lt_min hd hw
    obtain ⟨x, hx, hne⟩ := not_const (f := f) (show u < u + min d w by linarith)
      (fun x hx => (hf x ⟨by linarith [hx.1], by linarith [hx.2, min_le_right d w]⟩).2) (f u)
    exact ⟨x, ⟨hx.1, by linarith [hx.2, min_le_left d w]⟩, hne⟩
  · have h0 : 0 < min d w := lt_min hd hw
    obtain ⟨x, hx, hne⟩ := not_const (f := f) (show u + w - min d w < u + w by linarith)
      (fun x hx => (hf x ⟨by linarith [hx.1, min_le_right d w], by linarith [hx.2]⟩).2) (f (u+w))
    exact ⟨x, ⟨by linarith [hx.1, min_le_left d w], hx.2⟩, hne⟩

end TameBins

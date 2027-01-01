module

public import TameBins.GapWindow
public import UniqueKnots.ObsCut
import CountClt.RunProb

/-!
# A shared knot at an observation

`obs_likely`: in each interval inside of a curved piece there is an observation that is a knot of
all best cores, with a probability that tends to one. The proof is the one of
`TameBins.Gap.cuts_likely` and `shared_likely`, with the cuts at observations of
`UniqueKnots.exists_obs_cutter`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OneCount
open OracleCount OracleCount.CLT OracleCount.AlmostSure OracleCount.GeneralPilot
open OracleCount.LineCount (LWHP)
open FreeCuts (Knot below upto)
open TameBins TameBins.Gap
open TameBins.Normal (exists_unit)
open Rigid (LocalCut)
open UniqueKnots (ObsCut exists_obs_cutter)

variable {f g : ℝ → ℝ} {D : Set ℝ} {a b lo hi p₀ q₀ u w v : ℝ}

/-- `exists_obs_cuts` for each variable with the law of the counts. -/
theorem exists_obs_row {S κ Λ : ℝ} (hbd : Bounds g lo hi S) (hg : Continuous g)
    (hd : H1Density g) (hκ : 0 < κ) (hΛ : 1 ≤ Λ) (hK : KinkedAt g κ Λ (Icc u v))
    (hs : SteepOn Λ g u v) [IsProbabilityMeasure (densLaw g)] (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (W : Ω → Batch),
        HasCounts Q W (densLaw g) n →
      Q.real {ω | ¬ ∃ x, countIn {x} (W ω) = 1 ∧ LocalCut g n (W ω) 0 1 u v x} ≤
        C * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ))) := by
  have hΛ0 : 0 < Λ := by linarith
  have hhi : 0 < hi := hbd.lo_pos.trans_le ((hbd.low 0 (by simp)).trans (hbd.high 0 (by simp)))
  obtain ⟨B, hB, hrun⟩ := run_prob_two_unif hhi.le 0
  obtain ⟨b, p, G, hb, hp, hG⟩ := exists_obs_cutter hbd hg hd
    (show 0 < κ^3/(24*Λ^2) by positivity) hΛ hB
  obtain ⟨C, c, hC, hc, hr⟩ := hrun b p hb hp 0 le_rfl
  have hL : 0 < v - u := sub_pos.2 huv
  set ρ := √((v - u) / (2 * b)) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  refine ⟨C, c * ρ, hC, by positivity, ?_⟩
  have hT := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (b / (v - u))
  filter_upwards [hG, hT, eventually_gt_atTop 0] with n hG h2 hn Ω _ Q _ W hW
  simp only [Function.comp] at h2
  rw [div_le_iff₀ hL] at h2
  obtain ⟨N, y, y0, y1, hy⟩ := exists_row (n := n) hb hn hu hv (.inr h2)
  have hlen := (row_length hy (Nat.zero_le N) le_rfl).2
  rw [y0, y1, Nat.cast_zero, sub_zero] at hlen
  -- the number of blocks
  have hN : ρ * (n : ℝ) ^ (1/6 : ℝ) ≤ √(N : ℝ) := by
    have e : (n : ℝ) ^ (1/6 : ℝ) = √((n : ℝ) ^ (1/3 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul n.cast_nonneg]; norm_num
    rw [e, hρ, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hin {i : ℕ} (hi : i ≤ N) : u ≤ y i ∧ y i ≤ v :=
    ⟨y0 ▸ row_mono hy hb (Nat.zero_le i) hi, y1 ▸ row_mono hy hb hi le_rfl⟩
  have h2f : densLaw g ≤ 2 • densLaw g := by rw [two_smul]; exact Measure.le_add_right le_rfl
  have h3 := hr n hn g hd hbd.high G (fun c d h => (hG c d h).1) N y hy (densLaw g) h2f
    (fun x _ => by simp) (fun j hj => (hG _ _ (hy j hj)).2.1) (densLaw g) h2f
    (fun x _ => by simp) Q W W hW hW fun _ _ _ _ => rfl
  refine (measureReal_mono ?_).trans (h3.trans ?_)
  · intro ω hω j hj h
    obtain ⟨h1, -⟩ := hin hj.le
    obtain ⟨-, h2⟩ := hin (Nat.succ_le_of_lt hj)
    obtain ⟨x, hx, hx'⟩ := (hG _ _ (hy j hj)).2.2 (hs.sub h1 h2)
      (fun l r hl hlr hr ⟨z, hz, z1, z2⟩ =>
      hK.bias_low hg hκ hΛ0 hl hlr hr ⟨z, ⟨h1.trans hz.1.le, hz.2.le.trans h2⟩, z1, z2⟩)
      _ h.1 h.2.1
    exact hω ⟨x, hx, ⟨h1.trans_lt hx'.1.1, hx'.1.2.trans_le h2⟩, fun a b ha hau hvb hb' =>
      hx'.2 a b ha (hau.trans h1) (h2.trans hvb) hb'⟩
  · rw [mul_assoc c ρ]
    gcongr

/-- **Cuts at observations are likely.** -/
theorem obs_cuts_likely (hf : Density f) (hw : IsWindow f lo hi) (hp : lo ≤ p₀) (hpq : p₀ < q₀)
    (hq : q₀ ≤ hi) (hD : Icc lo hi ⊆ D) :
    LWHP f fun _ X => ∃ i, Cuts f D X lo hi p₀ q₀ (X i) := by
  have := hf.prob
  obtain ⟨g, t, s, hg, hgp, e0, e1, hsc, hmv⟩ := exists_unit hf hw
  have hk := hgp.kinked
  have hd := hk.h1
  have := hd.prob
  have hs := hsc.pos
  obtain ⟨κ, Λ, hκ, hΛ, hK⟩ := hk.exists_at
  obtain ⟨S, -, hS⟩ := hk.lip
  obtain ⟨l, r, Λ', hB⟩ := exists_bounds hg hk.pos ⟨S, hS⟩
  have hm {x y : ℝ} (h : x ≤ y) : t + s * x ≤ t + s * y := by gcongr
  have hm' {x y : ℝ} (h : x < y) : t + s * x < t + s * y := by gcongr
  have i0 : 0 ≤ t + s * p₀ := e0 ▸ hm hp
  have i1 : t + s * q₀ ≤ 1 := (hm hq).trans (by rw [e1]; norm_num)
  -- a steep part
  obtain ⟨u, v, pu, vq, huv, hst⟩ := hK univ _ _ i0 (hm' hpq) i1 ⟨_, trivial, le_rfl, hm hpq.le⟩
  have uv : u < v := sub_pos.1 ((mul_pos hκ (sub_pos.2 (hm' hpq))).trans_le huv)
  obtain ⟨C, c, hC, hc, hrow⟩ := exists_obs_row hB hg hd hκ hΛ (hK _) hst (i0.trans pu) uv
    (vq.trans i1)
  obtain ⟨A, hA, htr⟩ := Rigid.outer_transfer (law f)
  obtain ⟨φ, ⟨C', c', hc', hφ⟩, hφ'⟩ := Rigid.small_sqrt (A * C) hc
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C' * Real.exp (-(c' * (n : ℝ) ^ (1/6 : ℝ)))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => c' * (n : ℝ) ^ (1/6 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc'
    have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C')
    rw [mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ =>
    bot_le) ?_
  filter_upwards [hrow, hφ', eventually_gt_atTop 0] with n hrow h1 hn
  have h3 := hrow _ _ (moved_couple hmv n)
  -- the bad event for the sample
  set F : Set Batch := {w | ¬ ∃ x, countIn {x} (zoom t s w) = 1 ∧
    LocalCut g n (zoom t s w) (t + s * lo) (t + s * hi) (t + s * p₀) (t + s * q₀) x} with hF
  have h4 : (poissonSample (law f) n).real F = ((poissonSample (law f) n).prod
      (poissonSample (densLaw g) n)).real (Prod.fst ⁻¹' F) := by
    simp only [Measure.real]
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have h5 : (poissonSample (law f) n).real F ≤
      C * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ))) := by
    rw [h4]
    refine le_trans (measureReal_mono fun ω hω => ?_) h3
    rintro ⟨x, hx, hτ⟩
    have same : ∀ S, S ⊆ Ico (t + s * lo) (t + s * hi) →
        countIn S (mix (Ico (t+s*lo) (t+s*hi)) (zoom t s ω.1, ω.2)) =
          countIn S (zoom t s ω.1) := fun S hS => by
      rw [countIn_mix, inter_eq_left.mpr hS,
        disjoint_iff_inter_eq_empty.mp (disjoint_compl_right_iff_subset.mpr hS)]
      simp [countIn]
    have hx1 : t + s * p₀ < x := pu.trans_lt hτ.1.1
    have hx2 : x < t + s * q₀ := hτ.1.2.trans_le vq
    refine hω ⟨x, ?_, localCut_same (lo := 0) (hi := 1) ⟨⟨hx1, hx2⟩, fun a b h1 h2 h3 h4 =>
      hτ.2 a b h1 (h2.trans pu) (vq.trans h3) h4⟩ e0.ge (by rw [e1]; norm_num) fun S _ hS =>
        same S hS⟩
    rw [← hx, same]
    exact singleton_subset_iff.2 ⟨(hm hp).trans hx1.le, hx2.trans_le (hm hq)⟩
  have h6 : (iidLaw (law f) n).real (draw n ⁻¹' F) ≤
      C' * Real.exp (-(c' * (n : ℝ) ^ (1/6 : ℝ))) := by
    refine (htr n hn F).trans (le_trans ?_ (hφ n))
    refine le_trans ?_ h1
    calc _ ≤ A * √n * (C * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ)))) := by gcongr
      _ = _ := by ring
  have h7 : iidLaw (law f) n (draw n ⁻¹' F) ≤
      ENNReal.ofReal (C' * Real.exp (-(c' * (n : ℝ) ^ (1/6 : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (iidLaw (law f) n) (draw n ⁻¹' F))]
    exact ENNReal.ofReal_le_ofReal h6
  refine le_trans (measure_mono_ae ?_) h7
  filter_upwards [ae_injective f n] with X hX hbad
  rintro ⟨x, hx1, hτ⟩
  obtain ⟨i, rfl⟩ : ∃ i, t + s * X i = x := by
    by_contra! h
    simp [countIn, draw, zoom, h] at hx1
  exact hbad ⟨i, cuts_of_local hsc hg hX hD hτ⟩

/-- **A shared knot at an observation**, in each interval inside of a curved piece. -/
theorem obs_likely (hf : Density f) (hD : IsDomain f D) (h : Curved f a b) (hu : a ≤ u)
    (huw : u < w) (hw : w ≤ b) : LWHP f fun _ X => ∃ i, X i ∈ Ioo u w ∧
      ∀ s, IsBest f D X s → (X i, below X (X i)) ∈ s := by
  obtain ⟨c, hc, H⟩ := cut_shared
  obtain ⟨δ, hδ, hsub, hosc⟩ := exists_calm h (x := (u + w) / 2) ⟨by linarith, by linarith⟩ hc
    (U := Ioo u w) (Ioo_mem_nhds (by linarith) (by linarith))
  set x := (u + w) / 2
  have hin : ∀ y ∈ Icc (x - δ) (x + δ), y ∈ Ioo a b := fun y hy => (hsub hy).2
  have hlo := hin _ (left_mem_Icc.2 (by linarith : x - δ ≤ x + δ))
  have hhi := hin _ (right_mem_Icc.2 (by linarith : x - δ ≤ x + δ))
  have hDsub : Icc (x - δ) (x + δ) ⊆ D := fun y hy => hD.mem (h.pos y (hin y hy)).ne'
  have hwin : IsWindow f (x - δ) (x + δ) := by
    refine ⟨by linarith, min (x - δ - a) (b - (x + δ)),
      lt_min (by linarith [hlo.1]) (by linarith [hhi.2]), ?_⟩
    have : Ioo (x - δ - min (x - δ - a) (b - (x + δ))) (x + δ + min (x - δ - a) (b - (x + δ))) ⊆
        Ioo a b := Ioo_subset_Ioo (by linarith [min_le_left (x - δ - a) (b - (x + δ))])
          (by linarith [min_le_right (x - δ - a) (b - (x + δ))])
    exact ⟨(h.smooth.mono this).of_le (by norm_num), fun y hy => ⟨h.pos y (this hy), h.slope y (this hy)⟩⟩
  set P := ∫ y in (x - δ / 4)..(x + δ / 4), f y with hP
  have hP0 : 0 < P := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
      (fun y hy => h.pos y (hin y ⟨by linarith [hy.1], by linarith [hy.2]⟩)) (by linarith)
  have k3 : 64 * (P ^ 2 / (128 * δ) * (x + δ - (x - δ))) ≤ P ^ 2 := by
    refine le_of_eq ?_; field_simp; ring
  have c1 := shared_likely hf hD h hlo.1 (show x - δ < x - δ / 2 by linarith)
    (by linarith [hhi.2])
  have c2 := shared_likely hf hD h (show a < x + δ / 2 by linarith [hlo.1])
    (show x + δ / 2 < x + δ by linarith) hhi.2
  have c3 := cut_const hf h (hin x ⟨by linarith, by linarith⟩)
    (show 0 < P ^ 2 / (128 * δ) by positivity)
  have c8 := obs_cuts_likely (D := D) hf hwin (p₀ := x - δ / 4) (q₀ := x + δ / 4) (by linarith)
    (by linarith) (by linarith) hDsub
  have c9 := LWHP.of_ae (f := f) (P := fun n X => Function.Injective X ∧ Common f D X) fun n =>
    (ae_injective f n).and (common_knots hf hD.interval n)
  refine ((c1.and c2).and (c3.and (c8.and c9))).transfer ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X
    ⟨⟨⟨τ, t1, t2⟩, ⟨σ, r1, r2⟩⟩, c3, ⟨i, c8⟩, hX, hC⟩
  refine ⟨i, (hsub ⟨by linarith [c8.1.1], by linarith [c8.1.2]⟩).1, fun s hs => ?_⟩
  exact H f D n X a b _ _ _ _ (X i) hf hD.closed hn hX hC h hlo.1 hhi.2 hDsub
    ⟨hosc, fun p q r1 r2 r3 r4 r5 r6 => count_of_cut hf hn hX (v := x) (by linarith)
      (by linarith) k3 c3 r1 r2 r3 r4 r5 r6⟩ c8 s hs
    ⟨_, t2 s hs, t1.1.le, by simp only; linarith [t1.2]⟩
    ⟨_, r2 s hs, by simp only; linarith [r1.1], r1.2⟩

end OneCount

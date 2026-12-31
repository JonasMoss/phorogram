import CountCurve.PointSum
import CountCurve.Settle
import BrownianRange.Mean
import RandomCuts.Bump

/-! # Two bounds for the curve of a block

`curveAt_even`: one length for all bins. `curveAt_chord`: the curve is concave in price and weight
together, and at weight -9/10 the saving bounds it from below. So a small weight of the loss raises
the curve little. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local

variable {θ F : ℝ → ℝ} {m M Θ p q : ℝ}

theorem area_mean {L : ℝ} (hL : 0 ≤ L) :
    Integrable (fun W : Path => ∫ t in (0:ℝ)..L, W t) wiener ∧
      ∫ W : Path, (∫ t in (0:ℝ)..L, W t) ∂wiener = 0 := by
  have h : Integrable (fun p : ℝ × Path => p.2 p.1) ((volume.restrict (Ioc 0 L)).prod wiener) :=
    (BrownianRange.strip_eval L).integrable one_le_two
  simp only [intervalIntegral.integral_of_le hL]
  refine ⟨h.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun (t : ℝ) (W : Path) => W t) h]
  refine (setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    BrownianRange.eval_mean (le_of_lt ht.1)).trans (by simp)

/-- The mean cost of one bin. -/
theorem mean_bin (x p : ℝ) {L : ℕ} (hL : 0 < L) :
    mean x p 0 L ≤ x^2*L^3/12 - 1 + p := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have ht : Tiles 0 L [((0:ℝ),(L:ℝ))] := Tiles.cons (by linarith) (Tiles.nil _)
  obtain ⟨i1, e1⟩ := RandomCuts.inc_sq (a := 0) (c := L) le_rfl (by linarith)
  obtain ⟨i2, e2⟩ := area_mean (L := L) (by linarith)
  have i3 : Integrable (fun W : Path => W L) wiener :=
    (BrownianRange.eval_L2 (by linarith)).integrable one_le_two
  have i4 : Integrable (fun W : Path => W 0) wiener :=
    (BrownianRange.eval_L2 le_rfl).integrable one_le_two
  have e3 := BrownianRange.eval_mean (t := L) (by linarith)
  have e4 := BrownianRange.eval_mean (t := 0) le_rfl
  have i5 : Integrable (fun W : Path => 2*(x*((L:ℝ)/2*(W 0 + W L) - ∫ t in (0:ℝ)..L, W t))) wiener :=
    ((((i4.add i3).const_mul _).sub i2).const_mul _).const_mul _
  have e5 : ∫ W : Path, 2*(x*((L:ℝ)/2*(W 0 + W L) - ∫ t in (0:ℝ)..L, W t)) ∂wiener = 0 := by
    rw [integral_const_mul, integral_const_mul]
    have a1 := integral_sub ((i4.add i3).const_mul ((L:ℝ)/2)) i2
    have a2 := integral_add i4 i3
    simp only [Pi.add_apply] at a1 a2
    rw [a1, integral_const_mul, a2, e2, e3, e4]; simp
  have h := integral_mono (value_int_signed x p h0 L)
    ((integrable_const (x^2*L^3/12 + p)).sub i1 |>.add i5) fun W => by
      refine (value_le x p 0 W ht).trans (le_of_eq ?_)
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, bias, noise,
        cross, Pi.add_apply, Pi.sub_apply]
      ring
  have b1 := integral_add ((integrable_const (μ := wiener) (x^2*L^3/12 + p)).sub i1) i5
  have b2 := integral_sub (integrable_const (μ := wiener) (x^2*(L:ℝ)^3/12 + p)) i1
  simp only [Pi.add_apply, Pi.sub_apply] at h b1 b2
  rw [b1, b2, e1, e5] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  unfold mean; linarith

section
variable (P : Profile θ F m M Θ)
include P

/-- All bins of length L. -/
theorem Profile.curveAt_even {L J : ℕ} (hL : 0 < L) (hJ : 0 < J) (hd : L ∣ J) (p : ℝ)
    {b : ℝ} (hb : ∀ y ∈ Icc (0:ℝ) 1, F y*θ y^2 ≤ b) (hF : ∫ y in (0:ℝ)..1, F y = 1) :
    curveAt θ F p 0 J ≤ b*L^2/12 - 1/L + p/L := by
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  obtain ⟨k, rfl⟩ := hd
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hk : (0:ℝ) < k := by
    have : 0 < k := Nat.pos_of_mul_pos_left hJ
    exact_mod_cast this
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((P.mean_cont p h0 (L*k)).intervalIntegrable 0 1)
    (g := fun y => b*L^2/12 + p/L - 1/L*F y)
    ((intervalIntegrable_const).sub ((P.height_cont.intervalIntegrable _ _).const_mul _))
    fun y hy => by
      have hF := P.F_pos y
      have h1 := (mean_mul (θ y) (p/F y) h0 L k).trans
        (mul_le_mul_of_nonneg_left (mean_bin (θ y) (p/F y) hL) hk.le)
      rw [mul_comm k L] at h1
      have h2 : mean (θ y) (p/F y) 0 (L*k)/((L*k:ℕ):ℝ) ≤ (θ y^2*L^3/12 - 1 + p/F y)/L := by
        push_cast
        rw [div_le_div_iff₀ (by positivity) hL']
        nlinarith [mul_le_mul_of_nonneg_right h1 hL'.le]
      have h3 := mul_le_mul_of_nonneg_left h2 hF.le
      have h4 := mul_le_mul_of_nonneg_right (hb y hy) (show 0 ≤ (L:ℝ)^2/12 by positivity)
      have h5 : F y*((θ y^2*L^3/12 - 1 + p/F y)/L) = F y*θ y^2*((L:ℝ)^2/12) + p/L - 1/L*F y := by
        field_simp; ring
      linarith
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((P.height_cont.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
    hF] at h
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, mul_one] at h
  unfold curveAt; linarith

/-- **The chord** from weight -9/10 at the price p' to weight q at the price p. -/
theorem Profile.curveAt_chord {J : ℕ} (hJ : 0 < J) (hq : 0 < q) (hq' : q ≤ 1/2) (p p' : ℝ) {κ : ℝ}
    (hp : ∀ y ∈ Icc (0:ℝ) 1, 1.9*4.7^2 ≤ p'/F y)
    (hκ : ∫ y in (0:ℝ)..1, F y*(0.1266 + 19*|θ y|) ≤ κ) :
    9/10*curveAt θ F p q J - q*κ ≤
      (9/10+q)*curveAt θ F ((9/10*p + q*p')/(9/10+q)) 0 J := by
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hqa : |q| ≤ 1/2 := by rwa [abs_of_pos hq]
  have hs : 0 < 9/10+q := by linarith
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  set s := (9/10*p + q*p')/(9/10+q) with hsd
  have i1 := (P.mean_cont p hqa J).intervalIntegrable (μ := volume) 0 1
  have i2 := (P.mean_cont s h0 J).intervalIntegrable (μ := volume) 0 1
  have i3 : IntervalIntegrable (fun y => F y*(0.1266 + 19*|θ y|)) volume 0 1 :=
    (P.height_cont.mul (continuous_const.add (P.slope_cont.abs.const_smul (19:ℝ)))).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on zero_le_one ((i1.const_mul (9/10)).sub (i3.const_mul q))
    (i2.const_mul (9/10+q)) fun y hy => by
      have hF := P.F_pos y
      obtain ⟨j1, j2⟩ := saving_mean (θ y) J
      have hm := integral_mono (((value_int_signed (θ y) (p/F y) hqa J).const_mul (9/10)).sub
        (j1.const_mul q)) ((value_int_signed (θ y) (s/F y) h0 J).const_mul (9/10+q)) fun W => by
          have a1 := value_concave (θ y) (p/F y) (p'/F y) q (-(9/10)) J W
            (s := 9/10/(9/10+q)) (t := q/(9/10+q)) (by positivity) (by positivity) (by field_simp)
          have a2 := value_saving W (θ y) (hp y hy) J
          have e1 : 9/10/(9/10+q)*(p/F y) + q/(9/10+q)*(p'/F y) = s/F y := by
            rw [hsd]; field_simp
          have e2 : 9/10/(9/10+q)*q + q/(9/10+q)*(-(9/10)) = 0 := by ring
          rw [e1, e2] at a1
          have a3 := mul_le_mul_of_nonneg_left a1 hs.le
          have a4 : (9/10+q)*(9/10/(9/10+q)*value (θ y) (p/F y) q J W +
              q/(9/10+q)*value (θ y) (p'/F y) (-(9/10)) J W) =
              9/10*value (θ y) (p/F y) q J W + q*value (θ y) (p'/F y) (-(9/10)) J W := by
            field_simp
          rw [a4] at a3
          have a5 := mul_le_mul_of_nonneg_left a2 hq.le
          simp only [Pi.sub_apply]
          linarith
      have b1 := integral_sub ((value_int_signed (θ y) (p/F y) hqa J).const_mul (9/10))
        (j1.const_mul q)
      simp only [Pi.sub_apply] at hm b1
      rw [b1, integral_const_mul, integral_const_mul, integral_const_mul] at hm
      change 9/10*mean (θ y) (p/F y) q J - _ ≤ (9/10+q)*mean (θ y) (s/F y) 0 J at hm
      have c1 := mul_le_mul_of_nonneg_left j2 hq.le
      have c2 := mul_le_mul_of_nonneg_left (hm.trans' (sub_le_sub_left c1 _))
        (show 0 ≤ F y/J by positivity)
      have c3 : F y/J*(9/10*mean (θ y) (p/F y) q J - q*(J*(0.1266+19*|θ y|))) =
          9/10*(F y*(mean (θ y) (p/F y) q J/J)) - q*(F y*(0.1266+19*|θ y|)) := by field_simp
      have c4 : F y/J*((9/10+q)*mean (θ y) (s/F y) 0 J) =
          (9/10+q)*(F y*(mean (θ y) (s/F y) 0 J/J)) := by field_simp
      rwa [c3, c4] at c2
  rw [intervalIntegral.integral_sub (i1.const_mul _) (i3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have := mul_le_mul_of_nonneg_left hκ hq.le
  unfold curveAt; linarith

end

end OracleCount.CountCurve

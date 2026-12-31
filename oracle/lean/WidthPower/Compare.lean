module
public import WidthPower.Band
import Mathlib.Tactic

/-! Between two cuts where the density stays in a narrow band, the criterion for the power a is
close to a multiple of least squares, up to a term common to all partitions. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised
open Penalised.Extreme.Fast (localTerm variationCost)
open Penalised.Extreme.Fast.Bias (phi psi)

variable {a v x y l u s t L U κ N w g : ℝ} {f g₀ : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {C E : Bins}

private theorem quad (hw : 0 < w) (hκ : 0 ≤ κ) (hN : 0 ≤ N) {d V S G : ℝ} (hd : 0 ≤ d) (hI : 0 ≤ V)
    (h1 : w*d^2 ≤ S) (h2 : V^2 ≤ 2*w*G) :
    κ*S + 2*N*(2*κ*V) + 2*κ*d*N ≤ κ*(2*S+4*w^2*G+3*(N^2/w)) := by
  have e1 : 4*N*V ≤ 2*(N^2/w)+2*(w*V^2) := by
    have h := mul_nonneg (by positivity : 0 ≤ 2/w) (sq_nonneg (N-w*V))
    have e : 2/w*(N-w*V)^2 = 2*(N^2/w)+2*(w*V^2)-4*N*V := by field_simp; ring
    linarith
  have e2 : 2*d*N ≤ N^2/w+w*d^2 := by
    have h := mul_nonneg (by positivity : 0 ≤ 1/w) (sq_nonneg (N-w*d))
    have e : 1/w*(N-w*d)^2 = N^2/w+w*d^2-2*d*N := by field_simp; ring
    linarith
  have e3 := mul_le_mul_of_nonneg_left h2 hw.le
  have := mul_le_mul_of_nonneg_left (by linarith : S+4*N*V+2*d*N ≤ 2*S+4*w^2*G+3*(N^2/w)) hκ
  linarith

/-- One fine cell inside a bin of height g. -/
theorem cell_compare (h : Band a v κ L U) (hf : Dens f g₀) (hn : 0 < n) (h0 : 0 ≤ l) (hl : l < u)
    (h1 : u ≤ 1) (hw : 0 < w) (hwl : w ≤ u-l) (hwu : u-l ≤ 2*w) (hb : ∀ t ∈ Icc l u, f t ∈ Icc L U)
    (hg : g ∈ Icc L U) (hN : ∀ t ∈ Icc l u, |massErr f X l t| ≤ N) :
    |common a v L U f X u-common a v L U f X l -
      n*((u-l)*gapP a v g + gapQ a v g*(sampleMass X l u-(u-l)*g))| ≤
      n*(κ*(2*(∫ t in l..u, (f t-g)^2) + 4*w^2*(∫ t in l..u, g₀ t^2) + 3*(N^2/w))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hκ := h.nonneg
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN l ⟨le_rfl,hl.le⟩)
  let F := fun x => gapQ a v (clip L U (f x))
  obtain ⟨hac,hvar⟩ := h.test hf hl
  obtain ⟨z,hz,hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl.le)
    ((hf.cont.sub continuous_const).abs.continuousOn (s := Icc l u) (f := fun t => |f t-g|))
  have hloc := Extreme.Fast.local_bound (F := F) hf hn (e := (l,u)) ⟨h0,hl,h1⟩ hac hz (R := n*N) (by
    intro t ht
    rw [Extreme.centered_eq hf hn X h0 ht.1 (ht.2.trans h1),abs_mul,abs_of_pos hn']
    exact mul_le_mul_of_nonneg_left (hN t ht) hn'.le)
  have hFz : F z = gapQ a v (f z) := by simp only [F]; rw [clip_eq (hb z hz)]
  -- the residual
  have c1 : IntervalIntegrable (fun t => gapP a v (clip L U (f t))) volume l u :=
    (h.contP.comp hf.cont).intervalIntegrable _ _
  have hres : (∫ t in l..u, gapR a v (clip L U (f t)) g) =
      (∫ t in l..u, gapP a v (clip L U (f t))) - (u-l)*gapP a v g -
        gapQ a v g*((prim f u-prim f l)-(u-l)*g) := by
    have hc : (∫ t in l..u, gapR a v (clip L U (f t)) g) =
        ∫ t in l..u, (gapP a v (clip L U (f t)) - gapP a v g - gapQ a v g*(f t-g)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hl.le] at ht
      simp only [gapR]
      rw [clip_eq (hb t ht)]
    have c2 : IntervalIntegrable (fun t => gapQ a v g*(f t-g)) volume l u :=
      (continuous_const.mul (hf.cont.sub continuous_const)).intervalIntegrable _ _
    rw [hc,intervalIntegral.integral_sub (c1.sub intervalIntegrable_const) c2,
      intervalIntegral.integral_sub c1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
        (hf.cont.intervalIntegrable _ _) intervalIntegrable_const,prim_sub hf.cont,
      intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  have hsq : IntervalIntegrable (fun t => (f t-g)^2) volume l u :=
    ((hf.cont.sub continuous_const).pow 2).intervalIntegrable _ _
  have hresb : |∫ t in l..u, gapR a v (clip L U (f t)) g| ≤ κ*∫ t in l..u, (f t-g)^2 := by
    rw [← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hl.le
      (ae_of_all _ fun t ht => ?_) (hsq.const_mul κ)
    have ht' := Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs,clip_eq (hb t ht')]
    exact h.res (hb t ht') hg
  have hid : common a v L U f X u-common a v L U f X l -
      n*((u-l)*gapP a v g + gapQ a v g*(sampleMass X l u-(u-l)*g)) =
      n*(∫ t in l..u, gapR a v (clip L U (f t)) g) + localTerm F f X l u (F z) +
        n*((F z-gapQ a v g)*massErr f X l u) := by
    rw [common_sub h hf.cont hl.le,hres]
    unfold localTerm massErr
    ring
  have hz2 := h.lip (hb z hz) hg
  rw [← hFz] at hz2
  have hI0 : 0 ≤ ∫ t in l..u, |g₀ t| :=
    intervalIntegral.integral_nonneg_of_forall hl.le fun _ => abs_nonneg _
  have hs1 : w*|f z-g| ^2 ≤ ∫ t in l..u, (f t-g)^2 := by
    have := intervalIntegral.integral_mono_on hl.le (intervalIntegrable_const (μ := volume)
      (c := |f z-g| ^2)) hsq (fun t ht => by
        rw [← sq_abs (f t-g)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hzmin ht) 2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at this
    exact (mul_le_mul_of_nonneg_right hwl (sq_nonneg _)).trans this
  have hs2 : (∫ t in l..u, |g₀ t|)^2 ≤ 2*w*∫ t in l..u, g₀ t^2 := by
    have hq0 : 0 ≤ ∫ t in l..u, g₀ t^2 :=
      intervalIntegral.integral_nonneg_of_forall hl.le fun _ => sq_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hwu hq0)
    set V := ∫ t in l..u, |g₀ t|
    have hu := sub_pos.mpr hl
    have h3 := intervalIntegral.integral_nonneg_of_forall (μ := volume) hl.le
      (fun t => sq_nonneg (|g₀ t|-V/(u-l)))
    have e (t : ℝ) : (|g₀ t|-V/(u-l))^2 = g₀ t^2 - 2*(V/(u-l))*|g₀ t| + (V/(u-l))^2 := by
      rw [← sq_abs (g₀ t)]; ring
    simp_rw [e] at h3
    rw [intervalIntegral.integral_add ((hf.sq l u).sub ((hf.int l u).abs.const_mul _))
      intervalIntegrable_const,intervalIntegral.integral_sub (hf.sq l u)
      ((hf.int l u).abs.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul] at h3
    change 0 ≤ (∫ t in l..u, g₀ t^2) - 2*(V/(u-l))*V+(u-l)*(V/(u-l))^2 at h3
    have h4 := mul_nonneg hu.le h3
    have h5 : (u-l)*((∫ t in l..u, g₀ t^2) - 2*(V/(u-l))*V+(u-l)*(V/(u-l))^2) =
      (u-l)*(∫ t in l..u, g₀ t^2) - V^2 := by field_simp; ring
    linarith
  have hq := quad hw hκ hN0 (abs_nonneg (f z-g)) hI0 hs1 hs2
  rw [hid]
  have b1 : |n*(∫ t in l..u, gapR a v (clip L U (f t)) g)| ≤ n*(κ*∫ t in l..u, (f t-g)^2) := by
    rw [abs_mul,abs_of_pos hn']; gcongr
  have b2 : |localTerm F f X l u (F z)| ≤ n*(2*N*(2*κ*∫ t in l..u, |g₀ t|)) := by
    refine hloc.trans ?_
    have := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ 2*(n*N))
    exact this.trans_eq (by ring)
  have b3 : |n*((F z-gapQ a v g)*massErr f X l u)| ≤ n*(2*κ*|f z-g| *N) := by
    rw [abs_mul,abs_of_pos hn',abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hz2 (hN u ⟨hl.le,le_rfl⟩) (abs_nonneg _)
      (by positivity)) hn'.le
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add b1 b2) b3).trans ?_)
  have := mul_le_mul_of_nonneg_left hq hn'.le
  linarith

end OracleCount.WidthPower

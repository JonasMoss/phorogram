module
public import Penalised.BrownianPeak
import Mathlib.Tactic

/-! Supporting prices for interior ordinary count densities in the unit-width Brownian model.
See oracle/notes/count-optimism.md, section 5. -/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC
open Penalised.Local

/-- Price support for an ordinary number of bins per unit length. -/
def Supports (θ p z : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → H θ s 0 ≤ H θ p 0 + (s-p)*z

theorem price_lipschitz (θ : ℝ) :
    LipschitzWith 1 (fun p => H θ p 0) := by
  refine lipschitzWith_iff_dist_le_mul.mpr ?_
  intro p s
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have hz : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hl := H_price_le θ s p hz
  rw [abs_sub_comm] at hl
  exact abs_le.mpr ⟨by linarith, by linarith [H_price_le θ p s hz]⟩

/-- Test a single bin of integer length m, then repeat it by subadditivity. -/
theorem price_upper (θ p : ℝ) {m : ℕ} (hm : 0 < m) :
    H θ p 0 ≤ θ^2 * m^2 / 6 + 1800 * V + p / m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht : Tiles 0 m [(0,m)] := Tiles.cons (by linarith) (Tiles.nil _)
  have hv (W : Path) : value θ p 0 m W ≤ θ^2*m^3/6 + p + 600*account W m := by
    refine (value_le θ p 0 W ht).trans ?_
    have hu := (bin_coercive W θ le_rfl (by linarith : (0:ℝ)+1 ≤ m)
      le_rfl (by norm_num : |(0:ℝ)| ≤ 1/2)).2
    have hl : 0 ≤ account W 0 := add_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [bias,sub_zero] at hu
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    unfold cost at hu ⊢
    linarith only [hu,hl,charge_le W le_rfl (by linarith : (0:ℝ)+1 ≤ m)]
  have hz : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hi := (account_int m).const_mul (600:ℝ)
  have hint := integral_mono (value_int_signed θ p hz m)
    ((integrable_const (θ^2*m^3/6 + p)).add hi) hv
  simp only [Pi.add_apply] at hint
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_const_mul, account_mean] at hint
  have h : H θ p 0 ≤ mean θ p 0 m / m := by
    simpa only [H, Subadditive.lim] using
      (mean_subadditive_signed θ p hz).lim_le_div (mean_limit_signed θ p hz).bddBelow_range hm.ne'
  apply h.trans
  rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)), add_mul, div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  unfold mean
  linarith only [hint,mul_le_mul_of_nonneg_right hm' V_nonneg]

/-- A tangent to the cubic bin bias pays a fixed amount per unit of length.
Use the price to cancel its negative intercept. -/
private theorem lower_tiles (θ : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (W : Path) {a b : ℝ} {l : List Bin} (h : Tiles a b l) (ha : 0 ≤ a) :
    θ^2*d^2/16 * (b-a) - 600*(account W b-account W a) ≤
      total (cost W θ (θ^2*d^3/24) 0) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab ht ih =>
    have h0 : 0 < b-a := by linarith
    have hn : 0 ≤ noise W (a,b) := div_nonneg (sq_nonneg _) h0.le
    have htangent := mul_nonneg (sq_nonneg θ)
      (mul_nonneg (sq_nonneg (b-a-d)) (show 0 ≤ b-a+2*d by linarith))
    have hbase := (bin_coercive W θ ha hab le_rfl (by norm_num : |(0:ℝ)| ≤ 1/2)).1
    unfold risk at hbase
    simp only [bias] at hbase
    change _ ≤ cost _ _ _ _ _ + total _ _
    have hstep : cost W θ (θ^2*d^3/24) 0 (a,b) =
        cost W θ 0 0 (a,b) + θ^2*d^3/24 := by simp [cost]
    linarith only [hstep,hbase,hn,htangent,charge_le W ha hab,ih (by linarith)]

theorem price_lower (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    θ^2*d^2/16 - 1800*V ≤ H θ (θ^2*d^3/24) 0 := by
  have hp : 0 ≤ θ^2*d^3/24 := by positivity
  have hz : |(0:ℝ)| ≤ 1/2 := by norm_num
  apply ge_of_tendsto (mean_limit θ hp hz)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi := (account_int n).const_mul (600:ℝ)
  have h := integral_mono ((integrable_const (θ^2*d^2/16*n)).sub hi)
    (value_int θ hp hz n) (fun W => by
      obtain ⟨l,hl,he⟩ := attained θ (θ^2*d^3/24) 0 n W
      have h0 : 0 ≤ account W 0 := add_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      simp only [Pi.sub_apply,he]
      linarith only [lower_tiles θ hd W hl le_rfl,h0])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_const_mul, account_mean] at h
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  unfold mean
  linarith only [h,mul_le_mul_of_nonneg_right hn' V_nonneg]

/-- Every positive count density has a dual maximiser on the closed
half-line. This alone need not give a *strictly* positive price. -/
theorem support_nonnegative (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ p, 0 ≤ p ∧ Supports θ p z := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1/z)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hpos : 0 < m := by exact_mod_cast hm'
  have hg : 0 < z - 1/m := by
    rw [sub_pos, div_lt_iff₀ hm',mul_comm]
    exact (div_lt_iff₀ hz).mp hm
  let K := θ^2 * m^2 / 6 + 1800*V
  let R := |K-H θ 0 0| / (z-1/m)
  have hr : 0 ≤ R := div_nonneg (abs_nonneg _) hg.le
  let G := fun p => H θ p 0 - p*z
  have hg0 : G 0 = H θ 0 0 := by simp [G]
  have hG : ContinuousOn G (Icc 0 R) := by
    have hH := (price_lipschitz θ).continuous.continuousOn (s := Icc (0:ℝ) R)
    exact hH.sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr) hG
  refine ⟨p,hp.1,fun s hs => ?_⟩
  have hsp : G s ≤ G p := by
    rcases le_total s R with h | h
    · exact hmax (show s ∈ Icc 0 R from ⟨hs,h⟩)
    · refine le_trans ?_ (hmax (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,hr⟩))
      have hx := (le_abs_self _).trans ((div_le_iff₀ hg).mp h)
      rw [hg0]
      unfold G
      unfold K at hx
      have hb := price_upper θ s hpos
      rw [show s / (m:ℝ) = s * (1 / m) by ring] at hb
      linarith only [hx,hb]
  unfold G at hsp
  linarith

/-- Every interior count density has a finite supporting price on the
whole real line, including for zero slope. At high counts the dual
problem must allow a subsidy. -/
theorem support_interior (θ : ℝ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    ∃ p : ℝ, ∀ s : ℝ, H θ s 0 ≤ H θ p 0 + (s-p)*z := by
  obtain ⟨b,hb,hs⟩ := support_nonnegative θ hz
  let K := θ^2 / 6 + 1800*V
  let L := |K-H θ 0 0| / (1-z)
  have hl : 0 ≤ L := div_nonneg (abs_nonneg _) (sub_nonneg.mpr hz'.le)
  let G := fun p => H θ p 0 - p*z
  have hc : Continuous G := (price_lipschitz θ).continuous.sub (continuous_id.mul continuous_const)
  obtain ⟨p,_,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ((neg_nonpos.mpr hl).trans hb)) hc.continuousOn
  have h0 : H θ 0 0 ≤ G p := by
    simpa [G] using hm (show (0:ℝ) ∈ Icc (-L) b from ⟨neg_nonpos.mpr hl,hb⟩)
  have hb' : G b ≤ G p := hm (right_mem_Icc.mpr ((neg_nonpos.mpr hl).trans hb))
  refine ⟨p, fun s => ?_⟩
  have ht : G s ≤ G p := by
    rcases le_total 0 s with h|h
    · apply le_trans _ hb'
      unfold G
      linarith [hs s h]
    rcases le_total (-L) s with h'|h'
    · exact hm (show s ∈ Icc (-L) b from ⟨h',h.trans hb⟩)
    apply le_trans _ h0
    have hk := (le_abs_self _).trans ((div_le_iff₀ (sub_pos.mpr hz')).mp
      (show L ≤ -s by linarith))
    have hu := price_upper θ s (show 0 < 1 by decide)
    norm_num at hu
    unfold K at hk
    unfold G
    linarith
  unfold G at ht
  linarith

/-- A sufficient range for the positive-price construction. -/
theorem support_positive {θ d z : ℝ} (hd : 0 < d)
    (hbig : θ^2 / 6 + 3600*V < θ^2*d^2 / 48)
    (hz : 0 < z) (hz' : z ≤ 1/d) :
    ∃ p, 0 < p ∧ Supports θ p z := by
  obtain ⟨p,hp,hs⟩ := support_nonnegative θ hz
  refine ⟨p,hp.lt_of_ne fun he => ?_,hs⟩
  subst p
  have hbound := H_bounds θ le_rfl (by norm_num : |(0:ℝ)| ≤ 1/2)
  have hsup := hs (θ^2*d^3/24) (by positivity)
  have hr := price_lower θ hd.le
  have ht := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mp hz')
    (show 0 ≤ θ^2*d^2 by positivity)
  linarith only [hbig,hsup,hbound.2,hr,ht]

/-- The positive supporting prices cover an entire interval of small
count densities whenever the drift is nonzero. -/
theorem support_interval {θ : ℝ} (hθ : θ ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∀ z ∈ Ioc 0 u, ∃ p, 0 < p ∧ Supports θ p z := by
  let K := θ^2 / 6 + 3600 * V
  have h0 : 0 < θ^2 := sq_pos_of_ne_zero hθ
  obtain ⟨d,h1,h2⟩ := exists_gt (max (1:ℝ) (48*K/θ^2)) |>.imp fun _ h => max_lt_iff.mp h
  have hd : 0 < d := zero_lt_one.trans h1
  have hbig : K < θ^2*d^2/48 := by
    have hx := (div_lt_iff₀ h0).mp h2
    linarith only [hx,mul_le_mul_of_nonneg_left (show d ≤ d^2 by nlinarith) h0.le]
  exact ⟨1/d, by positivity, (div_lt_iff₀ hd).mpr (by simpa),
    fun _ hz => support_positive hd hbig hz.1 hz.2⟩

end OracleCount.HistogramAIC

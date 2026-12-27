module
public import Penalised.FastPressureUniform
public import Penalised.FastPressurePair
import Mathlib.Tactic

/-! Integration of a uniform cost inequality across piecewise slopes. No differentiability at the junctions is required. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureIntegral
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureClock PressureBase PressureTilt PressureUniform MarkedPieces
open scoped Classical

variable {F j f : ℝ → ℝ} {D S : Bins} {b U α γ L p r v K : ℝ}

def ratio (f : ℝ → ℝ) (α γ x : ℝ) := (ext f x)^γ/(ext f x)^α
def radius (f : ℝ → ℝ) (x : ℝ) := (6*ext f x/(deriv f x)^2)^((1:ℝ)/3)
def onPiece (F f : ℝ → ℝ) (α γ L p v : ℝ) (e : ℝ × ℝ) :=
  ∫ x in e.1..e.2, ((ext f x)^α / radius f x) * inc F L p (v * ratio f α γ x)
def totalInc (F f : ℝ → ℝ) (α γ L p v : ℝ) (S : Bins) :=
  ∑ e ∈ S, onPiece F f α γ L p v e

theorem ratio_bound (P : Conditions f D S b U) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ ratio f α γ x ∧ ratio f α γ x ≤ U^γ/b^α := by
  have hb := P.pos
  have hpos := hb.trans_le (P.lower x hx)
  unfold ratio
  have hu := hpos.trans_le (P.upper x hx)
  refine ⟨by positivity,?_⟩
  have h₁ := rpow_le_rpow hpos.le (P.upper x hx) hg
  have h₂ := rpow_le_rpow hb.le (P.lower x hx) ha
  exact (div_le_div_of_nonneg_right h₁ (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂)

theorem inc_cont (H : Shape F j) (hp : 0 < p) (hl : K < L) (hk : 0 ≤ K) :
    ContinuousOn (inc F L p) (Icc (-K) K) := by
  have hL := hk.trans_lt hl
  have h₁ (x) (hx : x ∈ Icc (-K) K) : 0 < 1+x/L := by
    have he := (lt_div_iff₀ hL).mpr (show -1*L < x by linarith [hx.1])
    linarith
  have hm (x) (hx : x ∈ Icc (-K) K) : 0 < moved L p x := mul_pos hp (h₁ x hx)
  have ht : ContinuousOn (fun x => pos (moved L p x)) (Icc (-K) K) := by
    refine continuousOn_const.div (ContinuousOn.sqrt ?_) (fun x hx => (sqrt_pos_of_pos (hm x hx)).ne')
    unfold moved
    fun_prop
  have hb : ContinuousOn (fun x => root (1+x/L)) (Icc (-K) K) := by
    exact (continuous_const.add (continuous_id.div_const L)).continuousOn.rpow_const
      fun x hx => Or.inl (h₁ x hx).ne'
  exact ((continuousOn_const.mul hb).mul (H.cont.comp_continuousOn ht)).sub continuousOn_const

theorem integrate (H : Shape F j) (P : Conditions f D S b U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hp : 0 < p) (hl : K < L) (hk : 0 ≤ K)
    (hv : |v| ≤ 1) (hK : U^γ/b^α ≤ K) {A B : ℝ}
    (hcost : ∀ x ∈ Icc (0:ℝ) K, v*x*A-B ≤ L * inc F L p (v*x)) :
    v * LocateLong.target f γ S * A - B * LocateLong.target f α S ≤
      L * totalInc F f α γ L p v S := by
  unfold LocateLong.target totalInc
  rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨g,s,_,_,_,hs,_,_,_,piece⟩ := P.slope e he
  obtain ⟨hl',ht,hu⟩ := P.partition.proper e (P.subset he)
  let I := Icc e.1 e.2
  let a := fun x => (6*ext f x/(g x)^2)^((1:ℝ)/3)
  have hf (x) (hx : x ∈ I) : 0 < ext f x := P.pos.trans_le (piece.lower _ hx)
  have hd (x) (hx : x ∈ I) : 0 < (g x)^2 :=
    sq_pos_of_ne_zero (abs_pos.mp (hs.trans_le (piece.steep _ hx)))
  have hpos (x) (hx : x ∈ I) : 0 < a x :=
    rpow_pos_of_pos (div_pos (mul_pos (by norm_num) (hf _ hx)) (hd _ hx)) _
  have hc : ContinuousOn a I :=
    ((continuousOn_const.mul piece.cont.continuousOn).div (piece.smooth.pow 2)
      (fun x hx => (hd x hx).ne')).rpow_const fun x hx =>
        Or.inl (div_pos (mul_pos (by norm_num) (hf x hx)) (hd x hx)).ne'
  let w := fun (t x : ℝ) => (ext f x)^t/a x
  have hw (t) : ContinuousOn (w t) I :=
    (piece.cont.continuousOn.rpow_const fun x hx => Or.inl (hf x hx).ne').div hc
      (fun x hx => (hpos x hx).ne')
  have hy (x) (hx : x ∈ I) : ratio f α γ x ∈ Icc 0 K := by
    obtain ⟨h₁,h₂⟩ := ratio_bound P ha hg (Icc_subset_Icc hl' hu hx)
    exact ⟨h₁,h₂.trans hK⟩
  have hinc : ContinuousOn (fun x => inc F L p (v * ratio f α γ x)) I := by
    have hq (t : ℝ) : ContinuousOn (fun x => (ext f x)^t) I :=
      piece.cont.continuousOn.rpow_const fun x hx => Or.inl (hf x hx).ne'
    refine (inc_cont H hp hl hk).comp (continuousOn_const.mul
      ((hq γ).div (hq α) (fun x hx => (rpow_pos_of_pos (hf x hx) _).ne'))) ?_
    intro x hx
    obtain ⟨h₁,h₂⟩ := hy x hx
    apply abs_le.mp
    change |v * ratio f α γ x| ≤ K
    rw [abs_mul,abs_of_nonneg h₁]
    exact (mul_le_of_le_one_left h₁ hv).trans h₂
  have eq (t) : LocateLong.allocationOn f t e = ∫ x in e.1..e.2, w t x := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le ht.le]
    intro x hx
    simp only [w,a,(piece.deriv x hx).deriv]
  have eq' : onPiece F f α γ L p v e =
      ∫ x in e.1..e.2, w α x * inc F L p (v * ratio f α γ x) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le ht.le]
    intro x hx
    simp only [radius,w,a,(piece.deriv x hx).deriv]
  have hi (t) := (hw t).intervalIntegrable_of_Icc ht.le (μ := volume)
  have hj := ((hw α).mul hinc).intervalIntegrable_of_Icc ht.le (μ := volume)
  rw [eq,eq,eq',← intervalIntegral.integral_const_mul,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (((hi γ).const_mul v).mul_const A) ((hi α).const_mul B)]
  refine intervalIntegral.integral_mono_on ht.le
    ((((hi γ).const_mul v).mul_const A).sub ((hi α).const_mul B)) (hj.const_mul L) ?_
  intro x hx
  have hα : 0 < (ext f x)^α := rpow_pos_of_pos (hf _ hx) _
  have hw' : 0 < w α x := div_pos hα (hpos x hx)
  have heq : w γ x = w α x * ratio f α γ x := by
    unfold w ratio
    field_simp
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left (hcost _ (hy x hx)) hw'.le]


theorem average {L p r : ℕ → ℝ} (H : Shape F j) (P : Conditions f D S b U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hp : Near L p) (hr : Near L r)
    (hk : 0 ≤ K) (hK : U^γ/b^α ≤ K) (hv : |v| ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, v * LocateLong.target f γ S * line F j (L i) (p i) (r i) -
        (v^2*K^2/6 + ε*span (p i) (r i)) * LocateLong.target f α S ≤
      L i * totalInc F f α γ (L i) (p i) v S := by
  filter_upwards [PressureUniform.uniform H hp hr (K := K) he,
    hp.large.eventually (eventually_gt_atTop 0),hp.top.eventually (eventually_gt_atTop K)]
    with i hi hp' hl
  apply integrate H P ha hg hp' hl hk hv hK
  intro x hx
  have hx' : v*x ∈ Icc (-K) K := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left hx.1 hv).trans hx.2
  have hh := hi (v*x) hx'
  rw [mul_pow] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg v)]

end OracleCount.Penalised.Extreme.Fast.PressureIntegral

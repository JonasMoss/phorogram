module
public import Penalised.FastScanSampleRate
public import Penalised.FastShort
import Mathlib.Tactic

/-! Long-bin noise on a deterministic enlargement. Both interval endpoints
are rounded outwards, then the local count modulus is used on the covering
interval. The sample-dependent endpoints themselves are never discretized. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeLongNoise
open Filter Topology Set Real MeasureTheory ScanSampleRate

variable {n : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ}
  {p q l r x d S b U M h L C : ℝ}

private abbrev Axis (S : ℝ) := Fin (⌊S⌋₊+1)
private abbrev Grid (S : ℝ) := Axis S × Axis S

private def left (p q d : ℝ) (z : Grid S) := min q (p + z.1.val*d)
private def right (p q d : ℝ) (z : Grid S) :=
  max (left p q d z) (min q (p + z.2.val*d + d))

private theorem valid_grid (hpq : p ≤ q) (hd : 0 < d) (z : Grid S) :
    p ≤ left p q d z ∧ left p q d z ≤ right p q d z ∧ right p q d z ≤ q := by
  unfold right left
  exact ⟨le_min hpq (le_add_of_nonneg_right (by positivity)),le_max_left ..,
    max_le (min_le_left ..) (min_le_left ..)⟩

private theorem locate (hd : 0 < d) (hw : q-p ≤ S*d) (hx : x ∈ Icc p q) :
    ∃ i : Axis S, p + i.val*d ≤ x ∧ x < p+i.val*d+d := by
  have h₀ := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have h₁ := (div_le_iff₀ hd).mpr ((sub_le_sub hx.2 (le_refl p)).trans hw)
  have h₂ := Nat.floor_mono h₁
  refine ⟨⟨_,Nat.lt_succ_of_le h₂⟩,?_⟩
  have h₃ := (le_div_iff₀ hd).mp (Nat.floor_le h₀)
  have h₄ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((x-p)/d))
  dsimp
  constructor <;> linarith

private theorem cover_grid (hd : 0 < d) (hw : q-p ≤ S*d)
    (hl : p ≤ l) (hr : r ≤ q) (hlen : d ≤ r-l) :
    ∃ z : Grid S, left p q d z ≤ l ∧ r ≤ right p q d z ∧
      right p q d z - left p q d z ≤ 3*(r-l) := by
  have hlr := (sub_pos.mp (hd.trans_le hlen)).le
  obtain ⟨i,hi,hi'⟩ := locate hd hw (show l ∈ Icc p q from ⟨hl,hlr.trans hr⟩)
  obtain ⟨j,hj,hj'⟩ := locate hd hw (show r ∈ Icc p q from ⟨hl.trans hlr,hr⟩)
  refine ⟨(i,j),?_⟩
  simp only [right,left,min_eq_right (hi.trans (hlr.trans hr))]
  refine ⟨hi, le_max_of_le_right (le_min hr hj'.le),?_⟩
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) ((min_le_right ..).trans (by linarith))

private theorem grid_card (hm : 0 < M) (hL : 1 ≤ L) :
    (Fintype.card (Grid (M*L^6)) : ℝ) ≤ (M+1)^2*L^12 := by
  have hp := zero_lt_one.trans_le hL
  have hi := Nat.floor_le (show 0 ≤ M*L^6 by positivity)
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [← sq,show (M+1)^2 * L^12 = ((M+1)*L^6)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith [one_le_pow₀ (n := 6) hL]) 2

def coeff (b U : ℝ) := 16 * (3*U/b+2) * 18

private theorem radius_bound {m s x ρ : ℝ} (hs : 0 ≤ s) (hx : 1 ≤ x) (hm : x ≤ m)
    (hr : s ≤ ρ*m) : (radius s x)^2 ≤ 16*(ρ+2)*x*m := by
  have he : (√(s+1)*√(2*x))^2 = (s+1)*(2*x) := by
    rw [mul_pow,sq_sqrt (by linarith),sq_sqrt (by linarith)]
  have hh : s+1+x ≤ (ρ+2)*m := by linarith
  have hh' := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hx)
  unfold radius
  nlinarith only [he,hh',sq_nonneg (√(s+1)*√(2*x)-2*x/3),sq_nonneg x]


/-- Score at real endpoints, using a modulus on a window at most
three times their separation. -/
theorem score_le (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hU : b ≤ U)
    (hn : 2 ≤ n) (hp : 0 ≤ p) (hq : q ≤ 1) (hl : p ≤ l) (hr : r ≤ q)
    (hd : 0 < d) (hlen : d ≤ r-l) (hw : q-p ≤ 3*(r-l))
    (hx : 1 ≤ 18*log L) (hv : 18*log L ≤ n*b*d)
    (he : |n * massErr f X l r| ≤ radius (n*(prim f q-prim f p)) (18*log L)) :
    score (densLaw f) (Ico l r) X ^ 2 ≤ coeff b U * log L := by
  have hu := hb.trans_le hU
  have hlr := (sub_pos.mp (hd.trans_le hlen)).le
  have hpq := hl.trans (hlr.trans hr)
  have h₀ := hp.trans hl
  have h₁ := hr.trans hq
  have ha := (hs l r h₀ hlr h₁).1
  have hz := (hs p q hp hpq hq).2
  have hm : 18*log L ≤ mean (densLaw f) n (Ico l r) := by
    rw [mass_eq hf hn h₀ hlr h₁]
    refine hv.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hlen hb.le).trans ha) (Nat.cast_nonneg _)
  have hm' := (zero_lt_one.trans_le hx).trans_le hm
  have hu' : (n:ℝ)*(prim f q - prim f p) ≤ (3*U/b) * mean (densLaw f) n (Ico l r) := by
    rw [mass_eq hf hn h₀ hlr h₁, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine hz.trans ((mul_le_mul_of_nonneg_left hw hu.le).trans
      ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3*U/b))))
    field_simp
  have h := radius_bound (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hf.mono hpq)))
    hx hm hu'
  have hc := centered_eq hf (by omega) X h₀ hlr h₁
  rw [score,div_pow,sq_sqrt hm'.le,div_le_iff₀ hm']
  rw [centered] at hc
  rw [hc,← sq_abs]
  exact ((pow_le_pow_left₀ (abs_nonneg _) he 2).trans h).trans_eq (by unfold coeff; ring)

/-- A single measurable exception controls the entire window. There are
at most (M+1)² L¹² ordered grid pairs, so the local exponent 18 leaves
a sixth-power probability bound after summation. -/
theorem finite :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f g : ℝ → ℝ} {n : ℕ} {b U M h L p q : ℝ},
    Dens f g → Slopes f b U → 0 < b → b ≤ U → 0 < M → 0 < h → 1 ≤ L → 2 ≤ n →
    0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ M*h → U*(M*h) ≤ 1/2 →
    1 ≤ 18*log L → 18*log L ≤ n*b*(h/L^6) →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real E ≤ (M+1)^2*C/L^6 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, X ∉ E → ∀ l r, p ≤ l → r ≤ q → h/L^6 ≤ r-l →
        score (densLaw f) (Ico l r) X ^ 2 ≤ coeff b U * log L := by
  obtain ⟨C,hC,hmod⟩ := local_modulus
  refine ⟨C,hC,?_⟩
  intro f g n b U M h L p q hf hs hb hU hm hh hL hn hp hpq hq hw hsmall hx hv
  have := hf.prob
  have hu := hb.trans_le hU
  have he := zero_lt_one.trans_le hC
  have hl := zero_lt_one.trans_le hL
  let S := M * L^6
  let d := h / L^6
  have hd : 0 < d := by unfold d; positivity
  have hlen : q-p ≤ S*d := hw.trans_eq (by unfold S d; field_simp)
  let a := left (S := S) p q d
  let z := right (S := S) p q d
  have hgrid (i : Grid S) : p ≤ a i ∧ a i ≤ z i ∧ z i ≤ q := valid_grid hpq hd i
  have hloc (i : Grid S) : prim f (z i) - prim f (a i) ≤ 1/2 := by
    obtain ⟨hi,hij,hj⟩ := hgrid i
    exact (hs _ _ (hp.trans hi) hij (hj.trans hq)).2.trans
      ((mul_le_mul_of_nonneg_left ((sub_le_sub hj hi).trans hw) hu.le).trans hsmall)
  choose E hE hprob hall using fun i : Grid S =>
    hmod f g hf n hn (a i) (z i) (hp.trans (hgrid i).1) (hgrid i).2.1
      ((hgrid i).2.2.trans hq) (hloc i) (18*log L) hx
  refine ⟨⋃ i, E i,MeasurableSet.iUnion hE,?_,?_⟩
  · refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum
      (s := Finset.univ) (fun i _ => hprob i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (grid_card hm hL) (by positivity :
      0 ≤ C * exp (-(18*log L)))).trans_eq ?_
    rw [exp_neg,show (18:ℝ)*log L = (↑(18:ℕ):ℝ)*log L by norm_num, exp_natCast_mul,exp_log hl]
    field_simp
  filter_upwards [ae_all_iff.mpr hall] with X hX hgood l r h₁ h₂ h₃
  obtain ⟨i,hi,hj,hw'⟩ := cover_grid hd hlen h₁ h₂ h₃
  have hlr := (sub_pos.mp (hd.trans_le h₃)).le
  exact score_le hf hs hb hU hn (hp.trans (hgrid i).1) ((hgrid i).2.2.trans hq)
    hi hj hd h₃ hw' hx hv
    (hX i (fun he' => hgood (mem_iUnion.mpr ⟨i,he'⟩)) l r hi hlr hj)


variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ}

/-- The minimum expected count of a long bin dominates the logarithmic
Bernstein parameter along every admissible subsequence. -/
theorem count_large (reg : Regime u N V H W) (hb : 0 < b) :
    ∀ᶠ i in u, 18 * log (V i) ≤ N i * b * (H i / (V i)^6) := by
  have hz := (reg.div_sqrt_count 4).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hz
  filter_upwards [reg.pos,reg.pos_n,reg.level.eventually (eventually_ge_atTop 1),
    hz.eventually (gt_mem_nhds (show 0 < b/18 by positivity))] with i hh hn hL he
  have hp := zero_lt_one.trans_le hL
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,rpow_natCast,div_pow,sq_sqrt (by positivity),
    div_lt_div_iff₀ (by positivity) (by norm_num)] at he
  have hlog : log (V i) ≤ (V i)^2 :=
    (log_le_self hp.le).trans (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 2))
  refine (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 18)).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he]

/-- A constant uniform over all positions and admissible densities.
The enlarged interval is fixed before drawing the sample. The long
interval to be scored may be chosen after seeing the entire sample. -/
theorem uniform (reg : Regime u N V H W) (hb : 0 < b) (hU : b ≤ U) (hm : 0 < M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in u, ∀ {f g : ℝ → ℝ} {p q : ℝ},
    Dens f g → Slopes f b U → 0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ M*H i →
    ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) (N i)).real E ≤ C/(V i)^6 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) (N i), X ∉ E → ∀ l r,
        p ≤ l → r ≤ q → H i / (V i)^6 ≤ r-l →
        score (densLaw f) (Ico l r) X ^ 2 ≤ C*log (V i) := by
  obtain ⟨C,hC,h⟩ := finite
  let K := max ((M+1)^2*C) (coeff b U)
  have hk : 1 ≤ K := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith : 1 ≤ M+1)) hC) (le_max_left ..)
  refine ⟨K,hk,?_⟩
  have hz := ((reg.h_zero.const_mul M).const_mul U).eventually
    (gt_mem_nhds (show U*(M*0) < 1/2 by simp))
  filter_upwards [reg.size.eventually (eventually_ge_atTop 2), reg.pos,
    reg.level.eventually (eventually_ge_atTop 1),hz,count_large reg hb,
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1)] with
    i hn hh hL hs hv hx f g p q hf hd hp hpq hq hw
  change 1 ≤ log (V i) at hx
  obtain ⟨E,hE,hprob,hall⟩ := h hf hd hb hU hm hh hL hn hp hpq hq hw hs.le (by linarith) hv
  refine ⟨E,hE,hprob.trans (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)),?_⟩
  filter_upwards [hall] with X hX he l r hl hr hw'
  exact (hX he l r hl hr hw').trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (zero_le_one.trans hx))

/-- Absorb the residual null set into the same measurable exception.
This form allows pointwise comparisons outside the exception. -/
theorem uniform_all (reg : Regime u N V H W) (hb : 0 < b) (hU : b ≤ U) (hm : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ i in u, ∀ {f g : ℝ → ℝ} {p q : ℝ},
    Dens f g → Slopes f b U → 0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ M*H i →
    ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) (N i)).real E ≤ C/(V i)^6 ∧
      ∀ X ∉ E, ∀ l r, p ≤ l → r ≤ q → H i / (V i)^6 ≤ r-l →
        score (densLaw f) (Ico l r) X ^ 2 ≤ C*log (V i) := by
  obtain ⟨C,hC,h⟩ := uniform reg hb hU hm
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [h] with i hi f g p q hf hs hp hpq hq hw
  obtain ⟨E,hE,hprob,hall⟩ := hi hf hs hp hpq hq hw
  obtain ⟨F,hsub,hF,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  have := hf.prob
  refine ⟨E ∪ F,hE.union hF,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def (s := F),hnull,ENNReal.toReal_zero,add_zero]
    exact hprob
  intro X hx
  have hu := not_or.mp hx
  exact (not_not.mp (mt (@hsub X) hu.2)) hu.1

end OracleCount.Penalised.Extreme.Fast.ShapeLongNoise

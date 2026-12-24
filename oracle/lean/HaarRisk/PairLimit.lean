module

public import HaarRisk.Normal
public import HaarRisk.Pair
public import Information.Threshold
import Mathlib.Tactic

/-! # The joint limit at two split points

Use an orthogonal pair of contrasts on the three cells of lengths 2:1:2.
The two split statistics are their projections on (√5, ±1)/√6.
The argument requires no positive lower bound on the limiting density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace OracleCount.HaarRisk.Adaptive
open SharpRisk Information
set_option maxHeartbeats 900000

private abbrev E := WithLp 2 (ℝ × ℝ)
private def coeffs (a b : ℝ) : Fin 3 → ℝ :=
  ![(√5*a+b)/2,-2*b,(-√5*a+b)/2]
private def lengths : Fin 3 → ℝ := ![2/5,1/5,2/5]

private theorem ortho (a b d : ℝ) :
    ∑ i, coeffs a b i ^ 2 * (lengths i*d) = d*(a^2+b^2) := by
  simp [coeffs,lengths,Fin.sum_univ_succ]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

private def vector (f : ℝ → ℝ) {n : ℕ} (s : ℝ) (z : ℕ → ℝ) (X : Fin n → ℝ) : E :=
  WithLp.toLp 2 (∑ j, s * cellLin f z (coeffs 1 0) (X j),
    ∑ j, s * cellLin f z (coeffs 0 1) (X j))

private theorem vec_meas (f : ℝ → ℝ) (n : ℕ) (s : ℝ) (z : ℕ → ℝ) :
    Measurable (vector f (n:=n) s z) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.prodMk <;>
    exact Finset.measurable_sum _ fun j _ =>
      ((cellLin_measurable _ _ _).comp (measurable_pi_apply j)).const_mul _

private theorem vec_inner (f : ℝ → ℝ) {n : ℕ} (s : ℝ) (z : ℕ → ℝ) (X : Fin n → ℝ) (q : E) :
    ⟪vector f s z X,q⟫ = ∑ j, s * cellLin f z (coeffs q.ofLp.1 q.ofLp.2) (X j) := by
  rw [WithLp.prod_inner_apply]
  simp only [vector,WithLp.ofLp_toLp,RCLike.inner_apply,conj_trivial,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [cellLin,coeffs,Fin.sum_univ_succ]
  ring

private abbrev Q := (gaussianReal 0 1).prod (gaussianReal 0 1)
private def target (a : ℝ) (p : ℝ × ℝ) : E := √a • WithLp.toLp 2 p
private theorem tgt_meas (a : ℝ) : Measurable (target a) :=
  (WithLp.measurable_toLp 2 (ℝ × ℝ)).const_smul (√a)

private theorem tgt_char {a : ℝ} (ha : 0 ≤ a) (q : E) :
    charFun (Q.map (target a)) q =
      Complex.exp (-((a*(q.ofLp.1^2+q.ofLp.2^2):ℝ):ℂ)/2) := by
  unfold Q target
  rw [charFun_map_smul_comp (WithLp.measurable_toLp 2 _).aemeasurable,charFun_prod,
    charFun_gaussianReal,charFun_gaussianReal,← Complex.exp_add]
  simp only [WithLp.ofLp_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    ← Complex.ofReal_pow,mul_pow,Real.sq_sqrt ha]
  push_cast
  congr 1
  ring

private theorem vec_char {f g : ℝ → ℝ} (hD : Dens f g)
    {z : ℕ → ℕ → ℝ} (hz : ∀ n, Monotone (z n)) (hz0 : ∀ n, 0 ≤ z n 0)
    (hz1 : ∀ n, z n 3 ≤ 1) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ i : Fin 3, Tendsto (fun n => n * s n^2 * cellProb f (z n) i)
      atTop (𝓝 (lengths i*a)))
    (hp0 : ∀ i : Fin 3, Tendsto (fun n => cellProb f (z n) i) atTop (𝓝 0))
    (q : E) :
    Tendsto (fun n => charFun ((iidLaw (densLaw f) n).map (vector f (s n) (z n))) q)
      atTop (𝓝 (charFun (Q.map (target a)) q)) := by
  have := hD.prob
  let w := coeffs q.ofLp.1 q.ofLp.2
  rw [tgt_char ha]
  have hlim := (tendsto_finsetSum Finset.univ
    fun i _ => (hp i).const_mul (w i ^ 2)).sub
    ((tendsto_finsetSum Finset.univ fun i _ => (hp i).const_mul (w i)).mul
      (tendsto_finsetSum Finset.univ fun i _ => (hp0 i).const_mul (w i)))
  simp only [mul_zero,Finset.sum_const_zero,sub_zero] at hlim
  have hv : Tendsto (fun n : ℕ => (n:ℝ) * ∫ u, (s n * cellLin f (z n) w u)^2 ∂densLaw f)
      atTop (𝓝 (a*(q.ofLp.1^2+q.ofLp.2^2))) := by
    rw [← ortho]
    refine hlim.congr fun n => ?_
    simp only [mul_pow,integral_const_mul,cellLin_sq hD (hz n) (hz0 n) (hz1 n),Fin.sum_univ_succ]
    ring
  have hb : Tendsto (fun n => |s n| * ∑ i, |w i|) atTop (𝓝 0) := by simpa using hs.abs.mul_const _
  refine (charFun_row (μ:=densLaw f) (Y:=fun n u => s n * cellLin f (z n) w u)
    (fun n => (cellLin_measurable f _ _).const_mul _) (fun n u => ?_) hb
    (fun n => ?_) hv).congr fun n => ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (cellLin_bound hD (hz n) (hz0 n) (hz1 n) u) (abs_nonneg _)
  · rw [integral_const_mul,cellLin_mean hD (hz n) (hz0 n) (hz1 n),mul_zero]
  · rw [charFun_apply,integral_map (vec_meas _ _ _ _).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [vec_inner,w]
    rw [mul_comm]

private theorem vec_limit {f g : ℝ → ℝ} (hD : Dens f g)
    {z : ℕ → ℕ → ℝ} (hz : ∀ n, Monotone (z n)) (hz0 : ∀ n, 0 ≤ z n 0)
    (hz1 : ∀ n, z n 3 ≤ 1) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ i : Fin 3, Tendsto (fun n => n * s n^2 * cellProb f (z n) i)
      atTop (𝓝 (lengths i*a)))
    (hp0 : ∀ i : Fin 3, Tendsto (fun n => cellProb f (z n) i) atTop (𝓝 0))
    {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => ∫ X, min H (pairSq (vector f (s n) (z n) X).ofLp)
      ∂iidLaw (densLaw f) n) atTop (𝓝 (∫ p, min H (a * pairSq p) ∂Q)) := by
  have := hD.prob
  let W (n : ℕ) := vector f (n:=n) (s n) (z n)
  have hw (n) : Measurable (W n) := vec_meas _ _ _ _
  have ht := tgt_meas a
  let μ : ℕ → ProbabilityMeasure E := fun n =>
    ⟨(iidLaw (densLaw f) n).map (W n),inferInstance⟩
  let ν : ProbabilityMeasure E := ⟨Q.map (target a),inferInstance⟩
  have h : Tendsto μ atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr (vec_char hD hz hz0 hz1 hs ha hp hp0)
  let φ := fun v : E => min H (pairSq v.ofLp)
  have hφ : Continuous φ := by unfold φ pairSq; fun_prop
  have h' := weak_dominated h (φ:=φ) (G:=fun _ => H) hφ continuous_const
    (fun p => le_min hH (by unfold pairSq; positivity)) (fun p => min_le_left _ _)
    (fun _ => integrable_const _) (integrable_const _) (b:=fun _ => H) (fun _ => by simp) (by simp)
  change Tendsto (fun n => ∫ y, φ y ∂(iidLaw (densLaw f) n).map (W n)) atTop
    (𝓝 (∫ y, φ y ∂Q.map (target a))) at h'
  rw [integral_map ht.aemeasurable hφ.aestronglyMeasurable] at h'
  have e (p : ℝ × ℝ) : φ (target a p) = min H (a * pairSq p) := by
    simp only [φ,pairSq,target,WithLp.ofLp_smul,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    rw [mul_min_of_nonneg _ _ ha]
    have es := Real.sq_sqrt ha
    congr 2 <;> ring_nf <;> rw [es] <;> ring
  simp_rw [e] at h'
  exact h'.congr fun n => integral_map (hw n).aemeasurable hφ.aestronglyMeasurable

private def cuts (l r : ℝ) (i : ℕ) :=
  if i = 0 then l else if i = 1 then l+2/5*(r-l) else if i = 2 then l+3/5*(r-l) else r

private theorem vec_exact {n : ℕ} (hn : 0 < n) {l r : ℝ} (hlr : l < r)
    (f : ℝ → ℝ) (X : Fin n → ℝ) :
    pairSq (vector f (√(n*(r-l)))⁻¹ (cuts l r) X).ofLp =
      min (noiseEnergy f X l (l+2/5*(r-l)) r) (noiseEnergy f X l (l+3/5*(r-l)) r) := by
  let b := l+2/5*(r-l)
  let c := l+3/5*(r-l)
  have hb : l < b := by unfold b; linarith
  have hc : b < c := by unfold b c; linarith
  have hd : c < r := by unfold c; linarith
  have hw := sub_pos.mpr hlr
  simp only [pairSq,vector,WithLp.ofLp_toLp,← Finset.mul_sum,cellLin_sum,
    Fin.sum_univ_succ,noiseEnergy]
  simp [coeffs,cuts]
  rw [← massErr_join hb.le (hc.trans hd).le,← massErr_join hc.le hd.le,
    ← massErr_join hb.le hc.le]
  have he₁ : r-b = 3/5*(r-l) := by unfold b; ring
  have he₂ : r-c = 2/5*(r-l) := by unfold c; ring
  rw [he₁,he₂]
  dsimp only [b,c]
  have hs : (√5)^4 = 25 := by rw [show (√5)^4=((√5)^2)^2 by ring,Real.sq_sqrt (by positivity)]; norm_num
  congr 1 <;> field_simp <;> ring_nf <;> simp only [hs,Real.sq_sqrt hw.le,Real.sq_sqrt (Nat.cast_nonneg n),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] <;> ring

/-- Joint clipped risk of the two split points in a shrinking interval. -/
public theorem pair_limit {f g : ℝ → ℝ} (hD : Dens f g)
    {l r : ℕ → ℝ} {x t H : ℝ}
    (hbins : ∀ᶠ n in atTop, 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1)
    (hl : Tendsto l atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 x)) (ht : 0 < t)
    (hw : Tendsto (fun n => widthScale n*(r n-l n)) atTop (𝓝 t)) (hH : 0 ≤ H) :
    Tendsto (fun n => ∫ X, min H
      (min (noiseEnergy f X (l n) (l n+2/5*(r n-l n)) (r n))
           (noiseEnergy f X (l n) (l n+3/5*(r n-l n)) (r n))) ∂iidLaw (densLaw f) n)
      atTop (𝓝 (∫ p, min H (f x * pairSq p) ∂(gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  let z (n : ℕ) := if 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1 then cuts (l n) (r n) else fun _ => 0
  let s := fun n : ℕ => (√(n*(r n-l n)))⁻¹
  have hz (n) : Monotone (z n) := by
    unfold z
    split
    · rename_i hn
      intro i j hij
      have := hn.2.1
      unfold cuts
      split_ifs <;> first | omega | linarith
    · exact monotone_const
  have hz0 (n) : 0 ≤ z n 0 := by
    unfold z
    split
    · rename_i hn; exact hn.1
    · exact le_rfl
  have hz1 (n) : z n 3 ≤ 1 := by
    unfold z
    split
    · rename_i hn; exact hn.2.2
    · exact zero_le_one
  have hs : Tendsto s atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    have hm : Tendsto widthScale atTop atTop := cbrt_tendsto
    refine (Tendsto.atTop_mul_pos ht ((tendsto_pow_atTop two_ne_zero).comp hm) hw).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← scale_cube n]
    ring
  have hzt (i : ℕ) : Tendsto (fun n => z n i) atTop (𝓝 x) := by
    have hcut (a : ℝ) : Tendsto (fun n => l n + a*(r n-l n)) atTop (𝓝 x) := by
      simpa using hl.add ((hr.sub hl).const_mul a)
    have h : Tendsto (fun n => cuts (l n) (r n) i) atTop (𝓝 x) := by
      by_cases h0 : i = 0
      · simpa [cuts,h0] using hl
      by_cases h1 : i = 1
      · simpa [cuts,h1] using hcut (2/5)
      by_cases h2 : i = 2
      · simpa [cuts,h2] using hcut (3/5)
      simpa [cuts,h0,h1,h2] using hr
    refine h.congr' ?_
    filter_upwards [hbins] with n hn
    simp only [z,ite_eq_left hn]
  have hlen (i : Fin 3) : ∀ᶠ n in atTop,
      z n (i.val+1) - z n i = lengths i*(r n-l n) := by
    filter_upwards [hbins] with n hn
    fin_cases i <;> simp [z,hn,cuts,lengths] <;> ring
  have hp (i : Fin 3) : Tendsto (fun n => n * s n^2 * cellProb f (z n) i)
      atTop (𝓝 (lengths i*f x)) := by
    have hpos : 0 < lengths i := by fin_cases i <;> norm_num [lengths]
    have hlt : ∀ᶠ n in atTop, z n i < z n (i.val+1) := by
      filter_upwards [hbins,hlen i] with n hn he
      exact sub_pos.mp (he.symm ▸ mul_pos hpos (sub_pos.mpr hn.2.1))
    refine ((mean_tendsto hD.cont hlt (hzt i) (hzt (i.val+1))).const_mul (lengths i)).congr' ?_
    filter_upwards [hbins,hlen i,eventually_gt_atTop 0] with n hn he hn0
    have hp' := sub_pos.mpr hn.2.1
    simp only [s,cellProb,inv_pow,Real.sq_sqrt (show 0 ≤ (n:ℝ)*(r n-l n) by positivity),he]
    field_simp
  have hp0 (i : Fin 3) : Tendsto (fun n => cellProb f (z n) i) atTop (𝓝 0) := by
    have hc := prim_cont hD.cont
    simpa only [sub_self,Function.comp_apply,cellProb] using
      (hc.continuousAt.tendsto.comp (hzt (i.val+1))).sub (hc.continuousAt.tendsto.comp (hzt i))
  refine (vec_limit hD hz hz0 hz1 hs (hD.nonneg x) hp hp0 hH).congr' ?_
  filter_upwards [hbins,eventually_gt_atTop 0] with n hn hn0
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [s,z,ite_eq_left hn,vec_exact hn0 hn.2.1]

end OracleCount.HaarRisk.Adaptive

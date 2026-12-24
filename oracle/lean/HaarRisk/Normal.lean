module

public import SharpRisk.BlockCounts
public import SharpRisk.Interior
public import HaarRisk.Tree
import Mathlib.Tactic

/-! Limit law of an empirical Haar coefficient on a shrinking two-cell partition. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.HaarRisk
open SharpRisk

/-- Extend rows to missing sample sizes by diluting the last available row,
keeping its variance times sample size invariant. -/
private theorem row_subseq {μ : Measure ℝ} [IsProbabilityMeasure μ] {N : ℕ → ℕ}
    (hN : StrictMono N) {Y : ℕ → ℝ → ℝ} {β : ℕ → ℝ} {v : ℝ}
    (hm : ∀ n, Measurable (Y n)) (hb : ∀ n x, |Y n x| ≤ β n) (hβ : Tendsto β atTop (𝓝 0))
    (h0 : ∀ n, ∫ x, Y n x ∂μ = 0)
    (hv : Tendsto (fun n : ℕ => (N n:ℝ) * ∫ x, Y n x ^ 2 ∂μ) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => ∫ X : Fin (N n) → ℝ, Complex.exp
      (Complex.I * ((∑ i, Y n (X i) : ℝ) : ℂ)) ∂iidLaw μ (N n)) atTop
        (𝓝 (Complex.exp (-(v:ℂ)/2))) := by
  let k := fun j => Nat.findGreatest (fun i => N i ≤ j) j
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (N i)] with j hij h
    exact Nat.le_findGreatest hij h
  have hk' (j) (hj : N 0 ≤ j) : N (k j) ≤ j :=
    Nat.findGreatest_spec (P := fun i => N i ≤ j) (Nat.zero_le j) hj
  have ek (n) : k (N n) = n := by
    apply le_antisymm (hN.le_iff_le.mp (hk' _ (hN.monotone (Nat.zero_le n))))
    exact Nat.le_findGreatest (hN.id_le n) (le_refl _)
  let s := fun j => √((N (k j):ℝ) / j)
  have hs : Tendsto (fun j => s j * β (k j)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hβ.comp hk)
    · exact Eventually.of_forall fun j => mul_nonneg (Real.sqrt_nonneg _)
        ((abs_nonneg _).trans (hb _ 0))
    filter_upwards [eventually_ge_atTop (N 0)] with j hj
    apply mul_le_of_le_one_left ((abs_nonneg _).trans (hb _ 0))
    exact Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by exact_mod_cast hk' j hj) (by positivity))
  have hv' : Tendsto (fun j : ℕ => (j:ℝ) * ∫ x, (s j * Y (k j) x)^2 ∂μ) atTop (𝓝 v) := by
    refine (hv.comp hk).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    simp only [Function.comp_apply,mul_pow,integral_const_mul,s,Real.sq_sqrt (by positivity :
      0 ≤ (N (k j):ℝ)/j)]
    field_simp
  have h := charFun_row (μ := μ) (Y := fun j x => s j * Y (k j) x)
    (fun j => (hm _).const_mul _) (fun j x => by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ s j from Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hb _ x) (Real.sqrt_nonneg _)) hs
      (fun j => by rw [integral_const_mul,h0,mul_zero]) hv'
  refine (h.comp hN.tendsto_atTop).congr' ?_
  filter_upwards [hN.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp,s,ek,div_self (show (N n:ℝ) ≠ 0 by positivity),Real.sqrt_one,one_mul]

private theorem truncated_limit {N : ℕ → ℕ} {μ : ∀ n, Measure (Fin (N n) → ℝ)}
    [∀ n, IsProbabilityMeasure (μ n)] {W : ∀ n, (Fin (N n) → ℝ) → ℝ}
    (hw : ∀ n, Measurable (W n)) {a : ℝ} (ha : 0 ≤ a)
    (hchar : ∀ t, Tendsto (fun n => charFun ((μ n).map (W n)) t) atTop
      (𝓝 (Complex.exp (-((a*t^2:ℝ) : ℂ)/2)))) {c : ℕ → ℝ} {C : ℝ}
    (hc : Tendsto c atTop (𝓝 C)) (hC : 0 ≤ C) :
    Tendsto (fun n => ∫ X, min (c n) (W n X ^ 2) ∂μ n) atTop
      (𝓝 (∫ z, min C (a*z^2) ∂gaussianReal 0 1)) := by
  let Q := gaussianReal 0 1
  let S := fun z : ℝ => √a * z
  have hs : Measurable S := measurable_const.mul measurable_id
  let ρ : ℕ → ProbabilityMeasure ℝ := fun n => ⟨(μ n).map (W n),inferInstance⟩
  let η : ProbabilityMeasure ℝ := ⟨Q.map S,inferInstance⟩
  have ht : Tendsto ρ atTop (𝓝 η) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    change Tendsto _ _ (𝓝 (charFun (Q.map S) t))
    have e : charFun (Q.map S) t = Complex.exp (-((a*t^2:ℝ) : ℂ)/2) := by
      change charFun (Q.map (fun z => √a * id z)) t = _
      unfold Q
      rw [charFun_map_mul_comp (f := id) aemeasurable_id,Measure.map_id ,charFun_gaussianReal]
      rw [← Complex.ofReal_pow,mul_pow,Real.sq_sqrt ha]
      push_cast
      congr 1
      ring
    rw [e]
    exact hchar t
  let φ := fun z : ℝ => min C (z^2)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have h := weak_dominated ht (φ := φ) (G := fun _ => C) hφ continuous_const
    (fun z => le_min hC (sq_nonneg _)) (fun z => min_le_left _ _) (fun n => integrable_const _)
    (integrable_const _) (b := fun _ => C) (fun n => by simp) (by simp)
  have h1 : Tendsto (fun n => ∫ X, min C (W n X ^ 2) ∂μ n) atTop
      (𝓝 (∫ z, min C (a*z^2) ∂Q)) := by
    change Tendsto (fun n => ∫ y, φ y ∂(μ n).map (W n)) atTop (𝓝 (∫ y, φ y ∂Q.map S)) at h
    rw [integral_map hs.aemeasurable hφ.aestronglyMeasurable] at h
    simp only [φ,S,mul_pow,Real.sq_sqrt ha] at h
    refine h.congr fun n => ?_
    exact integral_map (hw n).aemeasurable hφ.aestronglyMeasurable
  apply tendsto_of_tendsto_of_dist h1
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (show Tendsto (fun n => |C-c n|) atTop (𝓝 0)
    by simpa using (hc.const_sub C).abs)
  intro n
  have hi (b : ℝ) : Integrable (fun X => min b (W n X ^ 2)) (μ n) :=
    Integrable.of_mem_Icc (min b 0) b (by fun_prop) (ae_of_all _ fun X =>
      ⟨min_le_min le_rfl (sq_nonneg _),min_le_left _ _⟩)
  rw [dist_eq_norm,← integral_sub (hi _) (hi _)]
  have he : ∀ᵐ X ∂μ n, ‖min C (W n X ^ 2)-min (c n) (W n X ^ 2)‖ ≤ |C-c n| := by
    filter_upwards with X
    rw [Real.norm_eq_abs]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
    rw [sub_self,abs_zero]; exact abs_nonneg _
  simpa using norm_integral_le_of_norm_le_const he

private theorem combo_char {f g : ℝ → ℝ} (hD : Dens f g)
    {N : ℕ → ℕ} (hN : StrictMono N) {m : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (he : ∀ n, m n ^ 3 = (N n:ℝ))
    {z : ℕ → ℕ → ℝ} (hz : ∀ n, Monotone (z n)) (hz0 : ∀ n, 0 ≤ z n 0) (hz1 : ∀ n, z n 2 ≤ 1)
    {w : ℕ → Fin 2 → ℝ} {W p : Fin 2 → ℝ}
    (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (W i)))
    (hp : ∀ i : Fin 2, Tendsto (fun n => m n * cellProb f (z n) i) atTop (𝓝 (p i)))
    {a : ℝ} (ha : ∑ i, W i ^ 2 * p i = a)
    (t : ℝ) :
    Tendsto (fun n => charFun ((iidLaw (densLaw f) (N n)).map
      (fun X => ∑ j, (m n)⁻¹ * cellLin f (z n) (w n) (X j))) t) atTop
      (𝓝 (Complex.exp (-((a*t^2:ℝ) : ℂ)/2))) := by
  have := hD.prob
  have hinv := tendsto_inv_atTop_zero.comp hm
  have hp0 (i : Fin 2) : Tendsto (fun n => cellProb f (z n) i) atTop (𝓝 0) := by
    have h := (hp i).mul hinv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]; field_simp
  have hlim := ((tendsto_finsetSum Finset.univ
    fun i _ => ((hw i).pow 2).mul (hp i)).sub
    ((tendsto_finsetSum Finset.univ fun i _ => (hw i).mul (hp i)).mul
      (tendsto_finsetSum Finset.univ fun i _ => (hw i).mul (hp0 i)))).mul_const (t^2)
  simp only [ha,mul_zero,Finset.sum_const_zero,sub_zero] at hlim
  let Y := fun n x => (t * (m n)⁻¹) * cellLin f (z n) (w n) x
  have hv : Tendsto (fun n => (N n:ℝ) * ∫ x, Y n x ^ 2 ∂densLaw f) atTop (𝓝 (a*t^2)) := by
    refine hlim.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    simp only [Y,mul_pow]
    rw [integral_const_mul,cellLin_sq hD (hz n) (hz0 n) (hz1 n),← he]
    simp only [Fin.sum_univ_two]
    field_simp
  have hb := (hinv.const_mul t).abs.mul (tendsto_finsetSum Finset.univ fun i _ => (hw i).abs)
  simp only [mul_zero,abs_zero,zero_mul,Function.comp_apply] at hb
  refine (row_subseq (μ := densLaw f) hN (Y := Y)
    (fun n => (cellLin_measurable f _ _).const_mul _) (fun n x => ?_) hb
    (fun n => ?_) hv).congr fun n => ?_
  · unfold Y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (cellLin_bound hD (hz n) (hz0 n) (hz1 n) x) (abs_nonneg _)
  · unfold Y
    rw [integral_const_mul,cellLin_mean hD (hz n) (hz0 n) (hz1 n),mul_zero]
  · have hmeas : Measurable (fun X : Fin (N n) → ℝ =>
        ∑ j, (m n)⁻¹ * cellLin f (z n) (w n) (X j)) :=
      Finset.measurable_sum _ fun j _ =>
        ((cellLin_measurable _ _ _).comp (measurable_pi_apply j)).const_mul _
    rw [charFun_apply_real,integral_map hmeas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [Y,← Finset.mul_sum]
    push_cast
    congr 1
    ring
private def weights (u v : ℝ) : Fin 2 → ℝ :=
  ![v / √(u*v*(u+v)), -u / √(u*v*(u+v))]

private theorem noise_sq {n : ℕ} {l t r m : ℝ} (hm : 0 < m) (he : m^3 = (n:ℝ))
    (hl : l < t) (hr : t < r) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    ((m⁻¹ * (weights (m*(t-l)) (m*(r-t)) 0 * (n * massErr f X l t) +
      weights (m*(t-l)) (m*(r-t)) 1 * (n * massErr f X t r)))^2) =
      noiseEnergy f X l t r := by
  rw [noiseEnergy,← massErr_join hl.le hr.le,← he]
  have ha := sub_pos.mpr hl
  have hb := sub_pos.mpr hr
  have hc := sub_pos.mpr (hl.trans hr)
  simp only [weights,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  have ee : m*(t-l)+m*(r-t)=m*(r-l) := by ring
  rw [ee]
  field_simp
  ring

set_option maxHeartbeats 600000 in
/-- The clipped noise energy of a split converges to a clipped squared normal.
The two child widths may differ, and only their positive rescaled limits matter. -/
public theorem noise_limit {f g : ℝ → ℝ} (hD : Dens f g)
    {N : ℕ → ℕ} (hN : StrictMono N) {l t r c : ℕ → ℝ} {x u v C : ℝ}
    (hbins : ∀ n, 0 ≤ l n ∧ l n < t n ∧ t n < r n ∧ r n ≤ 1)
    (hl : Tendsto l atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 x))
    (hu : 0 < u) (hv : 0 < v)
    (hu' : Tendsto (fun n => (N n:ℝ)^(1/3:ℝ)*(t n-l n)) atTop (𝓝 u))
    (hv' : Tendsto (fun n => (N n:ℝ)^(1/3:ℝ)*(r n-t n)) atTop (𝓝 v))
    (hc : Tendsto c atTop (𝓝 C)) (hC : 0 ≤ C) :
    Tendsto (fun n => ∫ X, min (c n) (noiseEnergy f X (l n) (t n) (r n))
      ∂iidLaw (densLaw f) (N n)) atTop
      (𝓝 (∫ z, min C (f x*z^2) ∂gaussianReal 0 1)) := by
  have := hD.prob
  let m := fun n => (N n:ℝ)^(1/3:ℝ)
  let U := fun n => m n*(t n-l n)
  let V := fun n => m n*(r n-t n)
  let z := fun n (i : ℕ) => if i = 0 then l n else if i = 1 then t n else r n
  let w := fun n => weights (U n) (V n)
  let p : Fin 2 → ℝ := ![u*f x,v*f x]
  have hm : Tendsto m atTop atTop := cbrt_tendsto.comp hN.tendsto_atTop
  have he (n) : m n ^ 3 = (N n:ℝ) := by
    unfold m
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hz (n) : Monotone (z n) := by
    intro i j hij
    obtain ⟨_,h1,h2,_⟩ := hbins n
    unfold z
    split_ifs <;> first | omega | linarith
  have hw (i : Fin 2) : Tendsto (fun n => w n i) atTop (𝓝 (weights u v i)) := by
    have hs := ((hu'.mul hv').mul (hu'.add hv')).sqrt
    have hp : √(u*v*(u+v)) ≠ 0 := by positivity
    fin_cases i
    · exact hv'.div hs hp
    · exact hu'.neg.div hs hp
  have hp (i : Fin 2) : Tendsto (fun n => m n * cellProb f (z n) i) atTop (𝓝 (p i)) := by
    fin_cases i
    · have hlt (n) := (hbins n).2.1
      refine (hu'.mul (mean_tendsto hD.cont (Eventually.of_forall hlt) hl ht)).congr fun n => ?_
      change m n*(t n-l n)*((prim f (t n)-prim f (l n))/(t n-l n)) =
        m n*(prim f (t n)-prim f (l n))
      rw [mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr (hlt n)).ne']
    · have hlt (n) := (hbins n).2.2.1
      refine (hv'.mul (mean_tendsto hD.cont (Eventually.of_forall hlt) ht hr)).congr fun n => ?_
      change m n*(r n-t n)*((prim f (r n)-prim f (t n))/(r n-t n)) =
        m n*(prim f (r n)-prim f (t n))
      rw [mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr (hlt n)).ne']
  have ha : ∑ i, weights u v i ^ 2 * p i = f x := by
    simp only [Fin.sum_univ_two,weights,p,Matrix.cons_val_zero,Matrix.cons_val_one,
      div_pow,Real.sq_sqrt (by positivity : 0 ≤ u*v*(u+v))]
    field_simp
    ring
  let W := fun n (X : Fin (N n) → ℝ) => ∑ j, (m n)⁻¹ * cellLin f (z n) (w n) (X j)
  have hw' (n) : Measurable (W n) :=
    Finset.measurable_sum _ fun j _ =>
      ((cellLin_measurable _ _ _).comp (measurable_pi_apply j)).const_mul _
  have h := truncated_limit (μ := fun n => iidLaw (densLaw f) (N n)) hw' (hD.nonneg x)
    (combo_char hD hN hm he hz (fun n => (hbins n).1) (fun n => (hbins n).2.2.2) hw hp ha) hc hC
  refine h.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [W]
  rw [← Finset.mul_sum,cellLin_sum,Fin.sum_univ_two]
  exact congrArg (min (c n)) (noise_sq hn (he n) (hbins n).2.1 (hbins n).2.2.1 f X)

end OracleCount.HaarRisk

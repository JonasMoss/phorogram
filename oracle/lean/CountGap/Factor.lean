module

public import CountGap.Defs
import PhiFinite.LossBend
import PriceLimit.VisitMean
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-! # The exponential moment splits into factors

`factor_le`: the mean of g(W_q - W_p) exp(-(sav + adds)/(2ε)) is at most the mean of g times one
factor 2√max(ε, β) for each label β and one factor `leafMean` for each bin. The proof is by
induction on the merge order. In a bin, `add` only depends on the bridge, which is independent of
the increment. At a node the two sides are independent, and `rem` is a square of a normal variable
that is independent of the sum of the two increments. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh

variable {ε δ : ℝ} {p q k : ℕ} {W W' : ℕ → ℝ}

/-! ### Measurability -/

private theorem rem_cont (δ : ℝ) (p k q : ℕ) : Continuous fun W : ℕ → ℝ => rem δ W p k q := by
  have h (i j : ℕ) : Continuous fun W : ℕ → ℝ => bin δ W i j :=
    continuous_finsetSum _ fun _ _ => cst_continuous δ i j _
  exact ((h _ _).add (h _ _)).sub (h _ _)

private theorem add_cont (δ : ℝ) (p q : ℕ) : Continuous fun W : ℕ → ℝ => add δ W p q := by
  refine Continuous.finset_sup'_apply _ fun k _ => ?_
  split_ifs
  · exact (rem_cont δ p k q).neg
  · exact continuous_const

/-- `add` is a measurable function of the path. -/
theorem add_meas (δ : ℝ) (p q : ℕ) : Measurable fun W : ℕ → ℝ => add δ W p q :=
  (add_cont δ p q).measurable

/-- `sav` is a measurable function of the path. -/
theorem sav_meas (ε δ : ℝ) (T : Mrg) (p q : ℕ) :
    Measurable fun W : ℕ → ℝ => T.sav ε δ W p q := by
  induction T generalizing p q with
  | leaf => exact measurable_const
  | node k β L R hL hR =>
    exact ((rem_cont δ p k q).measurable.const_mul _).add ((hL _ _).add (hR _ _))

private theorem adds_leaf (δ : ℝ) (W : ℕ → ℝ) (p q : ℕ) : Mrg.leaf.adds δ W p q = add δ W p q := by
  simp [Mrg.adds, Mrg.bins]

private theorem adds_node (δ : ℝ) (W : ℕ → ℝ) (k : ℕ) (β : ℝ) (L R : Mrg) (p q : ℕ) :
    (Mrg.node k β L R).adds δ W p q = L.adds δ W p k + R.adds δ W k q := by
  simp [Mrg.adds, Mrg.bins]

/-- `adds` is a measurable function of the path. -/
theorem adds_meas (δ : ℝ) (T : Mrg) (p q : ℕ) :
    Measurable fun W : ℕ → ℝ => T.adds δ W p q := by
  induction T generalizing p q with
  | leaf => simpa only [adds_leaf] using add_meas δ p q
  | node k β L R hL hR => simp only [adds_node]; exact (hL p k).add (hR k q)

/-! ### Only increments and bridges matter -/

private theorem ok_lt {T : Mrg} (h : T.Ok δ p q) : p < q := by
  induction T generalizing p q with
  | leaf => exact h
  | node k β L R hL hR => exact (hL h.2.2.1).trans (hR h.2.2.2)

/-- `rem` is a square minus the bias. -/
theorem rem_eq (hδ : 0 < δ) (W : ℕ → ℝ) (h1 : p < k) (h2 : k < q) : rem δ W p k q =
    (wid δ k q * (W k - W p) - wid δ p k * (W q - W k))^2 /
      (wid δ p k * wid δ k q * wid δ p q) - wid δ p k * wid δ k q * wid δ p q / 4 := by
  rw [rem, bin, bin, bin, stepOf_cst hδ (h1.trans h2), stepOf_cst hδ h1, stepOf_cst hδ h2]
  have a1 := wid_pos hδ h1
  have a2 := wid_pos hδ h2
  rw [← wid_add δ p k q]
  have a3 := add_pos a1 a2
  field_simp
  ring

/-- An affine change of the path does not change `add`. -/
theorem add_affine (hδ : 0 < δ) (c s : ℝ) (h : ∀ k, p ≤ k → k ≤ q → W' k = W k + c + s*k) :
    add δ W' p q = add δ W p q := by
  refine Finset.sup'_congr _ rfl fun k hk => ?_
  split_ifs with h1
  · have h2 : k < q := by
      rcases Finset.mem_insert.1 hk with rfl | hk
      · omega
      · exact (Finset.mem_Ioo.1 hk).2
    rw [rem_eq hδ W' h1 h2, rem_eq hδ W h1 h2, h p le_rfl (by omega), h k h1.le h2.le,
      h q (by omega) le_rfl]
    congr 4
    unfold wid; ring
  · rfl

/-- `sav` and `adds` only depend on the increments between p and q. -/
private theorem sums_shift (hδ : 0 < δ) (c : ℝ) {T : Mrg} (hT : T.Ok δ p q)
    (h : ∀ k, p ≤ k → k ≤ q → W' k = W k + c) :
    T.sav ε δ W' p q = T.sav ε δ W p q ∧ T.adds δ W' p q = T.adds δ W p q := by
  induction T generalizing p q with
  | leaf =>
    rw [adds_leaf, adds_leaf]
    exact ⟨rfl, add_affine hδ c 0 fun k h1 h2 => by rw [h k h1 h2]; ring⟩
  | node k β L R hL hR =>
    have h1 := ok_lt hT.2.2.1
    have h2 := ok_lt hT.2.2.2
    obtain ⟨a1, a2⟩ := hL hT.2.2.1 fun j h3 h4 => h j h3 (by omega)
    obtain ⟨b1, b2⟩ := hR hT.2.2.2 fun j h3 h4 => h j (by omega) h4
    rw [adds_node, adds_node, a2, b2, Mrg.sav, Mrg.sav, a1, b1, rem_eq hδ W' h1 h2,
      rem_eq hδ W h1 h2, h p le_rfl (by omega), h k h1.le h2.le, h q (by omega) le_rfl]
    exact ⟨by ring, rfl⟩

/-! ### Laws -/

/-- The law of an increment of the path. -/
theorem inc_law (hδ : 0 < δ) (h : p ≤ q) : HasLaw (fun x => path δ x q - path δ x p)
    (gaussianReal 0 (wid δ p q).toNNReal) gaussLaw := by
  have h1 := gaussianReal_const_mul (gaussLaw_sum (Finset.Ico p q)) √δ
  simp only [← path_sub δ _ h, mul_zero] at h1
  convert h1 using 2
  ext
  change ((wid δ p q).toNNReal : ℝ) = √δ^2 * (Finset.Ico p q).card
  rw [Real.coe_toNNReal _ (wid_nonneg hδ h), ← card_mul h, Real.sq_sqrt hδ.le, mul_comm]

/-- The first k increments from w.1, the later ones from w.2. -/
private def mix (k : ℕ) (w : (ℕ → ℝ) × (ℕ → ℝ)) (l : ℕ) : ℝ := if l < k then w.1 l else w.2 l

private theorem mix_law (k : ℕ) :
    MeasurePreserving (mix k) (gaussLaw.prod gaussLaw) gaussLaw := by
  have hm : Measurable (mix k) := measurable_pi_iff.2 fun l => by
    unfold mix; split_ifs <;> fun_prop
  refine ⟨hm, ?_⟩
  let f (l : ℕ) (x : ℝ × ℝ) : ℝ := if l < k then x.1 else x.2
  have hf (l : ℕ) : Measurable (f l) := by simp only [f]; split_ifs <;> fun_prop
  have h1 : (gaussLaw.prod gaussLaw).map (fun p i => (p.1 i, p.2 i)) = _ :=
    Measure.infinitePi_prod_infinitePi (fun _ : ℕ => gaussianReal 0 1)
  have h2 := congrArg (Measure.map fun x l => f l (x l)) h1
  rw [Measure.map_map (g := fun (x : ℕ → ℝ × ℝ) l => f l (x l))
    (measurable_pi_iff.2 fun l => (hf l).comp (measurable_pi_apply l)) (by fun_prop)] at h2
  refine h2.trans ((Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => (gaussianReal 0 1).prod (gaussianReal 0 1)) hf).trans ?_)
  rw [gaussLaw]
  congr 1
  ext1 l
  simp only [f]
  split_ifs
  · exact Measure.map_fst_prod.trans (by simp)
  · exact Measure.map_snd_prod.trans (by simp)

private theorem mix_left (g h : ℕ → ℝ) {j : ℕ} (hj : j ≤ k) :
    path δ (mix k (g, h)) j = path δ g j := by
  unfold path
  congr 1
  exact Finset.sum_congr rfl fun l hl => ite_eq_left ((Finset.mem_range.1 hl).trans_le hj)

private theorem mix_right (g h : ℕ → ℝ) {j : ℕ} (hj : k ≤ j) :
    path δ (mix k (g, h)) j = path δ h j + (path δ g k - path δ h k) := by
  have h1 := path_sub δ (mix k (g, h)) hj
  have h2 := path_sub δ h hj
  have h3 : ∑ l ∈ Finset.Ico k j, mix k (g, h) l = ∑ l ∈ Finset.Ico k j, h l :=
    Finset.sum_congr rfl fun l hl => ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hl).1)
  rw [h3, ← h2, mix_left g h le_rfl] at h1
  linarith

/-! ### Two normal variables -/

/-- For independent normal X and Y with variances a and b, X + Y is independent of bX - aY. -/
private theorem two_law {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((gaussianReal 0 a.toNNReal).prod (gaussianReal 0 b.toNNReal)).map
      (fun x : ℝ × ℝ => (x.1 + x.2, b*x.1 - a*x.2)) =
      (gaussianReal 0 (a+b).toNNReal).prod (gaussianReal 0 (a*b*(a+b)).toNNReal) := by
  set P := (gaussianReal 0 a.toNNReal).prod (gaussianReal 0 b.toNNReal)
  have h1 : HasLaw (fun x : ℝ × ℝ => x.1) (gaussianReal 0 a.toNNReal) P :=
    ⟨by fun_prop, Measure.map_fst_prod.trans (by simp)⟩
  have h2 : HasLaw (fun x : ℝ × ℝ => x.2) (gaussianReal 0 b.toNNReal) P :=
    ⟨by fun_prop, Measure.map_snd_prod.trans (by simp)⟩
  have hi : IndepFun (fun x : ℝ × ℝ => x.1) (fun x => x.2) P :=
    indepFun_prod measurable_id measurable_id
  have m1 := h1.hasGaussianLaw.memLp_two
  have m2 := h2.hasGaussianLaw.memLp_two
  have v1 : cov[fun x : ℝ × ℝ => x.1, fun x => x.1; P] = a := by
    rw [covariance_self (by fun_prop), h1.variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ ha.le]
  have v2 : cov[fun x : ℝ × ℝ => x.2, fun x => x.2; P] = b := by
    rw [covariance_self (by fun_prop), h2.variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ hb.le]
  have v3 := hi.covariance_eq_zero m1 m2
  have hj : HasGaussianLaw (fun x : ℝ × ℝ => (x.1 + x.2, b*x.1 - a*x.2)) P := by
    have := hi.hasGaussianLaw h1.hasGaussianLaw h2.hasGaussianLaw
    exact this.map ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hc : IndepFun (fun x : ℝ × ℝ => x.1 + x.2) (fun x => b*x.1 - a*x.2) P := by
    refine hj.indepFun_of_covariance_eq_zero ?_
    have e1 : cov[fun x : ℝ × ℝ => x.1 + x.2, fun x => b*x.1 - a*x.2; P] = b*a - a*b := by
      refine (covariance_add_left m1 m2 ((m1.const_mul b).sub (m2.const_mul a))).trans ?_
      rw [covariance_sub_right m1 (m1.const_mul b) (m2.const_mul a),
        covariance_sub_right m2 (m1.const_mul b) (m2.const_mul a)]
      simp only [covariance_const_mul_right]
      rw [v1, v2, v3, covariance_comm, v3]; ring
    rw [e1]; ring
  have l1 := gaussianReal_add_gaussianReal_of_indepFun hi h1 h2
  have l2 := gaussianReal_add_gaussianReal_of_indepFun
    (hi.comp (measurable_const_mul b) (measurable_const_mul (-a)))
    (gaussianReal_const_mul h1 b) (gaussianReal_const_mul h2 (-a))
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hc]
  congr 1
  · refine l1.trans ?_
    rw [add_zero, Real.toNNReal_add ha.le hb.le]
  · refine Eq.trans ?_ (l2.trans ?_)
    · congr 1; ext x; simp; ring
    · simp only [mul_zero, add_zero]
      congr 1
      ext
      rw [Real.coe_toNNReal _ (by positivity)]
      simp [ha.le, hb.le]; ring

/-- The mean of a Gaussian function of a normal variable. -/
private theorem sq_mean {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(t*y^2))) ∂gaussianReal 0 v.toNNReal =
      ENNReal.ofReal (√(1+2*t*v))⁻¹ := by
  have h1 : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (√v * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp [hv, Real.sq_sqrt hv]
  have h2 := PriceLimit.exp_sq_integral ht 0 √v
  have h3 := PriceLimit.exp_sq_integrable ht 0 √v
  rw [h1, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [zero_add] at h2 h3
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun _ => (Real.exp_pos _).le), h2]
  simp [Real.sq_sqrt hv]

/-- The factor of a node. -/
private theorem scalar_le {b β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hb : b/4 ≤ β) :
    Real.exp (min 1 (ε/β) * (b/4) / (2*ε)) * (√(1+min 1 (ε/β)/ε))⁻¹ ≤ 2*√(max ε β) := by
  set u := min 1 (ε/β)
  have hu : 0 < u := lt_min one_pos (by positivity)
  have h1 : u * β ≤ ε := by
    have := min_le_right 1 (ε/β)
    rwa [← le_div_iff₀ hβ]
  have h2 : Real.exp (u * (b/4) / (2*ε)) ≤ 2 := by
    refine le_trans (Real.exp_le_exp.2 (?_ : _ ≤ Real.log 2)) (Real.exp_log two_pos).le
    refine le_trans ?_ (show (1:ℝ)/2 ≤ _ by linarith [Real.log_two_gt_d9])
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h3 : (√(1+u/ε))⁻¹ ≤ √(max ε β) := by
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    have h4 : (max ε β)⁻¹ = u/ε := by
      simp only [u]
      rcases le_total ε β with h | h
      · rw [max_eq_right h, min_eq_right ((div_le_one hβ).2 h)]; field_simp
      · rw [max_eq_left h, min_eq_left ((one_le_div hβ).2 h)]; field_simp
    rw [inv_le_comm₀ (by positivity) (by positivity), h4]
    linarith
  gcongr

/-- The mean over the two increments at a node. -/
private theorem two_mean {a b β : ℝ} (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (h : a*b*(a+b)/4 ≤ β) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, ∫⁻ x, g (x+y) * ENNReal.ofReal (Real.exp (-(min 1 (ε/β) *
      ((b*x-a*y)^2/(a*b*(a+b)) - a*b*(a+b)/4))/(2*ε)))
        ∂gaussianReal 0 a.toNNReal ∂gaussianReal 0 b.toNNReal ≤
      (∫⁻ y, g y ∂gaussianReal 0 (a+b).toNNReal) * ENNReal.ofReal (2*√(max ε β)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = min 1 (ε/β) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = a*b*(a+b) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ lt_min one_pos (by positivity)
  have hv0 : 0 < v := by rw [hv]; positivity
  let G (z : ℝ × ℝ) : ℝ≥0∞ := g z.1 *
    (ENNReal.ofReal (Real.exp (u*(v/4)/(2*ε))) * ENNReal.ofReal (Real.exp (-(u/(2*ε*v)*z.2^2))))
  have hG : Measurable G := by simp only [G]; fun_prop
  have e (x y : ℝ) : g (x+y) * ENNReal.ofReal (Real.exp (-(u *
      ((b*x-a*y)^2/v - v/4))/(2*ε))) = G (x+y, b*x-a*y) := by
    simp only [G]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    field_simp; ring
  rw [← hu, ← hv]
  simp only [e]
  rw [← lintegral_prod_symm (fun z : ℝ × ℝ => G (z.1+z.2, b*z.1-a*z.2))
    (hG.comp (by fun_prop)).aemeasurable, ← lintegral_map hG (by fun_prop), two_law ha hb,
    lintegral_prod_mul (g := fun y => ENNReal.ofReal (Real.exp (u*(v/4)/(2*ε))) *
      ENNReal.ofReal (Real.exp (-(u/(2*ε*v)*y^2)))) hg.aemeasurable (by fun_prop),
    lintegral_const_mul _ (by fun_prop), ← hv,
    sq_mean (by positivity) hv0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [show 1+2*(u/(2*ε*v))*v = 1+u/ε by field_simp, hu]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (scalar_le hε hβ (hv ▸ h))) _

/-! ### The induction -/

private theorem exp_split (c : ℝ≥0∞) (x y z : ℝ) : c * ENNReal.ofReal (Real.exp (x+y+z)) =
    c * ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp y) *
      ENNReal.ofReal (Real.exp z) := by
  rw [Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc, mul_assoc]

/-- The factor of one bin. -/
def leafMean (ε δ : ℝ) (p q : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-(add δ (path δ x) p q)/(2*ε))) ∂gaussLaw

/-- In a bin, `add` is independent of the increment. -/
private theorem leaf_split (hδ : 0 < δ) (h : p < q) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (path δ x q - path δ x p) *
      ENNReal.ofReal (Real.exp (-(add δ (path δ x) p q)/(2*ε))) ∂gaussLaw =
      (∫⁻ y, g y ∂gaussianReal 0 (wid δ p q).toNNReal) * leafMean ε δ p q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h.le
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let E (x : ℕ → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(add δ (path δ x) p (p+n))/(2*ε)))
  have hE : Measurable E := by
    have := (add_meas δ p (p+n)).comp (path_cont δ).measurable
    exact ((this.neg.div_const _).exp).ennreal_ofReal
  have hI : Measurable fun x => path δ x (p+n) - path δ x p :=
    (path_measurable _ _).sub (path_measurable _ _)
  have e1 (x y : ℕ → ℝ) : path δ (PhiFinite.bend p n x y) (p+n) -
      path δ (PhiFinite.bend p n x y) p = path δ x (p+n) - path δ x p := by
    have a1 := PhiFinite.bend_out p n x y (j := p+n) (.inr le_rfl)
    have a2 := PhiFinite.bend_out p n x y (j := p) (.inl le_rfl)
    unfold MeshExcess.psum at a1 a2
    unfold path
    rw [a1, a2]
  have e2 (x y : ℕ → ℝ) : E (PhiFinite.bend p n x y) = E (PhiFinite.bend p n 0 y) := by
    have key (x : ℕ → ℝ) (j : ℕ) (hj : j ≤ n) : path δ (PhiFinite.bend p n x y) (p+j) =
        √δ * (MeshExcess.psum x p + (MeshExcess.psum y j + j *
          ((MeshExcess.psum x (p+n) - MeshExcess.psum x p - MeshExcess.psum y n)/n))) := by
      rw [← PhiFinite.bridge_psum, ← PhiFinite.bend_in p n x y hj]; rfl
    simp only [E]
    have hz (j : ℕ) : MeshExcess.psum 0 j = 0 := by simp [MeshExcess.psum]
    rw [add_affine hδ (√δ * (MeshExcess.psum x p -
      p*((MeshExcess.psum x (p+n) - MeshExcess.psum x p)/n)))
      (√δ*((MeshExcess.psum x (p+n) - MeshExcess.psum x p)/n)) fun k h1 h2 => ?_]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [key x j (by omega), key 0 j (by omega), hz, hz]
    push_cast; ring
  have key {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ x, f (path δ x (p+n) - path δ x p) * E x ∂gaussLaw =
      (∫⁻ y, f y ∂gaussianReal 0 (wid δ p (p+n)).toNNReal) *
        ∫⁻ y, E (PhiFinite.bend p n 0 y) ∂gaussLaw := by
    refine ((PhiFinite.window_fresh p n).lintegral_comp ((hf.comp hI).mul hE)).symm.trans ?_
    simp only [Pi.mul_apply, Function.comp_apply, e1, e2]
    rw [lintegral_prod_mul (f := fun x => f (path δ x (p+n) - path δ x p))
      (g := fun y => E (PhiFinite.bend p n 0 y)) (hf.comp hI).aemeasurable
      (hE.comp ((PhiFinite.bend_measurable p n).comp measurable_prodMk_left)).aemeasurable,
      ← (inc_law hδ h.le).lintegral_comp hf.aemeasurable]
  have h1 := key (f := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at h1
  rw [leafMean]
  exact (key hg).trans (by rw [← h1])

/-- The product of the factors. -/
private def fac (ε δ : ℝ) (T : Mrg) (p q : ℕ) : ℝ≥0∞ :=
  (T.labels.map fun β => ENNReal.ofReal (2 * √(max ε β))).prod *
    ((T.bins p q).map fun e => leafMean ε δ e.1 e.2).prod

private theorem fac_node (k : ℕ) (β : ℝ) (L R : Mrg) (p q : ℕ) : fac ε δ (.node k β L R) p q =
    ENNReal.ofReal (2 * √(max ε β)) * fac ε δ L p k * fac ε δ R k q := by
  simp only [fac, Mrg.labels, Mrg.bins, List.map_cons, List.map_append, List.prod_cons,
    List.prod_append]
  ring

/-- The weight of a path. -/
private def wt (ε δ : ℝ) (T : Mrg) (p q : ℕ) (W : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(T.sav ε δ W p q + T.adds δ W p q)/(2*ε)))

private theorem wt_meas (T : Mrg) (p q : ℕ) : Measurable fun x => wt ε δ T p q (path δ x) := by
  have := ((sav_meas ε δ T p q).add (adds_meas δ T p q)).comp (path_cont δ).measurable
  exact ((this.neg.div_const _).exp).ennreal_ofReal

private theorem factor (hε : 0 < ε) (hδ : 0 < δ) (T : Mrg) (hT : T.Ok δ p q) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x, g (path δ x q - path δ x p) * wt ε δ T p q (path δ x) ∂gaussLaw ≤
      (∫⁻ y, g y ∂gaussianReal 0 (wid δ p q).toNNReal) * fac ε δ T p q := by
  induction T generalizing p q g with
  | leaf =>
    simp only [wt, fac, Mrg.sav, zero_add, adds_leaf, Mrg.labels, Mrg.bins, List.map_nil,
      List.map_cons, List.prod_nil, List.prod_cons, one_mul, mul_one]
    exact (leaf_split hδ hT hg).le
  | node k β L R hL hR =>
    obtain ⟨hβ, hb, oL, oR⟩ := hT
    have h1 := ok_lt oL
    have h2 := ok_lt oR
    have a0 := wid_pos hδ h1
    have b0 := wid_pos hδ h2
    have hw := wid_add δ p k q
    obtain ⟨a, ha⟩ : ∃ a, a = wid δ p k := ⟨_, rfl⟩
    obtain ⟨b, hb'⟩ : ∃ b, b = wid δ k q := ⟨_, rfl⟩
    -- the part of the integrand that depends on the two increments
    let H (x y : ℝ) : ℝ≥0∞ := g (x+y) * ENNReal.ofReal (Real.exp (-(min 1 (ε/β) *
      ((b*x-a*y)^2/(a*b*(a+b)) - a*b*(a+b)/4))/(2*ε)))
    have hH : Measurable fun z : ℝ × ℝ => H z.1 z.2 := by simp only [H]; fun_prop
    have e (x y : ℕ → ℝ) : g (path δ (mix k (x, y)) q - path δ (mix k (x, y)) p) *
        wt ε δ (.node k β L R) p q (path δ (mix k (x, y))) =
        H (path δ x k - path δ x p) (path δ y q - path δ y k) * wt ε δ L p k (path δ x) *
          wt ε δ R k q (path δ y) := by
      obtain ⟨c1, c2⟩ := sums_shift (ε := ε) hδ 0 oL (W := path δ x)
        (W' := path δ (mix k (x, y))) fun j _ h => by rw [mix_left x y h, add_zero]
      obtain ⟨d1, d2⟩ := sums_shift (ε := ε) hδ _ oR (W := path δ y)
        (W' := path δ (mix k (x, y))) fun j h _ => mix_right x y h
      simp only [wt, H, Mrg.sav, adds_node]
      rw [c1, c2, d1, d2, rem_eq hδ _ h1 h2, mix_left x y h1.le, mix_left x y le_rfl,
        mix_right x y h2.le, ← hw, ← ha, ← hb', ← exp_split]
      congr 1
      · congr 1; ring
      · congr 2; ring_nf
    have hF : Measurable fun x => g (path δ x q - path δ x p) *
        wt ε δ (.node k β L R) p q (path δ x) :=
      (hg.comp ((path_measurable _ _).sub (path_measurable _ _))).mul (wt_meas _ _ _)
    have hS (i j : ℕ) : Measurable fun x => path δ x i - path δ x j :=
      (path_measurable _ _).sub (path_measurable _ _)
    rw [← (mix_law k).lintegral_comp hF]
    refine (lintegral_prod_symm _ (hF.comp (mix_law k).measurable).aemeasurable).trans_le ?_
    simp only [Function.comp_apply, e]
    have hA : Measurable fun y => ∫⁻ x, H x y ∂gaussianReal 0 (wid δ p k).toNNReal :=
      hH.lintegral_prod_left'
    calc _ ≤ ∫⁻ y, fac ε δ L p k * ((∫⁻ x, H x (path δ y q - path δ y k)
          ∂gaussianReal 0 (wid δ p k).toNNReal) * wt ε δ R k q (path δ y)) ∂gaussLaw := by
          refine lintegral_mono fun y => ?_
          have := hL oL (g := fun x => H x (path δ y q - path δ y k))
            (hH.comp measurable_prodMk_right)
          refine (lintegral_mul_const _ (((hH.comp measurable_prodMk_right).comp (hS k p)).mul
            (wt_meas _ _ _))).trans_le ?_
          rw [← mul_assoc, mul_comm (fac _ _ _ _ _)]
          exact mul_le_mul_left this _
      _ ≤ fac ε δ L p k * (((∫⁻ y, g y ∂gaussianReal 0 (wid δ p q).toNNReal) *
          ENNReal.ofReal (2*√(max ε β))) * fac ε δ R k q) := by
          refine (lintegral_const_mul _ ((hA.comp (hS q k)).mul (wt_meas _ _ _))).trans_le ?_
          gcongr
          refine (hR oR hA).trans ?_
          gcongr
          rw [← hw, ← ha, ← hb'] at hb ⊢
          exact two_mean hε (ha ▸ a0) (hb' ▸ b0) hβ hb hg
      _ = _ := by rw [fac_node]; ring

/-- **The exponential moment splits into factors**, one for each label and one for each bin. -/
theorem factor_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (T : Mrg) {p q : ℕ} (hT : T.Ok δ p q)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (path δ x q - path δ x p) * ENNReal.ofReal (Real.exp
      (-(T.sav ε δ (path δ x) p q + T.adds δ (path δ x) p q)/(2*ε))) ∂gaussLaw ≤
      (∫⁻ y, g y ∂gaussianReal 0 (wid δ p q).toNNReal) *
        (T.labels.map fun β => ENNReal.ofReal (2 * √(max ε β))).prod *
        ((T.bins p q).map fun e => leafMean ε δ e.1 e.2).prod := by
  rw [mul_assoc]
  exact factor hε hδ T hT hg

end OracleCount.CountGap

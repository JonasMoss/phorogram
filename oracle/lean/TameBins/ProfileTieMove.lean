module

public import TameBins.ProfileTieRow
public import Rigid.CommonKnots
import Mathlib.Tactic

/-!
# No ties, part 2: moving knots and points

`dcost v` is the derivative of the cost if each place `t` moves with velocity `v t`. A best row cannot
get better if its knots move. If a point moves, with the knot at its place, all best rows change
their cost at the same rate, for almost all points: otherwise the least cost has a kink.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tie

variable {x : ℕ → ℝ} {N K : ℕ} {b lam : ℝ} {P : List (ℕ × ℝ)}

/-! ## The model -/

theorem model_pos (lam y : ℝ) : 0 < model lam y := Real.exp_pos _

theorem model_strictMono (hl : 0 < lam) : StrictMono (model lam) := fun _ _ h =>
  Real.exp_lt_exp.2 (div_lt_div_of_pos_right h hl)

theorem model_hasDerivAt (lam t : ℝ) : HasDerivAt (model lam) (model lam t / lam) t := by
  have := ((hasDerivAt_id t).div_const lam).exp
  exact this.congr_deriv (by simp [model, div_eq_mul_inv])

theorem model_continuous (lam : ℝ) : Continuous (model lam) :=
  continuous_iff_continuousAt.2 fun t => (model_hasDerivAt lam t).continuousAt

theorem model_convex (lam : ℝ) : ConvexOn ℝ univ (model lam) := by
  have := convexOn_exp.comp_linearMap (LinearMap.mulRight ℝ lam⁻¹)
  simpa [model, div_eq_mul_inv, Function.comp_def] using! this

theorem model_steep (hl : 0 < lam) (a : ℝ) : Steep (model lam) a (lam / model lam a) := by
  intro t b ht h
  have h1 : model lam b = model lam t * Real.exp ((b - t) / lam) := by
    rw [model, model, ← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp ((b - t) / lam)
  have h3 : model lam a ≤ model lam t := (model_strictMono hl).monotone ht
  have h4 := model_pos lam a
  have h5 : 0 < (b - t) / lam := div_pos (sub_pos.2 h) hl
  have h6 : model lam a * ((b - t) / lam) ≤ model lam b - model lam t := by
    rw [h1]; nlinarith [model_pos lam t]
  rw [div_mul_eq_mul_div, le_div_iff₀ h4]
  calc (b - t) * model lam a = lam * (model lam a * ((b - t) / lam)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 hl.le

theorem log_model (hl : 0 < lam) (t b : ℝ) :
    lam * Real.log (model lam b / model lam t) = b - t := by
  rw [model, model, ← Real.exp_sub, Real.log_exp]; field_simp

/-! ## The derivative of the cost -/

/-- The derivative of the cost of a bin in its left end. -/
def dL (lam : ℝ) (c : ℕ) (t b : ℝ) : ℝ :=
  energyL lam c (model lam t) (model lam b) * (model lam t / lam)

/-- The derivative of the cost of a bin in its right end. -/
def dR (lam : ℝ) (c : ℕ) (t b : ℝ) : ℝ :=
  -energyR lam c (model lam t) (model lam b) * (model lam b / lam)

theorem hasDerivAt_bin (hl : 0 < lam) (c : ℕ) {t b : ℝ} (h : t < b) (v w : ℝ) :
    HasDerivAt (fun r => bin (model lam) c (t + r * v) (b + r * w))
      (dL lam c t b * v + dR lam c t b * w) 0 := by
  have d := sub_pos.2 (model_strictMono hl h)
  have lin (s u : ℝ) : HasDerivAt (fun r : ℝ => s + r * u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add s
  have mod (s u : ℝ) : HasDerivAt (fun r : ℝ => model lam (s + r * u)) (model lam s / lam * u) 0 :=
    HasDerivAt.comp (h₂ := model lam) (0 : ℝ) (by simpa using model_hasDerivAt lam s) (lin s u)
  have h1 := ((((lin b w).fun_sub (lin t v)).const_mul 2).const_sub (c : ℝ)).const_mul (c : ℝ)
  have h2 := h1.fun_div ((mod b w).fun_sub (mod t v)) (by simpa using d.ne')
  unfold bin
  refine h2.congr_deriv ?_
  have d' := d.ne'
  have p1 := (model_pos lam t).ne'
  have p2 := (model_pos lam b).ne'
  unfold dL dR energyL energyR level
  rw [log_model hl]
  simp only [zero_mul, add_zero]
  field_simp
  ring

/-- The derivative of the cost of a row if each place `t` moves with velocity `v t`. -/
def dcost (lam : ℝ) (v : ℝ → ℝ) : ℕ → ℝ → List (ℕ × ℝ) → ℝ
  | _, _, [] => 0
  | K, b, (k, t) :: P => dL lam (K - k) t b * v t + dR lam (K - k) t b * v b + dcost lam v k t P

/-- Move the knots. -/
def mv (φ : ℝ → ℝ) (P : List (ℕ × ℝ)) : List (ℕ × ℝ) := P.map fun p => (p.1, φ p.2)

theorem hasDerivAt_cost (hl : 0 < lam) (v : ℝ → ℝ) : ∀ {P : List (ℕ × ℝ)} {K b}, Row x K b P →
    HasDerivAt (fun r => cost (model lam) K (b + r * v b) (mv (fun t => t + r * v t) P))
      (dcost lam v K b P) 0
  | [], _, _, _ => hasDerivAt_const _ _
  | (k, t) :: _, K, b, h =>
    (hasDerivAt_bin hl (K - k) h.2.1 (v t) (v b)).fun_add (hasDerivAt_cost hl v h.2.2.2.2)

theorem dcost_neg (lam : ℝ) (v : ℝ → ℝ) : ∀ (P : List (ℕ × ℝ)) (K : ℕ) (b : ℝ),
    dcost lam (fun t => -v t) K b P = -dcost lam v K b P
  | [], _, _ => by simp [dcost]
  | (k, t) :: P, K, b => by simp only [dcost, dcost_neg lam v P]; ring

/-- Places that do not move give nothing. -/
theorem dcost_zero {v : ℝ → ℝ} : ∀ {P : List (ℕ × ℝ)} {K b}, v b = 0 → (∀ p ∈ P, v p.2 = 0) →
    dcost lam v K b P = 0
  | [], _, _, _, _ => rfl
  | (k, t) :: P, K, b, h, h' => by
    have := h' (k, t) (by simp)
    simp only at this
    rw [dcost, h, this, dcost_zero this fun p hp => h' p (by simp [hp])]; ring

/-! ## Knots that move alone -/

/-- Each knot may move a little in its direction. -/
theorem Row.free {v : ℝ → ℝ} (h0 : v (x 0) = 0) : ∀ {P : List (ℕ × ℝ)} {K b}, Row x K b P →
    (∀ p ∈ P, v p.2 = 0 ∨ (0 < v p.2 ∧ p.2 < x (p.1 + 1)) ∨ (v p.2 < 0 ∧ x p.1 < p.2)) →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Row x K (b + r * v b) (mv (fun t => t + r * v t) P)
  | [], K, b, h, _ => by
    obtain ⟨rfl, rfl⟩ := h
    exact .of_forall fun r => ⟨rfl, by simp [h0]⟩
  | (k, t) :: P, K, b, h, hv => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    have lim (s u : ℝ) : Tendsto (fun r : ℝ => s + r * u) (𝓝[>] 0) (𝓝 s) := by
      have : Continuous fun r : ℝ => s + r * u := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), x k ≤ t + r * v t ∧ t + r * v t ≤ x (k + 1) := by
      rcases hv (k, t) (by simp) with g | ⟨g, g'⟩ | ⟨g, g'⟩ <;> simp only at g
      · simp [g, a3, a4]
      · filter_upwards [self_mem_nhdsWithin, (lim t (v t)).eventually_le_const g'] with r hr hr'
        have : 0 < r * v t := mul_pos hr g
        exact ⟨by linarith, hr'⟩
      · filter_upwards [self_mem_nhdsWithin, (lim t (v t)).eventually_const_le g'] with r hr hr'
        have : r * v t < 0 := mul_neg_of_pos_of_neg hr g
        exact ⟨hr', by linarith⟩
    filter_upwards [h1, (lim t (v t)).eventually_lt (lim b (v b)) a2,
      a5.free h0 fun p hp => hv p (by simp [hp])] with r r1 r2 r3
    exact ⟨a1, r2, r1.1, r1.2, r3⟩

/-- A best row for the points `x 0, ..., x N`. -/
def Best (lam : ℝ) (x : ℕ → ℝ) (N : ℕ) (P : List (ℕ × ℝ)) : Prop :=
  Row x N (x N) P ∧ ∀ Q, Row x N (x N) Q →
    cost (model lam) N (x N) P ≤ cost (model lam) N (x N) Q

theorem Best.dcost_nonneg (hl : 0 < lam) (h : Best lam x N P) {v : ℝ → ℝ} (h0 : v (x 0) = 0)
    (hN : v (x N) = 0)
    (hv : ∀ p ∈ P, v p.2 = 0 ∨ (0 < v p.2 ∧ p.2 < x (p.1 + 1)) ∨ (v p.2 < 0 ∧ x p.1 < p.2)) :
    0 ≤ dcost lam v N (x N) P := by
  by_contra! hd
  obtain ⟨r, r1, r2⟩ := ((Rigid.lt_right (hasDerivAt_cost hl v h.1) hd).and
    (h.1.free h0 hv)).exists
  simp only [hN, mul_zero, add_zero, zero_mul] at r1 r2
  have := h.2 _ r2
  simp only [mv, Prod.mk.eta, List.map_id'] at r1 this
  linarith

/-! ## Points that move -/

/-- The point `x j` goes to `x' j`. All other places stay. -/
def follow (x x' : Fin (N + 1) → ℝ) (t : ℝ) : ℝ := t + ∑ j, if t = x j then x' j - x j else 0

theorem follow_apply {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (x' : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) : follow x x' (x j) = x' j := by
  simp [follow, hx.injective.eq_iff]

theorem tendsto_follow (x : Fin (N + 1) → ℝ) (t : ℝ) :
    Tendsto (fun x' => follow x x' t) (𝓝 x) (𝓝 t) := by
  have : Continuous fun x' => follow x x' t := by
    unfold follow
    refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
    split_ifs <;> fun_prop
  have h := this.tendsto x
  simpa [follow] using h

theorem pad_eq (x : Fin (N + 1) → ℝ) {k : ℕ} (h : k ≤ N) : pad x k = x ⟨k, by omega⟩ :=
  dite_eq_left (by omega)

theorem follow_pad {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (x' : Fin (N + 1) → ℝ) {k : ℕ}
    (h : k ≤ N) : follow x x' (pad x k) = pad x' k := by
  rw [pad_eq x h, pad_eq x' h, follow_apply hx]

theorem follow_le {x : Fin (N + 1) → ℝ} {s t : ℝ} (h : s ≤ t) :
    ∀ᶠ x' in 𝓝 x, follow x x' s ≤ follow x x' t := by
  rcases h.eq_or_lt with rfl | h
  · simp
  · exact ((tendsto_follow x s).eventually_lt (tendsto_follow x t) h).mono fun _ h => h.le

/-- If the points move a little, the knots can follow. -/
theorem Row.follow {x : Fin (N + 1) → ℝ} (hx : StrictMono x) : ∀ {P : List (ℕ × ℝ)} {K b},
    Row (pad x) K b P → K ≤ N → ∀ᶠ x' in 𝓝 x, Row (pad x') K (follow x x' b) (mv (follow x x') P)
  | [], K, b, h, _ => by
    obtain ⟨rfl, rfl⟩ := h
    exact .of_forall fun x' => ⟨rfl, follow_pad hx x' (Nat.zero_le _)⟩
  | (k, t) :: P, K, b, ⟨a1, a2, a3, a4, a5⟩, hK => by
    filter_upwards [(tendsto_follow x t).eventually_lt (tendsto_follow x b) a2, follow_le a3,
      follow_le a4, a5.follow hx (by omega)] with x' g1 g2 g3 g4
    rw [follow_pad hx x' (by omega)] at g2 g3
    exact ⟨a1, g1, g2, g3, g4⟩

theorem tendsto_cost (hl : 0 < lam) {x : Fin (N + 1) → ℝ} {y : ℕ → ℝ} :
    ∀ {P : List (ℕ × ℝ)} {K b}, Row y K b P →
    Tendsto (fun x' => cost (model lam) K (Tie.follow x x' b) (mv (Tie.follow x x') P)) (𝓝 x)
      (𝓝 (cost (model lam) K b P))
  | [], _, _, _ => tendsto_const_nhds
  | (k, t) :: _, K, b, ⟨_, a2, _, _, a5⟩ =>
    (tendsto_bin (model_strictMono hl) (model_continuous lam) (K - k) (tendsto_follow x t)
      (tendsto_follow x b) a2).add (tendsto_cost hl a5)

/-- The least cost as a function of the points. -/
def least (lam : ℝ) (N : ℕ) (x : Fin (N + 1) → ℝ) : EReal :=
  ⨅ (P : List (ℕ × ℝ)) (_ : StrictMono x ∧ Row (pad x) N (pad x N) P),
    (cost (model lam) N (pad x N) P : EReal)

theorem eventually_strictMono {x : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    ∀ᶠ x' in 𝓝 x, StrictMono x' := by
  simp only [Fin.strictMono_iff_lt_succ] at hx ⊢
  exact eventually_all.2 fun i =>
    (continuous_apply _).continuousAt.eventually_lt (continuous_apply _).continuousAt (hx i)

/-- The least cost is upper semicontinuous, since the knots can follow the points. -/
theorem measurable_least (hl : 0 < lam) (N : ℕ) : Measurable (least lam N) := by
  refine measurable_of_Iio fun a => IsOpen.measurableSet (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  simp only [mem_preimage, mem_Iio, least, iInf_lt_iff] at hx
  obtain ⟨P, ⟨h1, h2⟩, h3⟩ := hx
  have h4 := (continuous_coe_real_ereal.tendsto _).comp (tendsto_cost hl (x := x) h2)
  filter_upwards [eventually_strictMono h1, h2.follow h1 le_rfl, h4.eventually_lt_const h3]
    with x' g1 g2 g3
  rw [follow_pad h1 x' le_rfl] at g2
  simp only [Function.comp, follow_pad h1 x' le_rfl] at g3
  refine lt_of_le_of_lt ?_ g3
  exact iInf₂_le (mv (Tie.follow x x') P) ⟨g1, g2⟩

theorem Best.least_eq {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (h : Best lam (pad x) N P) :
    least lam N x = cost (model lam) N (pad x N) P :=
  le_antisymm (iInf₂_le P ⟨hx, h.1⟩) (le_iInf₂ fun Q hQ => EReal.coe_le_coe_iff.2 (h.2 Q hQ.2))

/-! ## No kinks -/

/-- **No kinks.** Let two differentiable functions of the place of a point lie above a measurable
function and agree with it at the point. Almost surely they have the same slope there. -/
theorem ae_no_kink {n : ℕ} {W : (Fin n → ℝ) → EReal} (hW : Measurable W) : ∀ᵐ x : Fin n → ℝ,
    ∀ (i : Fin n) (f g : ℝ → ℝ) (d d' : ℝ), HasDerivAt f d 0 → HasDerivAt g d' 0 →
      W x = f 0 → W x = g 0 → (∀ᶠ r in 𝓝 0, W (x + Pi.single i r) ≤ f r) →
      (∀ᶠ r in 𝓝 0, W (x + Pi.single i r) ≤ g r) → ¬ d < d' := by
  let E (i : Fin n) (q : ℚ) (K : ℕ) : Set (Fin n → ℝ) :=
    {x | ∀ t : ℚ, 0 < t → t < 1 / (K + 1) → W (x + Pi.single i (1 * (t : ℝ))) < W x + (q * t : ℝ) ∧
      W (x + Pi.single i (-(1 * (t : ℝ)))) + (q * t : ℝ) ≤ W x}
  have mshift (i : Fin n) (r : ℝ) : Measurable fun x : Fin n → ℝ => W (x + Pi.single i r) := by
    have : Measurable fun x : Fin n → ℝ => x + (Pi.single i r : Fin n → ℝ) :=
      measurable_id.add_const _
    exact hW.comp this
  have mE (i q K) : MeasurableSet (E i q K) := by
    simp only [E, ofPred_forall]
    exact .iInter fun t => .iInter fun _ => .iInter fun _ =>
      (measurableSet_lt (mshift _ _) (hW.add_const _)).inter
        (measurableSet_le ((mshift _ _).add_const _) hW)
  have hE (i q K) : volume (E i q K) = 0 := by
    refine FreeCuts.null_of_shift (mE i q K) i 1 K fun x hx t t0 t1 hx' => ?_
    have a := (hx t t0 t1).1
    have b := (hx' t t0 t1).2
    have e : x + Pi.single i (1 * (t : ℝ)) + Pi.single i (-(1 * (t : ℝ))) = x := by
      rw [Pi.single_neg]; abel
    rw [e] at b
    exact absurd b (not_le.2 a)
  have : ∀ᵐ x : Fin n → ℝ, ∀ i q K, x ∉ E i q K :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 fun K =>
      measure_eq_zero_iff_ae_notMem.1 (hE i q K)
  filter_upwards [this] with x hx i f g d d' hf hg f0 g0 hf' hg' hd
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn hd
  have lin : HasDerivAt (fun r : ℝ => (q : ℝ) * r) q 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (q : ℝ)
  have s1 := Rigid.lt_right (hf.fun_sub lin) (by linarith)
  have s2 := Rigid.lt_left (hg.fun_sub lin) (by linarith)
  have neg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Rigid.tendsto_neg_right, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using neg_lt_zero.2 hr
  have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), W (x + Pi.single i r) < W x + (q * r : ℝ) ∧
      W (x + Pi.single i (-r)) + (q * r : ℝ) ≤ W x := by
    filter_upwards [s1, neg.eventually s2, hf'.filter_mono nhdsWithin_le_nhds,
      neg.eventually (hg'.filter_mono nhdsWithin_le_nhds)] with r r1 r2 r3 r4
    constructor
    · rw [f0]
      refine r3.trans_lt ?_
      exact_mod_cast (by linarith : f r < f 0 + q * r)
    · rw [g0]
      refine (add_le_add_left r4 _).trans ?_
      exact_mod_cast (by linarith : g (-r) + q * r ≤ g 0)
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 key
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
  refine hx i q K fun t t0 t1 => ?_
  have h1 : (t : ℝ) < ((1 / (K + 1) : ℚ) : ℝ) := Rat.cast_lt.2 t1
  simpa using h ⟨by exact_mod_cast t0, lt_trans (by simpa using h1) hK⟩

/-- The velocity of the place `s` alone. -/
def ind (s t : ℝ) : ℝ := if t = s then 1 else 0

theorem follow_single (x : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (r t : ℝ) :
    follow x (x + Pi.single j r) t = t + r * ind (x j) t := by
  unfold follow ind
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/-- **Common forces.** Almost surely all best rows have the same force at each place. -/
theorem ae_common (hl : 0 < lam) (N : ℕ) : ∀ᵐ x : Fin (N + 1) → ℝ, StrictMono x →
    ∀ P Q, Best lam (pad x) N P → Best lam (pad x) N Q → ∀ j : Fin (N + 1),
      dcost lam (ind (x j)) N (pad x N) P = dcost lam (ind (x j)) N (pad x N) Q := by
  filter_upwards [ae_no_kink (measurable_least hl N)] with x h hx P Q hP hQ j
  have h1 (R) (hR : Best lam (pad x) N R) := hasDerivAt_cost hl (ind (x j)) hR.1
  have h2 (R) (hR : Best lam (pad x) N R) : least lam N x = (cost (model lam) N
      (pad x N + 0 * ind (x j) (pad x N)) (mv (fun t => t + 0 * ind (x j) t) R) : ℝ) := by
    rw [hR.least_eq hx]; simp [mv]
  have h3 (R) (hR : Best lam (pad x) N R) : ∀ᶠ r in 𝓝 (0 : ℝ), least lam N (x + Pi.single j r) ≤
      (cost (model lam) N (pad x N + r * ind (x j) (pad x N))
        (mv (fun t => t + r * ind (x j) t) R) : ℝ) := by
    have lim : Tendsto (fun r : ℝ => x + Pi.single j r) (𝓝 0) (𝓝 x) := by
      have : Continuous fun r : ℝ => x + Pi.single j r :=
        continuous_const.add (continuous_single (A := fun _ : Fin (N + 1) => ℝ) j)
      simpa using this.tendsto 0
    filter_upwards [lim.eventually (eventually_strictMono hx),
      lim.eventually (hR.1.follow hx le_rfl)] with r r1 r2
    have e : pad (x + Pi.single j r) N = pad x N + r * ind (x j) (pad x N) := by
      rw [← follow_pad hx _ le_rfl, follow_single x]
    have e' : follow x (x + Pi.single j r) = fun t => t + r * ind (x j) t :=
      funext (follow_single x j r)
    rw [follow_pad hx _ le_rfl, e'] at r2
    rw [← e]
    exact iInf₂_le _ ⟨r1, r2⟩
  exact le_antisymm
    (not_lt.1 (h j _ _ _ _ (h1 Q hQ) (h1 P hP) (h2 Q hQ) (h2 P hP) (h3 Q hQ) (h3 P hP)))
    (not_lt.1 (h j _ _ _ _ (h1 P hP) (h1 Q hQ) (h2 P hP) (h2 Q hQ) (h3 P hP) (h3 Q hQ)))

end TameBins.Profile.Tie

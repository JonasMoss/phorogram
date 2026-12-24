module

public import CountGap.Round
public import HaarRisk.EmpiricalUnconditional
import Mathlib.Tactic

/-! # The gap for a finite set of split fractions

A tree with q fractions and N forks gives a list of N knots, and there are at most (4q)^N such
trees. So the counting bound applies with A = 4q, and the constant of the recursive oracle is at
least `sharpC + κ/(16q²)`. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open GeneralPilot SharpRisk HaarRisk Information

variable {S : Finset ℝ}

/-! ### Trees and their knots -/

/-- The knots of a tree on [u,v], from left to right. -/
def knots : Shape S → ℝ → ℝ → List ℝ
  | .leaf, _, _ => []
  | .fork p L R, u, v =>
      knots L u (u+p.val*(v-u)) ++ (u+p.val*(v-u)) :: knots R (u+p.val*(v-u)) v

/-- Number of forks. -/
def forks : Shape S → ℕ
  | .leaf => 0
  | .fork _ L R => forks L + forks R + 1

theorem knots_length (T : Shape S) (u v : ℝ) : (knots T u v).length = forks T := by
  induction T generalizing u v with
  | leaf => rfl
  | fork p L R ih jh =>
    rw [knots, forks, List.length_append, List.length_cons, ih, jh, add_assoc]

private theorem cut_mem {p u v : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (h : u < v) :
    u + p*(v-u) ∈ Ioo u v := by
  have h1 := sub_pos.2 h
  constructor
  · linarith [mul_pos hp.1 h1]
  · linarith [mul_lt_of_lt_one_left h1 hp.2]

theorem knots_sorted (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) (T : Shape S) {u v : ℝ} (h : u < v) :
    (knots T u v).Pairwise (· < ·) ∧ ∀ t ∈ knots T u v, t ∈ Ioo u v := by
  induction T generalizing u v with
  | leaf => simp [knots]
  | fork p L R ih jh =>
    obtain ⟨h1, h2⟩ := cut_mem (hs p p.property) h
    obtain ⟨a1, a2⟩ := ih h1
    obtain ⟨b1, b2⟩ := jh h2
    rw [knots]
    refine ⟨List.pairwise_append.2 ⟨a1, List.pairwise_cons.2 ⟨fun t ht => (b2 t ht).1, b1⟩,
      fun s hs t ht => ?_⟩, fun t ht => ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact (a2 s hs).2
      · exact (a2 s hs).2.trans (b2 t ht).1
    · rcases List.mem_append.1 ht with ht | ht
      · exact ⟨(a2 t ht).1, (a2 t ht).2.trans h2⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨h1, h2⟩
      · exact ⟨h1.trans (b2 t ht).1, (b2 t ht).2⟩

/-! ### Counting trees -/

/-- All trees of height at most n. -/
private def trees (S : Finset ℝ) : ℕ → Finset (Shape S)
  | 0 => {.leaf}
  | n+1 => by
      classical exact insert .leaf ((Finset.univ ×ˢ (trees S n ×ˢ trees S n)).image
        fun e : S × Shape S × Shape S => .fork e.1 e.2.1 e.2.2)

private theorem leaf_mem (n : ℕ) : (.leaf : Shape S) ∈ trees S n := by
  cases n <;> simp [trees]

private theorem trees_mono : Monotone (trees S) := by
  classical
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => intro T hT; rw [trees, Finset.mem_singleton] at hT; exact hT ▸ leaf_mem 1
  | succ n ih =>
    rw [trees, trees]
    exact Finset.insert_subset_insert _ (Finset.image_subset_image
      (Finset.product_subset_product le_rfl (Finset.product_subset_product ih ih)))

private theorem mem_trees (T : Shape S) : ∃ n, T ∈ trees S n := by
  classical
  induction T with
  | leaf => exact ⟨0, leaf_mem 0⟩
  | fork p L R ih jh =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := jh
    refine ⟨max m n + 1, ?_⟩
    rw [trees]
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(p, L, R), by
      simp [trees_mono (le_max_left m n) hm, trees_mono (le_max_right m n) hn], rfl⟩)

/-- The generating function of the number of trees at 1/(4q) is at most 2. -/
private theorem trees_sum (n : ℕ) :
    ∑ T ∈ trees S n, (1/(4*(S.card:ℝ)))^forks T ≤ 2 := by
  classical
  set z := 1/(4*(S.card:ℝ))
  have hz : 0 ≤ z := by positivity
  induction n with
  | zero => simp [trees, forks]
  | succ n ih =>
    have h0 : 0 ≤ ∑ T ∈ trees S n, z^forks T := by positivity
    rw [trees, Finset.sum_insert (by simp), Finset.sum_image fun a _ b _ h => by
      obtain ⟨a, b, c⟩ := a; simp_all, Finset.sum_product]
    have h1 (p : S) : ∑ e ∈ trees S n ×ˢ trees S n, z^forks (.fork p e.1 e.2) =
        z * (∑ T ∈ trees S n, z^forks T)^2 := by
      rw [pow_two, Finset.sum_mul_sum, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun R _ => by rw [forks]; ring
    rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, forks, pow_zero]
    have h2 : (S.card:ℝ)*z ≤ 1/4 := by
      rcases eq_or_ne (S.card:ℝ) 0 with h | h
      · rw [h, zero_mul]; norm_num
      · exact (by unfold z; field_simp : (S.card:ℝ)*z = 1/4).le
    nlinarith [mul_le_mul h2 (pow_le_pow_left₀ h0 ih 2) (by positivity) (by norm_num)]

/-- At most (4q)^N trees have N forks. -/
theorem shape_count (hS : S.Nonempty) (s : Finset (Shape S)) (N : ℕ) :
    ((s.filter fun T => forks T = N).card : ℝ) ≤ (4*(S.card:ℝ))^N := by
  classical
  have hq : (0:ℝ) < 4*S.card := by have := hS.card_pos; positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [pow_zero]
    have : s.filter (fun T => forks T = 0) ⊆ {.leaf} := fun T hT => by
      cases T with
      | leaf => simp
      | fork => simp [forks] at hT
    exact_mod_cast Finset.card_le_card this
  choose f hf using mem_trees (S := S)
  let n := s.sup f
  have h1 : insert .leaf (s.filter fun T => forks T = N) ⊆ trees S n :=
    Finset.insert_subset (leaf_mem n) fun T hT =>
      trees_mono (Finset.le_sup (f := f) (Finset.mem_filter.1 hT).1) (hf T)
  have h2 := (Finset.sum_le_sum_of_subset_of_nonneg h1 fun T _ _ =>
    (by positivity : 0 ≤ (1/(4*(S.card:ℝ)))^forks T)).trans (trees_sum n)
  rw [Finset.sum_insert (by simp [forks, hN.ne]),
    Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.1 hT).2], Finset.sum_const,
    nsmul_eq_mul, forks, pow_zero, one_div, inv_pow, ← div_eq_mul_inv] at h2
  exact (div_le_one (by positivity)).1 (by linarith)

/-! ### The cost of a tree -/

theorem listCost_append (B : ℝ → ℝ) (e m a : ℝ) (l r : List ℝ) :
    listCost B e a (l ++ m :: r) = listCost B m a l + listCost B e m r := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [List.cons_append, listCost, listCost, ih, add_assoc]

/-- The cost of a tree is the cost of its list of knots, for the path √h w(t/h). -/
private theorem cost_knots (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {h : ℝ} (hh : 0 < h) (w : ℝ → ℝ)
    (T : Shape S) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ h) :
    (v-u) * (whiteField hs).cost (log (v-u)) (zoom 1 (u/h) (v/h) w) T =
      listCost (fun t => √h * w (t/h)) v u (knots T u v) := by
  induction T generalizing u v with
  | leaf =>
    have h1 := sub_pos.2 huv
    have h2 := zoom_value w one_pos (div_lt_div_of_pos_right huv hh)
    rw [one_mul, ← sub_div] at h2
    rw [SplitField.cost, knots, listCost, binCost, exp_neg, two_mul, exp_add, exp_log h1]
    change _ * (_ + _ * zoom 1 (u/h) (v/h) w 1 ^ 2) = _
    rw [← h2, ← mul_sub, mul_pow, sq_sqrt hh.le]
    field_simp
  | fork p L R ih jh =>
    have hp := hs p p.property
    obtain ⟨h1, h2⟩ := cut_mem hp huv
    have h3 := sub_pos.2 huv
    have a1 : (u + p.val*(v-u))/h = u/h + (v/h-u/h)*p.val := by ring
    have e1 : (whiteField hs).left p (zoom 1 (u/h) (v/h) w) =
        zoom 1 (u/h) ((u+p.val*(v-u))/h) w := by
      change zoom 1 0 p.val _ = _
      rw [zoom_nested w le_rfl hp.1 hp.2.le, mul_zero, add_zero, a1]
    have e2 : (whiteField hs).right p (zoom 1 (u/h) (v/h) w) =
        zoom 1 ((u+p.val*(v-u))/h) (v/h) w := by
      change zoom 1 p.val 1 _ = _
      rw [zoom_nested w hp.1.le hp.2 le_rfl, mul_one, add_sub_cancel, a1]
    have w1 : u+p.val*(v-u)-u = (v-u)*p.val := by ring
    have w2 : v-(u+p.val*(v-u)) = (v-u)*(1-p.val) := by ring
    have i1 := ih hu h1 (h2.le.trans hv)
    have i2 := jh (hu.trans h1.le) h2 hv
    rw [w1, log_mul h3.ne' hp.1.ne'] at i1
    rw [w2, log_mul h3.ne' (sub_pos.2 hp.2).ne'] at i2
    rw [SplitField.cost, knots, listCost_append, ← i1, ← i2, e1, e2]
    ring

/-- √h w(t/h) is a Brownian motion on [0,h]. -/
theorem scaled_clock {h : ℝ} (hh : 0 < h) :
    GaussianClock pathLaw (fun t w => √h * w (t/h)) (fun t => h * whiteEnd (t/h)) := by
  refine ⟨(path_clock.gaussian.comp_right (· / h)).smul fun _ => √h,
    fun t => measurable_const.mul (measurable_pi_apply _), fun t => ?_, fun s t => ?_⟩
  · rw [integral_const_mul, path_clock.centered, mul_zero]
  · rw [covariance_const_mul_left, covariance_const_mul_right, path_clock.cov, ← mul_assoc,
      mul_self_sqrt hh.le, min_div_div_right hh.le]

/-! ### The gap -/

variable {κ K : ℝ}

/-- The risk at scale x is the mean least cost of a tree on [0,exp x] for a Brownian motion. -/
theorem risk_eq (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    ∫ w, ⨅ T : Shape S, listCost (fun t => √(exp x) * w (t/exp x)) (exp x) 0 (knots T 0 (exp x))
      ∂pathLaw = exp x * (whiteField hs).risk x := by
  have hh := exp_pos x
  have hp := path_zoom (l := 0) (r := 1) le_rfl zero_lt_one le_rfl
  have h2 : ∫ w, (whiteField hs).best x (zoom 1 0 1 w) ∂pathLaw = (whiteField hs).risk x := by
    have := (whiteField hs).best_meas x
    rw [← integral_map (φ := zoom 1 0 1) (f := (whiteField hs).best x)
      hp.measurable.aemeasurable this.aestronglyMeasurable, hp.map_eq]
    rfl
  have h3 (w : ℝ → ℝ) : ⨅ T : Shape S, listCost (fun t => √(exp x) * w (t/exp x)) (exp x) 0
      (knots T 0 (exp x)) = exp x * (whiteField hs).best x (zoom 1 0 1 w) := by
    rw [SplitField.best, Real.mul_iInf_of_nonneg hh.le]
    refine iInf_congr fun T => ?_
    have := cost_knots hs hh w T le_rfl hh le_rfl
    rw [sub_zero, log_exp, zero_div, div_self hh.ne'] at this
    exact this.symm
  simp only [h3]
  rw [integral_const_mul, h2]

/-- The clock of √h w(t/h) on [0,h]. -/
theorem scaled_end {h : ℝ} (hh : 0 < h) : ∀ t ∈ Icc 0 h, h * whiteEnd (t/h) = t := fun t ht => by
  rw [whiteEnd_eq ⟨div_nonneg ht.1 hh.le, (div_le_one hh).2 ht.2⟩, mul_div_cancel₀ _ hh.ne']

/-- The risk of the recursive oracle in the white noise model at every scale. -/
theorem risk_gap (hm : MeshGap κ K) (hS : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {x : ℝ}
    (hx : 0 ≤ x) :
    sharpC + κ/16/(S.card:ℝ)^2 - K * exp (-x) ≤ (whiteField hs).risk x := by
  have hh := exp_pos x
  have hq : (1:ℝ) ≤ S.card := Nat.one_le_cast.2 hS.card_pos
  have h1 := family_gap (T := fun T : Shape S => knots T 0 (exp x)) hm (scaled_clock hh)
    (scaled_end hh) (one_le_exp hx) (show 1 ≤ 4*(S.card:ℝ) by linarith)
    (fun T => (knots_sorted hs T hh).1) (fun T => (knots_sorted hs T hh).2)
    (fun s N => by simpa only [knots_length] using shape_count hS s N)
  rw [risk_eq hs] at h1
  have h4 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have h5 := mul_le_mul_of_nonneg_left h1 (exp_pos (-x)).le
  rw [← mul_assoc, h4, one_mul] at h5
  refine le_trans (le_of_eq ?_) h5
  linear_combination (-(sharpC + κ/16/(S.card:ℝ)^2)) * h4

/-- Every limiting profile of the recursive oracle lies above the free constant. -/
theorem field_gap (hm : MeshGap κ K) {hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1} {P : ℝ → ℝ}
    (hP : FieldProfile (whiteField hs) P) (x : ℝ) : sharpC + κ/16/(S.card:ℝ)^2 ≤ P x := by
  obtain ⟨s, hs'⟩ := ((whiteField hs).delay hP.cut).active
  have hs0 := ((whiteField hs).delay hP.cut).pos _ hs'
  have hper : Function.Periodic P s := hP.periods s (AddSubgroup.subset_closure hs')
  have ht : Tendsto (fun n : ℕ => x + n*s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hs0)
  have h1 : Tendsto (fun n : ℕ => (whiteField hs).risk (x+n*s)) atTop (𝓝 (P x)) := by
    have := (hP.limit.comp ht).add_const (P x)
    rw [zero_add] at this
    refine this.congr fun n => ?_
    have := hper.nat_mul n x
    simp only [Function.comp_apply, this, sub_add_cancel]
  have h2 : Tendsto (fun n : ℕ => sharpC + κ/16/(S.card:ℝ)^2 - K * exp (-(x+n*s))) atTop
      (𝓝 (sharpC + κ/16/(S.card:ℝ)^2)) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul K).const_sub
      (sharpC + κ/16/(S.card:ℝ)^2)
  exact le_of_tendsto_of_tendsto h2 h1 ((ht.eventually (eventually_ge_atTop 0)).mono
    fun n hn => risk_gap hm hP.cut hs hn)

/-- The integral of a profile over the local scales is at least its lower bound times J f. -/
private theorem phase_ge {f P : ℝ → ℝ} {s c : ℝ} (hf : H1Density f) (hP : Continuous P)
    (hs : 0 < s) (hper : Function.Periodic P s) (hc : ∀ x, c ≤ P x) (m : ℝ) :
    c * J f ≤ phaseIntegral P f m := by
  have hv := densityAmp_cont hf
  have hi {Q : ℝ → ℝ} (hQ : Continuous Q) (hq : Function.Periodic Q s) : IntervalIntegrable
      (fun x => phasePrice Q (log m) (deriv f x) (densityAmp f x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact phasePrice_integrable hQ hs hq hf.ac.intervalIntegrable_deriv.1 hf.sq.1
      (hv.intervalIntegrable 0 1).1 ((hv.pow 2).intervalIntegrable 0 1).1 _
  rw [← constant_price_integral hf c m]
  exact intervalIntegral.integral_mono_on zero_le_one (hi continuous_const fun _ => rfl)
    (hi hP hper) fun x _ => mul_le_mul_of_nonneg_left (hc _)
      (rpow_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) _)

/-- If the split scales are dense, the Gaussian and the empirical risk of the recursive oracle
have the same limit constant, and it exceeds the free constant by at least κ/(16q²). -/
theorem dense_gap (hm : MeshGap κ K) (hS : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    (hd : Dense (AddSubgroup.closure (logSteps S) : Set ℝ)) :
    ∃ L : ℝ, sharpC + κ/16/(S.card:ℝ)^2 ≤ L ∧ ∀ f, H1Density f →
      Tendsto (gaussianRisk S f) atTop (𝓝 (L * J f)) ∧
      Tendsto (empiricalRisk S f) atTop (𝓝 (L * J f)) := by
  obtain ⟨C, c, hC, hc, hu⟩ := exists_uniformKMT
  obtain ⟨L, -, hP⟩ := white_constant_profile hs hS hd
  refine ⟨L, field_gap hm hP 0, fun f hf => ?_⟩
  have hg := constant_price_limit hf L (gaussian_phase_limit hf continuous_const hP)
  refine ⟨hg, ?_⟩
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    (empirical_transfer hf (hu.approximation hC hc hf) hS hs).add (hg.comp scale_top)

/-- For every finite S the profile of the empirical risk lies above the free constant by at least
κ/(16q²), at every phase. -/
theorem profile_gap (hm : MeshGap κ K) (hS : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) :
    ∃ P : ℝ → ℝ, Continuous P ∧ (∀ s ∈ AddSubgroup.closure (logSteps S), Function.Periodic P s) ∧
      (∀ x, sharpC + κ/16/(S.card:ℝ)^2 ≤ P x) ∧ ∀ f, H1Density f →
      Tendsto (fun n => empiricalRisk S f n - phaseIntegral P f (widthScale n)) atTop (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hu⟩ := exists_uniformKMT
  obtain ⟨P, hP, hp⟩ := white_profile hs hS
  refine ⟨P, hP, hp.periods, field_gap hm hp, fun f hf => ?_⟩
  simpa only [Function.comp_def, sub_add_sub_cancel, add_zero] using
    (empirical_transfer hf (hu.approximation hC hc hf) hS hs).add
      ((gaussian_phase_limit hf hP hp).comp scale_top)

/-- For every finite S the limit inferior of the empirical risk is at least
(sharpC + κ/(16q²)) J f. -/
theorem empirical_gap (hm : MeshGap κ K) (hS : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : H1Density f) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, (sharpC + κ/16/(S.card:ℝ)^2) * J f - η ≤ empiricalRisk S f n := by
  obtain ⟨P, hP, hper, hge, hl⟩ := profile_gap hm hS hs
  obtain ⟨p, hp⟩ := hS
  have h1 : 0 < -log p := neg_pos.2 (log_neg (hs p hp).1 (hs p hp).2)
  filter_upwards [(hl f hf).eventually (lt_mem_nhds (neg_neg_of_pos hη))] with n hn
  linarith [phase_ge hf hP h1 (hper _ (AddSubgroup.subset_closure ⟨p, hp, .inl rfl⟩)) hge
    (widthScale n)]

end OracleCount.CountGap

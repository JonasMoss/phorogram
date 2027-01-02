import Greedy.GrownFloor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The bias of wide bins

If f has a slope of at least κ in absolute value on one interval, a histogram with bins of width at
least w has loss at least a constant times w^2, whatever its heights. So a floor of order h costs
h^2, for all prunings at once.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f g : ℝ → ℝ} {n : ℕ}

/-- f rises on [u,v] with slope at least κ, or it falls there with slope at least κ. -/
structure SlopeOn (f : ℝ → ℝ) (u v κ : ℝ) : Prop where
  left : 0 ≤ u
  lt : u < v
  right : v ≤ 1
  pos : 0 < κ
  slope : (∀ x y, u ≤ x → x ≤ y → y ≤ v → κ*(y-x) ≤ f y - f x) ∨
    ∀ x y, u ≤ x → x ≤ y → y ≤ v → κ*(y-x) ≤ f x - f y

/-- The squared distance to a constant on an interval of length L is at least κ^2 L^3/12. -/
theorem const_lower (hf : Continuous f) {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (h : (∀ x y, a ≤ x → x ≤ y → y ≤ b → κ*(y-x) ≤ f y - f x) ∨
      ∀ x y, a ≤ x → x ≤ y → y ≤ b → κ*(y-x) ≤ f x - f y) (m : ℝ) :
    κ^2/12*(b-a)^3 ≤ ∫ x in a..b, (m - f x)^2 := by
  have hc : Continuous fun x => (m - f x)^2 := (continuous_const.sub hf).pow 2
  have hc' : Continuous fun x => (m - f (a+b-x))^2 := by fun_prop
  have e : ∫ x in a..b, (m - f (a+b-x))^2 = ∫ x in a..b, (m - f x)^2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => (m - f x)^2)]
    congr 1 <;> ring
  have h1 : ∫ x in a..b, κ^2/2*(2*x-(a+b))^2 ≤
      ∫ x in a..b, ((m - f x)^2 + (m - f (a+b-x))^2) := by
    refine intervalIntegral.integral_mono_on hab (by apply Continuous.intervalIntegrable; fun_prop)
      ((hc.add hc').intervalIntegrable _ _) fun x hx => ?_
    have key : (κ*(2*x-(a+b)))^2 ≤ (f x - f (a+b-x))^2 := by
      rw [sq_le_sq]
      rcases le_total x (a+b-x) with hle | hle
      · have h0 : κ*(2*x-(a+b)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ (by linarith)
        rw [abs_of_nonpos h0]
        rcases h with h | h <;> have := h x (a+b-x) hx.1 hle (by linarith [hx.1])
        · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        · exact le_trans (by linarith) (le_abs_self _)
      · have h0 : 0 ≤ κ*(2*x-(a+b)) := mul_nonneg hκ (by linarith)
        rw [abs_of_nonneg h0]
        rcases h with h | h <;> have := h (a+b-x) x (by linarith [hx.2]) hle hx.2
        · exact le_trans (by linarith) (le_abs_self _)
        · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    nlinarith [sq_nonneg ((m - f x) + (m - f (a+b-x)))]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _), e] at h1
  have h2 : ∫ x in a..b, κ^2/2*(2*x-(a+b))^2 = κ^2/6*(b-a)^3 := by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => κ^2/12*(2*x-(a+b))^3) (κ^2/2*(2*x-(a+b))^2) x := by
      intro x _
      have := (((((hasDerivAt_id x).const_mul 2).sub_const (a+b)).pow 3).const_mul (κ^2/12))
      refine this.congr_deriv ?_
      simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  rw [h2] at h1
  linarith

section
variable {X : List ℝ} {l r : Cut X} {T : Tree X}

theorem tree_lower {u v κ w : ℝ} (hf : Continuous f) (hs : SlopeOn f u v κ) (hw : 0 < w)
    (hR : Root l r) (h : Leaves (fun l r => w ≤ r.x - l.x) l T r) :
    κ^2/12*(v-u)^3 * w^2 ≤ T.sum (fun l r => loss f l [] r) l r := by
  let q (c : Cut X) : ℝ := min (max c.x u) v
  set a := (v-u)*w
  have huv := sub_pos.mpr hs.lt
  have ha : 0 < a := mul_pos huv hw
  have hκ := hs.pos
  have h1 : T.sum (fun l r => κ^2/12*(3*a^2) * (q r - q l) + -(κ^2/12*(2*a^3)/w) * (r.x - l.x)) l r ≤
      T.sum (fun l r => loss f l [] r) l r := by
    refine sum_le (h.mono fun l r h => ?_)
    have hlr : l.x ≤ r.x := by linarith
    have hq : q l ≤ q r := min_le_min_right _ (max_le_max_right _ hlr)
    have hp : κ^2/12*(q r - q l)^3 ≤ loss f l [] r := by
      rcases hq.eq_or_lt with e | hlt
      · rw [e, sub_self, zero_pow three_ne_zero, mul_zero]
        exact intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _
      have b1 : u ≤ q l := le_min (le_max_right _ _) hs.lt.le
      have b2 : q r ≤ v := min_le_right _ _
      have b3 : l.x ≤ q l := by
        have : q l < v := hlt.trans_le b2
        have : q l = max l.x u := min_eq_left (not_lt.mp fun h' => by
          rw [show q l = v from min_eq_right h'.le] at this; exact lt_irrefl _ this)
        rw [this]; exact le_max_left _ _
      have b4 : q r ≤ r.x := by
        have : u < q r := b1.trans_lt hlt
        have : u < max r.x u := this.trans_le (min_le_left _ _)
        have : max r.x u = r.x := max_eq_left (le_of_not_ge fun h' => by
          rw [max_eq_right h'] at this; exact lt_irrefl _ this)
        exact (min_le_left _ _).trans this.le
      refine (const_lower hf hq hκ.le (hs.slope.imp
        (fun h x y hx hxy hy => h x y (b1.trans hx) hxy (hy.trans b2))
        (fun h x y hx hxy hy => h x y (b1.trans hx) hxy (hy.trans b2))) (height l r)).trans ?_
      refine intervalIntegral.integral_mono_interval b3 hq b4
        (Eventually.of_forall fun _ => sq_nonneg _) ?_
      exact ((continuous_const.sub hf).pow 2).intervalIntegrable _ _
    refine le_trans ?_ hp
    have b5 : 3*a^2*(q r - q l) - 2*a^3 ≤ (q r - q l)^3 := by
      have h0 : 0 ≤ q r - q l := sub_nonneg.mpr hq
      generalize q r - q l = z at *
      nlinarith [mul_nonneg (by linarith : 0 ≤ z + 2*a) (sq_nonneg (z-a))]
    have b6 : 2*a^3 ≤ 2*a^3/w*(r.x - l.x) := by
      calc 2*a^3 = 2*a^3/w*w := by field_simp
        _ ≤ _ := by gcongr
    have := mul_le_mul_of_nonneg_left (b5.trans' (sub_le_sub_left b6 _))
      (by positivity : 0 ≤ κ^2/12)
    refine le_trans (le_of_eq ?_) this
    ring
  refine le_trans (le_of_eq ?_) h1
  have e1 : q l = u := by
    simp only [q, hR.left, max_eq_right hs.left, min_eq_left hs.lt.le]
  have e2 : q r = v := by
    simp only [q, hR.right, max_eq_left (hs.lt.le.trans hs.right), min_eq_right hs.right]
  rw [sum_add, sum_mul, sum_mul, sum_tele q, sum_tele fun c => c.x, e1, e2, hR.left, hR.right]
  unfold a
  field_simp
  ring
end

/-- One lower bound with mean at least R for the loss of all trees on [0,1] with property Q. -/
def RiskGe (f : ℝ → ℝ) (n : ℕ) (R : ℝ) (Q : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop) : Prop :=
  ∃ B : (Fin n → ℝ) → ℝ, Integrable B (iidLaw (densLaw f) n) ∧
    R ≤ ∫ Y, B Y ∂iidLaw (densLaw f) n ∧
    ∀ᵐ Y ∂iidLaw (densLaw f) n, ∀ (l r : Cut (List.ofFn Y)) (T : Tree (List.ofFn Y)),
      Root l r → Q _ l T r → B Y ≤ treeLoss f l T r

/-- A choice of one tree per sample has expected loss at least R, if its loss is integrable. -/
theorem RiskGe.fit {R : ℝ} {Q : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop}
    (h : RiskGe f n R Q) (l r : ∀ Y : Fin n → ℝ, Cut (List.ofFn Y))
    (T : ∀ Y : Fin n → ℝ, Tree (List.ofFn Y))
    (hi : Integrable (fun Y => treeLoss f (l Y) (T Y) (r Y)) (iidLaw (densLaw f) n))
    (hT : ∀ᵐ Y ∂iidLaw (densLaw f) n, Root (l Y) (r Y) ∧ Q _ (l Y) (T Y) (r Y)) :
    R ≤ ∫ Y, treeLoss f (l Y) (T Y) (r Y) ∂iidLaw (densLaw f) n := by
  obtain ⟨B, hB, hR, h⟩ := h
  refine hR.trans (integral_mono_ae hB hi ?_)
  filter_upwards [h, hT] with Y h1 h2
  exact h1 _ _ _ h2.1 h2.2

/-- A tree that CART can fit is a pruning of a tree of allowed cuts. -/
theorem CartFit.legal {X : List ℝ} {l r : Cut X} {P : Tree X} {A : Rule X} {lam : ℝ}
    (h : CartFit f lam A l P r) : Legal A l P r := by
  obtain ⟨s, -, T, hT, rfl | h | h⟩ := h
  exacts [hT.legal, hT.legal.prune h.1, hT.legal.prune h.1]

/-- The lower bound under any rule that keeps the bins wide on the good event. -/
theorem rule_lower (hf : H1Density f) {u v κ c a ε : ℝ} (hs : SlopeOn f u v κ) (hc : 0 < c)
    (ha : 0 < a) (hε : 0 < ε) : ∃ (K : ℝ) (N : ℕ), 0 < K ∧ ∀ n : ℕ, N ≤ n → ∀ h : ℝ,
      c ≤ h * (n:ℝ)^(1/3:ℝ) → ∀ A : ∀ X : List ℝ, Rule X,
        (∀ X l c r, A X l c r → Inside l c r) →
        (∀ (X : List ℝ) (l r : Cut X) (G : Tree X), X.length = n → Root l r → Legal (A X) l G r →
          Good (ext f) X (ε*h) → Leaves (fun l r => a*h ≤ r.x - l.x) l G r) →
        RiskGe f n (K * h^2) fun X => Legal (A X) := by
  have hprob := hf.dens.prob
  have hs' : SlopeOn (ext f) u v κ := by
    have e : ∀ x, u ≤ x → x ≤ v → ext f x = f x := fun x h1 h2 =>
      ext_eq ⟨hs.left.trans h1, h2.trans hs.right⟩
    refine ⟨hs.left, hs.lt, hs.right, hs.pos, hs.slope.imp ?_ ?_⟩ <;>
    · intro h x y h1 h2 h3
      rw [e x h1 (h2.trans h3), e y (h1.trans h2) h3]
      exact h x y h1 h2 h3
  have huv := sub_pos.mpr hs.lt
  have hκ := hs.pos
  set κ' := ε^2*c^2/8
  have hκ' : 0 < κ' := by positivity
  have hlarge : ∀ᶠ n : ℕ in atTop, max 1 (max (2/(ε*c)) (4/κ')) ≤ (n:ℝ)^(1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  refine ⟨κ^2/12*(v-u)^3*a^2/2, max N 1, by positivity, fun n hn h hch A hA hgeo => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have := NeZero.of_pos (show 0 < n by omega)
  have hbig := hN n ((le_max_left _ _).trans hn)
  have ht3 := cube_root n
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  generalize (n:ℝ)^(1/3:ℝ) = t at *
  simp only [max_le_iff] at hbig
  obtain ⟨t1, t2, t3⟩ := hbig
  have ht : 0 < t := by linarith
  have hh : 0 < h := by
    by_contra hneg
    nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hneg)) ht.le]
  rw [div_le_iff₀ (by positivity)] at t2 t3
  have hnh : c * t^2 ≤ n * h := by
    rw [← ht3]; nlinarith [mul_le_mul_of_nonneg_right hch (sq_nonneg t)]
  set D : Set (Fin n → ℝ) := {Y | discrepancy (densLaw (ext f)) Y ≤ ε*h/4}
  have hD : MeasurableSet D := measurableSet_le (measurable_discrepancy _) measurable_const
  have hP : 1/2 ≤ (iidLaw (densLaw (ext f)) n).real D := by
    have h1 := dkw (n := n) (densLaw (ext f)) (show 0 ≤ ε*h/4 by positivity)
    have h2 : {Y : Fin n → ℝ | ε*h/4 < discrepancy (densLaw (ext f)) Y} = Dᶜ := by
      ext Y; simp [D]
    have h3 : (iidLaw (densLaw (ext f)) n).real Dᶜ ≤ 1/2 := by
      rw [← h2]
      refine h1.trans ?_
      have h4 : κ'*t ≤ 2*n*(ε*h/4)^2 := by
        have h5 : c^2 * t ≤ t^3 * h^2 := by
          have := pow_le_pow_left₀ hc.le hch 2
          nlinarith [mul_le_mul_of_nonneg_right this ht.le]
        rw [← ht3]; unfold κ'
        nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg ε)]
      have h6 : Real.exp (-2*n*(ε*h/4)^2) ≤ Real.exp (-4) :=
        Real.exp_le_exp.mpr (by linarith)
      have h7 : Real.exp (-4) ≤ 1/4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp (4:ℝ)
        norm_num at this ⊢; linarith
      linarith
    rw [probReal_compl_eq_one_sub hD] at h3
    linarith
  rw [hf.law_ext] at *
  refine ⟨D.indicator fun _ => κ^2/12*(v-u)^3*(a*h)^2, (integrable_const _).indicator hD, ?_, ?_⟩
  · rw [integral_indicator_const _ hD, smul_eq_mul]
    have : 0 ≤ κ^2/12*(v-u)^3*(a*h)^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hP this]
  · have hns : NullSingletonClass (densLaw f) := ⟨fun x =>
      ((withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (μ := volume) x)⟩
    filter_upwards [pi_ae_injective (μ := densLaw f) n] with Y hinj l r T hR hT
    by_cases hY : Y ∈ D
    · rw [indicator_of_mem hY]
      have hgood : Good (ext f) (List.ofFn Y) (ε*h) := by
        refine good_of_dkw hf.dens hinj ?_ ?_
        · exact hY
        · rw [div_le_div_iff₀ hn0 two_pos]
          have : t ≤ t^2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hnh hε.le,
            mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ε*c)]
      have hlr : l.x < r.x := by rw [hR.left, hR.right]; exact zero_lt_one
      rw [← treeLoss_ext hR, treeLoss_eq hT (hA _) hlr (hf.dens.cont.intervalIntegrable _ _)
        ((hf.dens.cont.pow 2).intervalIntegrable _ _)]
      exact tree_lower hf.dens.cont hs' (by positivity) hR
        (hgeo _ l r T (by simp) hR hT hgood)
    · rw [indicator_of_notMem hY]
      exact treeLoss_nonneg hR T

end GrownTree

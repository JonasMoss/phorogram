module
public import HistogramAIC.LikelihoodMean
import SharpCount.UpsLimitLoss
import Mathlib.Tactic

/-! A single movable cut in oracle/notes/likelihood-count.md,
"A lower bound on perfect optimism". -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

variable {n : ℕ}

theorem count_moments {l r : ℝ} (n : ℕ) :
    let p := linearLaw.real (Ioc l r)
    let Y := fun X : Sample n => (binCount X l r : ℝ) - n*p
    MemLp Y 2 (iid n) ∧ (∫ X, Y X ∂iid n) = 0 ∧
    (∫ X, Y X^2 ∂iid n) = n*(p*(1-p)) ∧
    Integrable (fun X => Y X^4) (iid n) ∧
    (∫ X, Y X^4 ∂iid n) ≤ 144*(1+n*p)^2 := by
  intro p Y
  let I := (Ioc l r).indicator (1 : ℝ → ℝ)
  have hi : Integrable I linearLaw := (integrable_const (1:ℝ)).indicator measurableSet_Ioc
  have he : (∫ x, I x ∂linearLaw) = p := integral_indicator_one measurableSet_Ioc
  have hp : 0 ≤ p := measureReal_nonneg
  have hp' : p ≤ 1 := by simpa only [probReal_univ] using (measureReal_mono (μ:=linearLaw) (subset_univ (Ioc l r)))
  let Z := fun x => I x - p
  have hm : Measurable Z := (measurable_const.indicator measurableSet_Ioc).sub_const p
  have hb (x) : I x = 0 ∨ I x = 1 := by simp [I,Set.indicator]; grind
  have hz (x) : |Z x| ≤ 1 := by
    rw [abs_le]
    rcases hb x with h|h <;> unfold Z <;> rw [h] <;> constructor <;> linarith
  have h0 : (∫ x, Z x ∂linearLaw) = 0 := by
    unfold Z; rw [integral_sub hi (integrable_const _),he]; simp
  have h2 : (∫ x, Z x^2 ∂linearLaw) = p*(1-p) := by
    have hh (x) : Z x^2 = (1-2*p)*I x + p^2 := by
      rcases hb x with h|h <;> unfold Z <;> rw [h] <;> ring
    simp_rw [hh]
    rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,he,
      integral_const,probReal_univ,one_smul]
    ring
  have hZ : MemLp Z 2 linearLaw := MemLp.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hz x))
  have hpi (i : Fin n) : MemLp (fun X : Sample n => Z (X i)) 2 (iid n) :=
    hZ.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => linearLaw) i)
  have hY : (fun X : Sample n => ∑ i, Z (X i)) = Y := by
    funext X
    simp [Z,I,Y,binCount,Finset.sum_sub_distrib,Set.indicator]
  have hmem : MemLp Y 2 (iid n) := hY ▸ (show MemLp (fun X : Sample n => ∑ i, Z (X i)) 2
    (iid n) from memLp_finsetSum _ fun i _ => hpi i)
  have hmean : (∫ X, Y X ∂iid n) = 0 := by
    rw [← hY,integral_finsetSum _ fun i _ => (hpi i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := measurePreserving_eval (fun _ : Fin n => linearLaw) i
    rw [← h0]
    conv_rhs => rw [← h.map_eq]
    rw [integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hZ.aestronglyMeasurable)]
  have hv := variance_sum_pi (μ := fun _ : Fin n => linearLaw) (X := fun _ => Z) fun _ => hZ
  rw [show (∑ i, fun X : Sample n => Z (X i)) = Y by
    ext X; simp only [Finset.sum_apply]; exact congrFun hY X] at hv
  rw [variance_of_integral_eq_zero hmem.aemeasurable hmean,
    variance_of_integral_eq_zero hZ.aemeasurable h0,h2,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  refine ⟨hmem,hmean,hv,?_⟩
  rw [← hY]
  exact SharpCount.sum_fourth hm hz h0 (h2.le.trans (by nlinarith)) hp n

theorem interpolation (x s : ℝ) (hs : 0 < s) :
    s^2*x^2 ≤ 64*s^3*|x| + x^4/4096 := by
  by_cases h : |x| ≤ 64*s
  · have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ s^2*|x| by positivity)
    rw [mul_assoc,← sq,sq_abs] at hh
    linarith [show 0 ≤ x^4 by positivity]
  have hh := pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 2
  rw [sq_abs] at hh
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg x), show 0 ≤ s^3*|x| by positivity]

theorem abs_count {l r : ℝ} (n : ℕ) (hn : 1 ≤ n*linearLaw.real (Ioc l r))
    (hp : linearLaw.real (Ioc l r) ≤ 1/2) :
    Real.sqrt (n*linearLaw.real (Ioc l r))/256 ≤
      ∫ X, |(binCount X l r : ℝ)-n*linearLaw.real (Ioc l r)| ∂iid n := by
  let p := linearLaw.real (Ioc l r)
  let s := Real.sqrt (n*p)
  let Y := fun X : Sample n => (binCount X l r : ℝ)-n*p
  obtain ⟨hm,_,he,hi,h4⟩ := count_moments (l:=l) (r:=r) n
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsq : s^2 = n*p := Real.sq_sqrt (by positivity)
  have hb := (hm.integrable (by norm_num)).abs.const_mul (64*s^3)
  have h := integral_mono (hm.integrable_sq.const_mul (s^2)) (hb.add (hi.div_const 4096))
    (fun X => interpolation (Y X) s hs)
  rw [integral_add' hb (hi.div_const _), integral_const_mul,he,integral_const_mul,integral_div] at h
  have hv : s^2/2 ≤ n*(p*(1-p)) := by
    rw [hsq]; nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ n*p by positivity)]
  have hf : 144*(1+n*p)^2 ≤ 576*s^4 := by
    rw [show s^4 = (s^2)^2 by ring,hsq]
    change 1 ≤ n*p at hn
    nlinarith
  change s/256 ≤ ∫ X, |Y X| ∂iid n
  apply le_of_mul_le_mul_left _ (show 0 < s^3 by positivity)
  unfold Y
  change _ ≤ 144*(1+n*p)^2 at h4
  change s^2*(n*(p*(1-p))) ≤ _ at h
  unfold p at *
  linarith [sq_nonneg (s^2),mul_le_mul_of_nonneg_left hv (sq_nonneg s)]


/-- Either sign of a centred count has the same expected positive part.
The two signs correspond to the two directions of a cut move. -/
theorem one_move {l r γ d : ℝ} (n : ℕ)
    (hn : 1 ≤ n*linearLaw.real (Ioc l r)) (hp : linearLaw.real (Ioc l r) ≤ 1/2)
    (hd : -(|γ| *Real.sqrt (n*linearLaw.real (Ioc l r))/1024) ≤
      d + γ*(n*linearLaw.real (Ioc l r))) :
    |γ| *Real.sqrt (n*linearLaw.real (Ioc l r))/1024 ≤
      ∫ X, max (d + γ*binCount X l r) 0 ∂iid n := by
  let p := linearLaw.real (Ioc l r)
  let Y := fun X : Sample n => (binCount X l r : ℝ) - n*p
  let Z := fun X : Sample n => d + γ*binCount X l r
  obtain ⟨hm,he,_⟩ := count_moments (l:=l) (r:=r) n
  have hi : Integrable Y (iid n) := hm.integrable (by norm_num)
  have hz : Integrable Z (iid n) := by
    have e : Z = fun X => d + γ*(Y X + n*p) := by ext X; simp [Z,Y]
    rw [e]
    exact (integrable_const _).add ((hi.add (integrable_const _)).const_mul _)
  have hj : Integrable (fun X => max (Z X) 0) (iid n) := hz.sup (integrable_const _)
  have h1 := hi.abs.const_mul |γ|
  have h2 := hi.const_mul γ
  have h3 := hj.const_mul 2
  have h := integral_mono (h1.add h2) (h3.sub (integrable_const (2*(-(|γ| * Real.sqrt (n*p)/1024)))))
    (fun X => by
      change |γ| *|Y X| + γ*Y X ≤ 2*max (Z X) 0 - 2*(-(|γ| * Real.sqrt (n*p)/1024))
      change -(|γ| * Real.sqrt (n*p)/1024) ≤ d+γ*(n*p) at hd
      rw [← abs_mul]
      have e : Z X = γ*Y X + (d+γ*(n*p)) := by unfold Z Y; ring
      rw [e]
      rcases le_total 0 (γ*Y X) with h|h
      · rw [abs_of_nonneg h]; linarith [le_max_left (γ*Y X+(d+γ*(n*p))) 0]
      rw [abs_of_nonpos h]; linarith [show 0 ≤ |γ| * Real.sqrt (n*p) by positivity,le_max_right (γ*Y X+(d+γ*(n*p))) 0])
  rw [integral_add' h1 h2,integral_sub' h3 (integrable_const _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const,
    probReal_univ,one_smul] at h
  change (∫ X, Y X ∂iid n) = 0 at he
  rw [he] at h
  have ha := mul_le_mul_of_nonneg_left (abs_count n hn hp) (abs_nonneg γ)
  unfold Y Z p at h
  linarith


theorem affine_mass {l r : ℝ} (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) :
    linearLaw.real (Ioc l r) = (r-l)*(density l + (r-l)/2) := by
  rw [← integral_indicator_one measurableSet_Ioc,integrate_linear]
  have e : (fun t => density t * (Ioc l r).indicator (1 : ℝ → ℝ) t) =
      (Ioc l r).indicator density := by ext t; simp [Set.indicator]
  rw [e,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hl hr),← intervalIntegral.integral_of_le h]
  unfold density
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

theorem window_move {u l r γ d : ℝ} (hu : 0 < u) (hu' : u ≤ 1/4)
    (hn : 2 ≤ n*u) (hs : n*u^3 ≤ 1/2097152)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hw : r-l = u)
    (hd : -(|γ| *n*u^2) ≤ d + γ*(n*linearLaw.real (Ioc l r))) :
    |γ| *Real.sqrt (n*u/2)/1024 ≤ ∫ X, max (d + γ*binCount X l r) 0 ∂iid n := by
  obtain ⟨hp,hq⟩ := Blocks.mass hl (show l ≤ r by linarith) hr
  rw [hw] at hp hq
  have h1 : n*u/2 ≤ n*linearLaw.real (Ioc l r) := by
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) n)]
  have he : 1024*n*u^2 ≤ Real.sqrt (n*linearLaw.real (Ioc l r)) := by
    apply Real.le_sqrt_of_sq_le
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ n*u by positivity)]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (abs_nonneg γ)) (by norm_num))
    (one_move n (by linarith) (by linarith) ?_)
  linarith [mul_le_mul_of_nonneg_left he (abs_nonneg γ)]

/-- Keep a cut or move it by u in the more favourable direction.
J is the jump in height and γ the jump in log height. -/
theorem two_directions {u t γ : ℝ} (J : ℝ) (hg : 0 ≤ γ) (hu : 0 < u)
    (hu' : u ≤ 1/4) (hn : 2 ≤ n*u) (hs : n*u^3 ≤ 1/2097152)
    (hl : 0 ≤ t-u) (hr : t+u ≤ 1) :
    γ*Real.sqrt (n*u/2)/1024 ≤
      (∫ X, max (n*u*J + (-γ)*binCount X t (t+u)) 0 ∂iid n) ∨
    γ*Real.sqrt (n*u/2)/1024 ≤
      ∫ X, max (-(n*u*J) + γ*binCount X (t-u) t) 0 ∂iid n := by
  have hp : 0 ≤ n*u := by positivity
  have hq : 0 ≤ (n:ℝ)*γ*u^2 := by positivity
  rcases le_total (γ*density t) J with h|h
  · left
    refine le_trans (le_of_eq ?_) (window_move hu hu' hn hs (by linarith) hr (by ring) ?_)
    · rw [abs_neg,abs_of_nonneg hg]
    rw [affine_mass (by linarith) (by linarith) hr,abs_neg,abs_of_nonneg hg]
    linarith [mul_le_mul_of_nonneg_left h hp]
  right
  refine le_trans (le_of_eq ?_) (window_move hu hu' hn hs hl (by linarith) (by ring) ?_)
  · rw [abs_of_nonneg hg]
  rw [affine_mass hl (by linarith) (by linarith),abs_of_nonneg hg]
  unfold density at *
  linarith [mul_le_mul_of_nonneg_left h hp]


def benefit (t u γ J : ℝ) (X : Sample n) :=
  max (max (n*u*J + (-γ)*binCount X t (t+u)) 0)
      (max (-(n*u*J) + γ*binCount X (t-u) t) 0)

theorem move_int (n : ℕ) (d γ l r : ℝ) :
    Integrable (fun X => max (d + γ*binCount X l r) 0) (iid n) := by
  have hi := (count_moments (l:=l) (r:=r) n).1.integrable (by norm_num)
  have h := hi.add (integrable_const ((n:ℝ)*linearLaw.real (Ioc l r)))
  simp only [Pi.add_def,sub_add_cancel] at h
  exact ((integrable_const d).add (h.const_mul γ)).sup (integrable_const _)

theorem benefit_int (n : ℕ) (t u γ J : ℝ) : Integrable (benefit t u γ J) (iid n) :=
  (move_int n _ _ _ _).sup (move_int n _ _ _ _)

theorem grid_gain {j : ℕ} (t γ J : Fin j → ℝ) {u : ℝ} (hu : 0 < u)
    (hu' : u ≤ 1/4) (hn : 2 ≤ n*u) (hs : n*u^3 ≤ 1/2097152)
    (ht : ∀ i, 0 ≤ t i-u ∧ t i+u ≤ 1 ∧ 0 ≤ γ i) :
    (∑ i, γ i)*Real.sqrt (n*u/2)/1024 ≤
      ∫ X, ∑ i, benefit (t i) u (γ i) (J i) X ∂iid n := by
  rw [integral_finsetSum _ (fun i _ => benefit_int n (t i) u (γ i) (J i)),
    Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hl,hr,hg⟩ := ht i
  rcases two_directions (J i) hg hu hu' hn hs hl hr with h|h
  · exact h.trans (integral_mono (move_int _ _ _ _ _) (benefit_int _ _ _ _ _)
      (fun X => le_max_left _ _))
  exact h.trans (integral_mono (move_int _ _ _ _ _) (benefit_int _ _ _ _ _)
    (fun X => le_max_right _ _))

open Filter

/-- The unresolved grid comparison separates the bias and the cost of
realising the simultaneous cut moves from the random count gain. -/
def GridComparison (c M : ℝ) : Prop :=
  ∃ α η K : ℝ, 0 < α ∧ 0 < η ∧ 0 ≤ K ∧
    ∀ᶠ m : ℕ in atTop, let n := m+1
    ∀ j : ℕ, c*scale n ≤ (j+1:ℕ) → ((j+1:ℕ):ℝ) ≤ M*scale n →
      ∃ (b u : ℝ) (t γ J : Fin j → ℝ),
        b ≤ K*H n*(j+1:ℕ) ∧ b ≤ riskAt n j ∧
        0 < u ∧ u ≤ 1/4 ∧ 2 ≤ n*u ∧ n*u^3 ≤ 1/2097152 ∧
        η*root n ≤ Real.sqrt (n*u/2) ∧ α ≤ ∑ i, γ i ∧
        (∀ i, 0 ≤ t i-u ∧ t i+u ≤ 1 ∧ 0 ≤ γ i) ∧
        (∫ X, ∑ i, benefit (t i) u (γ i) (J i) X ∂iid n) - b - α*η*root n/2048 ≤
          ∫ X, train j X ∂iid n

theorem moving_of_grid {c M : ℝ} (h : GridComparison c M) : MovingGain c M := by
  obtain ⟨α,η,K,ha,he,hK,h⟩ := h
  refine ⟨α*η/2048,K,by positivity,hK,?_⟩
  filter_upwards [h] with m hm
  intro n j hl hr
  obtain ⟨b,u,t,γ,J,hb,hd,hu,hu',hn,hs,he',ha',ht,hg⟩ := hm j hl hr
  refine ⟨b,hb,hd,?_⟩
  have hg' := grid_gain t γ J hu hu' hn hs ht
  have hh := mul_le_mul ha' he' (show 0 ≤ η*root n by unfold root; positivity) (ha.le.trans ha')
  linarith

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

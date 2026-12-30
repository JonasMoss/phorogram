module
public import HaarRisk.CartGate
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic

/-! Signed ancestor searches. The Brownian comparison and integer
quadrature are described in cart-signed.md. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Signed

open Gate

private theorem min_delta {t u : ℝ} (b : ℝ) (h : t ≤ u) :
    min u b - min t b ≤ u - t := by
  rcases le_total b t with h'|h'
  · rw [min_eq_right h', min_eq_right (h'.trans h)]
    linarith
  rw [min_eq_left h']
  linarith [min_le_left u b]

/-- Reducing the incoming budget by a given amount loses at most that
amount in prefix payments. This holds for any fixed allocation shares. -/
theorem early_delta (d : ℕ) (T : Tree) {t u : ℝ} (h : t ≤ u) :
    early d T u - early d T t ≤ u-t := by
  induction T generalizing d t u with
  | tip b hb => cases d <;> exact min_delta b h
  | split b n p hb hn hp l r il ir =>
    cases d with
    | zero => simpa [early] using sub_nonneg.mpr h
    | succ d =>
      let rem (v : ℝ) := min v b - min (min v b) n
      have hm : rem t ≤ rem u := by
        unfold rem
        linarith [min_delta n (min_le_min_right b h)]
      have hl := il d (mul_le_mul_of_nonneg_left hm hp.1)
      have hr := ir d (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hp.2))
      simp only [early]
      unfold rem at hl hr
      linarith [min_delta b h]

def bias : Tree → ℝ
  | .tip b _ => b
  | .split b .. => b

theorem early_cap (d : ℕ) (T : Tree) {t : ℝ} (ht : bias T ≤ t) :
    early d T t = early d T (bias T) := by
  cases T <;> cases d <;> simp only [bias, early] at * <;> rw [min_eq_right ht, min_self]

/-- Agreement at a split leaves the two full-budget prefix scores plus
the smaller of the actual charge and the bias gain. -/
theorem early_split (d : ℕ) (l r : Tree) {b n p : ℝ} (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hl : bias l = p*(bias l+bias r)) (hr : bias r = (1-p)*(bias l+bias r)) :
    early d l (bias l) + early d r (bias r) + min (b-(bias l+bias r)) n ≤
      early (d+1) (.split b n p hb hn hp l r) b := by
  simp only [early, min_self]
  rcases le_total (bias l+bias r) (b-min b n) with h|h
  · rw [early_cap d l (hl.le.trans (mul_le_mul_of_nonneg_left h hp.1)),
        early_cap d r (hr.le.trans (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.2)))]
    have h' : min (b-(bias l+bias r)) n ≤ min b n := by
      have hl0 : 0 ≤ bias l := by cases l <;> simp only [bias] <;> assumption
      have hr0 : 0 ≤ bias r := by cases r <;> simp only [bias] <;> assumption
      exact min_le_min_right _ (by linarith)
    linarith
  · have hl' := early_delta d l ((mul_le_mul_of_nonneg_left h hp.1).trans hl.ge)
    have hr' := early_delta d r
      ((mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.2)).trans hr.ge)
    linarith [min_le_left (b-(bias l+bias r)) n]

/-- Transfer the costs of both signed children even on disagreement.
The extra credit is capped before the realized gain is known. -/
theorem switch {b n g s c cost : ℝ} (hk : min b n ≤ cost) (hs : s ≤ b-g)
    (hg : b-n ≤ g) (hg' : 0 ≤ g) :
    s + min 0 (g-c) + max 0 (c-max 0 (b-n)) ≤ cost := by
  apply le_trans _ hk
  rw [← max_add_add_left]
  have hm := min_le_left (0:ℝ) (g-c)
  have hm' := min_le_right (0:ℝ) (g-c)
  have hn := le_max_right (0:ℝ) (b-n)
  have hn' := le_max_left (0:ℝ) (b-n)
  exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

theorem same {g n c : ℝ} :
    min 0 (g-c) + min c n ≤ min g n := by
  exact le_min (by linarith [min_le_right (0:ℝ) (g-c), min_le_left c n])
    (by linarith [min_le_left (0:ℝ) (g-c), min_le_right c n])

theorem negative_reserve {A b n g : ℝ} (hb : b = 4*A^2/3)
    (hn : 3*A^2/4 ≤ n) (hg : 3*A^2/4 ≤ g) : A^2/6 ≤ g-(b-n) := by
  linarith

/-- A layer can fail on a negative switch only inside a small tube. -/
theorem negative_failure {b n c x a t : ℝ}
    (hn : (a+t)^2 ≤ n) (hx : x ≤ c) (hf : max 0 (c-max 0 (b-n)) < x) :
    (a+t)^2 < b-c+x := by
  have h := lt_of_le_of_lt (le_max_right _ _) hf
  have ht : c-x < max 0 (b-n) := by linarith
  have := (lt_max_iff.mp ht).resolve_left (not_lt.mpr (sub_nonneg.mpr hx))
  linarith

/-- Common raw bridge strip from a small absolute maximum. -/
theorem raw_strip {A h r z : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ r)
    (hh : h ∈ Set.Icc (0.866:ℝ) 1) (ht : |A*h+z| ≤ A+r) :
    -(r+2*A) ≤ h*z ∧ h*z ≤ r+0.117*A := by
  have h₀ : 0 ≤ h := by linarith [hh.1]
  have hv : h*(1-h) ≤ 0.117 := by nlinarith [hh.1]
  have hh' := mul_le_mul_of_nonneg_right hh.2 hr
  constructor
  · have hz : -(r+2*A) ≤ z := by
      linarith [(abs_le.mp ht).1, mul_le_mul_of_nonneg_left hh.2 ha]
    nlinarith [mul_le_mul_of_nonneg_left hz h₀, mul_le_mul_of_nonneg_right hh.2 ha]
  · linarith [mul_le_mul_of_nonneg_left (abs_le.mp ht).2 h₀, mul_le_mul_of_nonneg_left hv ha]

/-- Taking two minima allows one cap for every split in a length cell. -/
theorem compensate {s g b₀ b₁ : ℝ} (hl : b₀ ≤ s) (hu : b₁ ≤ s+g) :
    b₀ ≤ s + min 0 (g-(b₁-b₀)) := by
  rw [← min_add_add_left]
  exact le_min (by linarith) (by linarith)

/-- Probability comparison after positive association under the cap.
u, f and v are the masses of the restriction, the cap and their overlap.
e and a are masses of the increasing event inside the cap before and
after imposing the restriction. -/
theorem clip {u f v e a : ℝ} (hf : 0 < f) (hu : 0 < u)
    (he : 0 ≤ e) (hv : v ≤ u) (hassoc : a*f ≤ e*v) :
    a/u ≤ e/f :=
  (div_le_div_iff₀ hu hf).mpr (hassoc.trans (mul_le_mul_of_nonneg_left hv he))

private theorem sorted_edges (a b c d : ℝ) :
    (min a c - min b d)^2 + (max a c - max b d)^2 ≤ (a-b)^2 + (c-d)^2 := by
  rcases le_total a c with h|h <;> rcases le_total b d with k|k
  · rw [min_eq_left h, min_eq_left k, max_eq_right h, max_eq_right k]
  · rw [min_eq_left h, min_eq_right k, max_eq_right h, max_eq_left k]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, min_eq_left k, max_eq_left h, max_eq_right k]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, min_eq_right k, max_eq_left h, max_eq_left k, add_comm]

section Grid

variable {X ι : Type*} [DistribLattice X] [Fintype ι]

/-- Unnormalized bridge density. Each edge joins two coordinate
projections, possibly constant pins, with weight 1/(2 * duration). -/
def density (u v : ι → LatticeHom X ℝ) (w : ι → ℝ) (x : X) :=
  Real.exp (-(∑ i, w i * (u i x - v i x)^2))

/-- Sorting two paths pointwise only reduces the joint quadratic energy. -/
theorem density_order (u v : ι → LatticeHom X ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : X) : density u v w x * density u v w y ≤
      density u v w (x ⊓ y) * density u v w (x ⊔ y) := by
  unfold density
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← neg_add, ← neg_add, neg_le_neg_iff,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [map_inf, map_inf, map_sup, map_sup, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sorted_edges _ _ _ _) (hw i)

/-- The grid itself can already be restricted to the coordinatewise cap.
Use f for the increasing test and g for the decreasing inherited event. -/
theorem grid_comparison [Fintype X] (u v : ι → LatticeHom X ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {f g : X → ℝ}
    (hf : Monotone f) (hg : Antitone g) (hf₀ : ∀ x, 0 ≤ f x) (hg₁ : ∀ x, g x ≤ 1) :
    (∑ x, density u v w x * (f x * g x)) * ∑ x, density u v w x ≤
    (∑ x, density u v w x * f x) * ∑ x, density u v w x * g x := by
  have h := fkg f (fun x => 1 - g x) (density u v w)
    (fun x => (Real.exp_pos _).le) hf₀ (fun x => sub_nonneg.mpr (hg₁ x)) hf
    (fun _ _ hxy => sub_le_sub_left (hg hxy) _) (density_order u v hw)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h
  linarith

end Grid

/-- Signed-tree credit when only the height of the negative competitor
is kept. At ties the two strict tests below deliberately earn zero. -/
def height (b g a m v n : ℝ) : ℝ :=
  if v < m then min g n else if m < v then g - max 0 (b-(a+v)^2) else 0

/-- The comparison on the negative branch needs no negative location. -/
theorem height_switch {b g a m v n cost kids : ℝ}
    (hv : m < v) (hk : min b ((a+v)^2) ≤ cost) (hs : kids ≤ b-g) :
    kids + height b g a m v n ≤ cost := by
  rw [height, ite_eq_right hv.not_gt, ite_eq_left hv]
  apply le_trans _ hk
  exact le_min (by linarith [le_max_left 0 (b-(a+v)^2)])
    (by linarith [le_max_right 0 (b-(a+v)^2)])

/-- Two disjoint events for a layer of the signed charge. -/
theorem height_layer {b g a m v n x : ℝ} (hx : x ≤ g)
    (h : (v < m ∧ x ≤ n) ∨ (m < v ∧ b-g+x ≤ (a+v)^2)) :
    x ≤ height b g a m v n := by
  unfold height
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [ite_eq_left h₁]
    exact le_min hx h₂
  · rw [ite_eq_right h₁.not_gt, ite_eq_left h₁]
    have ht : max 0 (b-(a+v)^2) ≤ g-x := max_le (by linarith) (by linarith)
    linarith

/-- A single crossing level can earn all of the gain on a negative switch. -/
theorem two_tests {b g a m v n : ℝ} (hg : 0 ≤ g)
    (hm : m < v → b-g ≤ (a+v)^2) :
    (if v < m then min g n else if m < v ∧ b < (a+v)^2 then g else 0) ≤
      height b g a m v n := by
  by_cases h : v < m
  · simp [height,h]
  rw [ite_eq_right h, height, ite_eq_right h]
  by_cases h' : m < v
  · rw [ite_eq_left h']
    split
    · next hv => linarith [max_le (le_refl (0:ℝ)) (sub_nonpos.mpr hv.2.le)]
    · have : max 0 (b-(a+v)^2) ≤ g := max_le hg (by linarith [hm h'])
      linarith
  simp [h']

/-- When the signed maximum is nonpositive the real winner is negative.
The two-test score can stop, charging at least the squared minimum signal
even without a large negative crossing. Here kids is the previous sum of
the two child scores. The bound on n is the negative-winner comparison. -/
theorem nonpositive_stop {m v b a n g kids : ℝ}
    (hm : m ≤ 0) (hv : 0 ≤ v) (ha : 0 ≤ a) (hs : a^2 = 9*b/16)
    (hg : a^2 ≤ g) (hk : kids ≤ b-g) (hn : (a+v)^2 ≤ n) :
    let pay := if b < (a+v)^2 then b else 9*b/16
    kids + (if v < m then min g n else if m < v ∧ b < (a+v)^2 then g else 0) ≤ pay ∧
      pay ≤ min b n := by
  have hb : 0 ≤ b := by nlinarith
  have h : 9*b/16 ≤ n := by nlinarith
  dsimp only
  rw [ite_eq_right (show ¬v < m by linarith)]
  by_cases hc : b < (a+v)^2
  · rw [ite_eq_left hc]
    constructor
    · split <;> nlinarith
    · exact le_min le_rfl (hc.le.trans hn)
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]
    exact ⟨by linarith, le_min (by linarith) h⟩

/-- If an omitted wall fails with probability r ≤ ε under the retained
walls, charge that event at the child bias b. The conclusion uses the
mean on acceptance, not the unconditional numerator. -/
theorem omitted_wall {d b r ε accepted lost : ℝ}
    (hr : r ≤ ε) (he : ε < 1) (hd : d ≤ b) (hl : lost ≤ b*r)
    (h : d ≤ (1-r)*accepted + lost) :
    (d-b*ε)/(1-ε) ≤ accepted := by
  have h₁ : (d-b*r)/(1-r) ≤ accepted := by
    rw [div_le_iff₀ (by linarith : 0 < 1-r)]
    linarith
  refine le_trans ?_ h₁
  rw [div_le_div_iff₀ (by linarith : 0 < 1-ε) (by linarith : 0 < 1-r)]
  linarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hr)]

/-- If the lower search wall is crossed either before or after the
last signed contact, the corresponding product masses can be added. -/
theorem crossing {l r u v a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ l-u) (hb' : b ≤ r) (hc' : c ≤ u) (hd' : d ≤ r-v) :
    a*b+c*d ≤ l*r-u*v := by
  have h₁ := mul_le_mul ha' hb' hb (ha.trans ha')
  have h₂ := mul_le_mul hc' hd' hd (hc.trans hc')
  linarith

/-- Upper bound on the saving at a positive winner of height T.
The squared signal at the pin is s². -/
theorem positive_saving {s A T : ℝ} (h : s ≤ A) (ht : 0 ≤ T) :
    s^2 - min (s^2) ((T-s)^2) ≤ max 0 (A^2 - (max 0 (T-A))^2) := by
  rw [sub_le_comm]
  refine le_min (sub_le_self _ (le_max_left _ _)) ?_
  rw [sub_le_comm]
  apply le_trans _ (le_max_right _ _)
  rcases le_total T A with ha|ha
  · rw [max_eq_left (by linarith : T-A ≤ 0)]
    nlinarith [mul_le_mul_of_nonneg_right h ht, sq_nonneg (T-A)]
  · rw [max_eq_right (by linarith : 0 ≤ T-A)]
    nlinarith [mul_le_mul_of_nonneg_right h ht]

/-- The same envelope covers the saving at a negative switch. -/
theorem negative_saving {b A T a : ℝ} (hb : b = 4*A^2/3) (ha : a^2 = 3*A^2/4)
    (ha' : 0 ≤ a) (hA : 0 ≤ A) (ht : 0 ≤ T) :
    max 0 (b - (a+T)^2) ≤ max 0 (A^2 - (max 0 (T-A))^2) := by
  rcases le_total T A with h|h
  · rw [max_eq_left (by linarith : T-A ≤ 0)]
    exact max_le_max le_rfl (by nlinarith [mul_nonneg ha' ht])
  · rw [max_eq_left (show b-(a+T)^2 ≤ 0 by nlinarith [mul_nonneg ha' ht])]
    exact le_max_left _ _

/-- The thirteenth powers of the child fractions sum to at most k.
The input for this implication is the integrated local saving bound. -/
theorem short_step {w localLoss kids k : ℝ} (hw : 0 ≤ w)
    (hk : k ≤ (3/4:ℝ)^13 + (1/4:ℝ)^13)
    (hl : localLoss ≤ 0.0615*w) (hc : kids ≤ 0.063*w*k) :
    localLoss + kids ≤ 0.063*w := by
  linarith [mul_le_mul_of_nonneg_left hk hw]

/-- With both signs still possible, take a common payment at the signed
pin. The competitor has height at least |m| on a switch. -/
theorem pin_floor {b g a m v n : ℝ} (ha : 0 ≤ a) (h : -m ≤ v) (hne : m ≠ v) :
    min (min g n) (g - max 0 (b-(a+|m|)^2)) ≤ height b g a m v n := by
  unfold height
  rcases lt_or_gt_of_ne hne with hv|hv
  · rw [ite_eq_right hv.not_gt, ite_eq_left hv]
    apply le_trans (min_le_right _ _)
    have hm : |m| ≤ v := abs_le.mpr ⟨by linarith, hv.le⟩
    exact sub_le_sub_left (max_le_max le_rfl (sub_le_sub_left
      (pow_le_pow_left₀ (add_nonneg ha (abs_nonneg m)) (add_le_add_right hm _) 2) _)) _
  · rw [ite_eq_left hv]
    exact min_le_left _ _

end OracleCount.Cart.Signed

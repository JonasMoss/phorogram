import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding a comparison chain to an ordered, separated net

The deterministic step of Section 3 of `oracle/notes/greedy-many-theory.md`.
Coordinates have been multiplied by n^(1/3). The bias coefficient is b²/12.
No independence assumption is involved in charging a selected chain to all sites.
-/

namespace GreedyRounding
noncomputable section

structure Params where
  c : ℝ
  Δ : ℝ
  η : ℝ
  r : ℝ
  hc : 0 ≤ c
  hΔ : 0 < Δ
  hη : 0 < η
  hsmall : η < 1
  hr : 0 < r
  htiny : 4 * r < η * Δ

/-- Grid position, image, their two assigned process values and a local
oscillation bound about the grid position. -/
structure Site where
  x : ℝ
  s : ℝ
  z : ℝ
  y : ℝ
  osc : ℝ

def Site.e (a : Site) : ℝ := |a.s - a.x|
def Site.err (a : Site) : ℝ := a.y - a.z

def factor (p : Params) : ℝ := (1 + p.η)^3 / (1 - p.η)
def coeff (p : Params) : ℝ := 2 * (1 + p.η) / (p.η * ((1 - p.η) * p.Δ))
def radius (p : Params) (a : Site) : ℝ := (2 + 2 / p.η) * a.e

def cost (p : Params) (l z : ℝ) : ℝ := p.c * l^3 + z^2 / l
def original (p : Params) (a b : Site) : ℝ := cost p (b.x - a.x) (b.z - a.z)
def rounded (p : Params) (a b : Site) : ℝ := cost p (b.s - a.s) (b.y - a.y)

def bad (p : Params) (a : Site) : ℝ :=
  if 2 * p.r < a.e then p.c * (radius p a)^3 + a.osc^2 / p.r else 0

def charge (p : Params) (a : Site) : ℝ := coeff p * a.err^2 + bad p a

/-- It is enough to bound oscillations to other images inside this radius. -/
def Controls (p : Params) (a b : Site) : Prop :=
  |b.s - a.x| ≤ radius p a → (b.y - a.y)^2 ≤ a.osc^2

/-- Adjacent or nonadjacent grid sites are Δ-separated. Images are ordered
and r-separated unless the same retained position and value are used. -/
def Ordered (p : Params) (a b : Site) : Prop :=
  p.Δ ≤ b.x - a.x ∧
  ((a.s = b.s ∧ a.y = b.y) ∨ p.r ≤ b.s - a.s) ∧
  Controls p a b ∧ Controls p b a

variable (p : Params)

theorem factor_nonneg : 0 ≤ factor p := by
  have := p.hη
  have h := sub_pos.mpr p.hsmall
  unfold factor
  positivity

theorem coeff_nonneg : 0 ≤ coeff p := by
  have := p.hη
  have hd := p.hΔ
  have h := sub_pos.mpr p.hsmall
  unfold coeff
  positivity

theorem bad_nonneg (a : Site) : 0 ≤ bad p a := by
  have hc := p.hc
  have he := p.hη
  have hr := p.hr
  unfold bad radius Site.e
  split <;> positivity

theorem charge_nonneg (a : Site) : 0 ≤ charge p a :=
  add_nonneg (mul_nonneg (coeff_nonneg p) (sq_nonneg _)) (bad_nonneg p a)

theorem original_nonneg {a b : Site} (h : p.Δ ≤ b.x - a.x) : 0 ≤ original p a b := by
  have := p.hΔ.trans_le h
  have hc := p.hc
  unfold original cost
  positivity

private theorem young (x u v : ℝ) :
    (x + v - u)^2 ≤ (1 + p.η)*x^2 + 2*(1+p.η)*(u^2+v^2)/p.η := by
  have he := p.hη
  rw [← sub_le_iff_le_add', le_div_iff₀ he]
  linarith only [sq_nonneg (p.η*x-v+u),
    mul_nonneg (show 0 ≤ 1+p.η by positivity) (sq_nonneg (u+v))]

private theorem good_noise {l m : ℝ} (hl : p.Δ ≤ l) (hm : (1-p.η)*l ≤ m)
    (x u v : ℝ) :
    (x+v-u)^2 / m ≤ factor p * (x^2/l) + coeff p * (u^2+v^2) := by
  have he := p.hη
  have hd := p.hΔ
  have hs := sub_pos.mpr p.hsmall
  have hl0 := hd.trans_le hl
  have hb : 1+p.η ≤ (1+p.η)^3 := by
    nlinarith only [he, sq_nonneg p.η, pow_nonneg he.le 3]
  calc
    _ ≤ ((1+p.η)*x^2 + 2*(1+p.η)*(u^2+v^2)/p.η) / ((1-p.η)*l) :=
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hm).trans
        (div_le_div_of_nonneg_right (young p x u v) (by positivity))
    _ ≤ ((1+p.η)^3*x^2)/((1-p.η)*l) +
        (2*(1+p.η)*(u^2+v^2)/p.η)/((1-p.η)*p.Δ) := by
      rw [add_div]
      exact add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
          (by positivity))
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hl hs.le))
    _ = _ := by
      unfold factor coeff
      field_simp

private theorem good_bias {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h : m ≤ (1+p.η)*l) : p.c * m^3 ≤ factor p * (p.c*l^3) := by
  have he := p.hη
  have hc := p.hc
  have hs := sub_pos.mpr p.hsmall
  have hfac : (1+p.η)^3 ≤ factor p := by
    unfold factor
    apply (le_div_iff₀ hs).mpr
    linarith only [mul_nonneg (show 0 ≤ (1+p.η)^3 by positivity) he.le]
  calc
    _ ≤ p.c * ((1+p.η)*l)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm h 3) hc
    _ = (1+p.η)^3 * (p.c*l^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfac (by positivity)

private theorem bad_side {a b : Site} (hx : p.Δ ≤ |b.x-a.x|)
    (hs : p.r ≤ |b.s-a.s|) (hg : p.η*|b.x-a.x| < a.e+b.e)
    (he : b.e ≤ a.e) (ho : Controls p a b) :
    cost p |b.s-a.s| (b.y-a.y) ≤ bad p a := by
  have hη := p.hη
  have hbad : 2*p.r < a.e := by
    linarith only [p.htiny, mul_le_mul_of_nonneg_left hx hη.le, hg, he]
  have hl : |b.x-a.x| ≤ (2/p.η)*a.e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith only [hg,he]
  have h1 : |b.s-a.x| ≤ b.e + |b.x-a.x| := abs_sub_le _ _ _
  have h2 : |b.s-a.s| ≤ |b.s-a.x| + a.e := by
    unfold Site.e
    rw [abs_sub_comm a.s a.x]
    exact abs_sub_le _ _ _
  have ha : 0 ≤ a.e := abs_nonneg _
  have hy : |b.s-a.x| ≤ radius p a := by
    unfold radius
    linarith only [h1,hl,he,ha]
  have hw : |b.s-a.s| ≤ radius p a := by
    unfold radius
    linarith only [h2,h1,hl,he]
  unfold cost bad
  rw [ite_eq_left hbad]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 3) p.hc)
    ((div_le_div_of_nonneg_left (sq_nonneg _) p.hr hs).trans
      (div_le_div_of_nonneg_right (ho hy) p.hr.le))

/-- Per-bin bound. A large relative movement is paid for by only the
endpoint with the larger movement, even if the other endpoint is unchanged. -/
theorem edge_transfer {a b : Site} (h : Ordered p a b) :
    rounded p a b ≤ factor p * original p a b + (charge p a + charge p b) := by
  obtain ⟨hx,hs,hab,hba⟩ := h
  have h0 := mul_nonneg (factor_nonneg p) (original_nonneg p hx)
  have h1 := charge_nonneg p a
  have h2 := charge_nonneg p b
  rcases hs with ⟨hs,_⟩|hs
  · have he : rounded p a b = 0 := by simp [rounded, cost, hs]
    rw [he]
    exact add_nonneg h0 (add_nonneg h1 h2)
  have hl := p.hΔ.trans_le hx
  have hm := p.hr.trans_le hs
  by_cases hg : a.e + b.e ≤ p.η * (b.x-a.x)
  · have ha := abs_le.mp (show |a.s-a.x| ≤ a.e from le_rfl)
    have hb := abs_le.mp (show |b.s-b.x| ≤ b.e from le_rfl)
    have hlow : (1-p.η)*(b.x-a.x) ≤ b.s-a.s := by linarith only [hg,ha.2,hb.1]
    have hhigh : b.s-a.s ≤ (1+p.η)*(b.x-a.x) := by linarith only [hg,ha.1,hb.2]
    have hnoise := good_noise p hx hlow (b.z-a.z) a.err b.err
    have heq : b.z-a.z+b.err-a.err = b.y-a.y := by unfold Site.err; ring
    rw [heq] at hnoise
    have hbias := good_bias p hl.le hm.le hhigh
    unfold rounded original cost charge
    linarith only [hnoise,hbias,bad_nonneg p a,bad_nonneg p b]
  · have hg' := lt_of_not_ge hg
    have hx' : p.Δ ≤ |b.x-a.x| := hx.trans (le_abs_self _)
    have hs' : p.r ≤ |b.s-a.s| := hs.trans (le_abs_self _)
    have hu : p.η*|b.x-a.x| < a.e+b.e := by rw [abs_of_pos hl]; exact hg'
    rcases le_total b.e a.e with he|he
    · have hbad := bad_side p hx' hs' hu he hab
      rw [abs_of_pos hm] at hbad
      have ha : rounded p a b ≤ charge p a :=
        hbad.trans (le_add_of_nonneg_left
          (mul_nonneg (coeff_nonneg p) (sq_nonneg _)))
      exact ha.trans ((le_add_of_nonneg_right h2).trans (le_add_of_nonneg_left h0))
    · rw [abs_sub_comm, add_comm a.e] at hu
      rw [abs_sub_comm] at hx' hs'
      have hbad := bad_side p hx' hs' hu he hba
      rw [abs_sub_comm, abs_of_pos hm] at hbad
      have hrev : rounded p a b = cost p (b.s-a.s) (a.y-b.y) := by
        unfold rounded cost
        rw [sub_sq_comm a.y b.y]
      have hb : rounded p a b ≤ charge p b := by
        rw [hrev]
        exact hbad.trans (le_add_of_nonneg_left
          (mul_nonneg (coeff_nonneg p) (sq_nonneg _)))
      exact hb.trans ((le_add_of_nonneg_left h1).trans (le_add_of_nonneg_left h0))

/-- Sum over consecutive pairs. -/
def chainCost (V : Site → Site → ℝ) : List Site → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => V a b + chainCost V (b :: xs)

private theorem chain_bound {a : Site} {xs : List Site}
    (h : (a :: xs).Pairwise (Ordered p)) :
    chainCost (rounded p) (a :: xs) + charge p a ≤
      factor p * chainCost (original p) (a :: xs) + 2*((a :: xs).map (charge p)).sum := by
  induction xs generalizing a with
  | nil =>
    simp only [chainCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith only [charge_nonneg p a]
  | cons b xs ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    have hh := edge_transfer p (h1 b (.head _))
    have ht := ih h2
    rw [chainCost, chainCost, List.map_cons, List.sum_cons]
    linarith only [hh,ht]

private theorem charge_mono {xs ys : List Site} (h : xs.Sublist ys) :
    (xs.map (charge p)).sum ≤ (ys.map (charge p)).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [List.map_cons, List.sum_cons]
    exact ih.trans (le_add_of_nonneg_left (charge_nonneg p a))
  | cons_cons a _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_le_add le_rfl ih

/-- Every grid comparator, including one chosen from the same data, can
be moved to the net. The additive errors sum over *all* grid sites,
independently of which subsequence the comparator used. -/
theorem transfer {grid xs : List Site} (hg : grid.Pairwise (Ordered p))
    (h : xs.Sublist grid) :
    chainCost (rounded p) xs ≤ factor p * chainCost (original p) xs +
      2 * (grid.map (charge p)).sum := by
  have hm := charge_mono p h
  cases xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hm
    simp only [chainCost]
    linarith only [hm]
  | cons a xs =>
    have hb := chain_bound p (hg.sublist h)
    linarith only [hb,hm,charge_nonneg p a]

end
end GreedyRounding

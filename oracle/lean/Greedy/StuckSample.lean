import Greedy.Stuck
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Histograms of a sample on one bin

A sample is a list of points, ties allowed. A cut stores its place and the number of observations
sent to its left, which may be any number that puts only observations at the cut itself in doubt.
The loss is the integral of (H - f)^2 over the bin, where H has the empirical heights of the cut bin.
-/

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace GreedyStuck

/-- A cut of the sample X. All observations below x go left, all above x go right, and each
observation at x may go to either side. So k is the number of observations sent left. -/
structure Cut (X : List ℝ) where
  x : ℝ
  k : ℕ
  below : X.countP (fun y => y < x) ≤ k
  above : k ≤ X.countP (fun y => y ≤ x)

variable {X : List ℝ}

/-- Empirical mass over width, for the bin between two cuts. -/
def height (a b : Cut X) : ℝ := ((b.k : ℝ) - a.k) / X.length / (b.x - a.x)

/-- The histogram on the bin from a to r after cutting it at cs. -/
def hist (a : Cut X) : List (Cut X) → Cut X → ℝ → ℝ
  | [], r, _ => height a r
  | c :: cs, r, x => if x ≤ c.x then height a c else hist c cs r x

/-- Integrated squared error over the bin from l to r after cutting it at cs. -/
def loss (f : ℝ → ℝ) (l : Cut X) (cs : List (Cut X)) (r : Cut X) : ℝ :=
  ∫ x in l.x..r.x, (hist l cs r x - f x)^2

/-- cs is a finite set of cuts inside the bin from l to r, listed from left to right. -/
def Cuts (l : Cut X) (cs : List (Cut X)) (r : Cut X) : Prop := Increasing Cut.x l cs r

/-- The number of observations between two cuts is what the heights use. -/
theorem Cut.k_le {a b : Cut X} (h : a.x < b.x) : a.k ≤ b.k :=
  a.above.trans ((List.countP_mono_left fun y _ hy => by
    simp only [decide_eq_true_eq] at hy ⊢; exact hy.trans_lt h).trans b.below)

variable {f : ℝ → ℝ}

theorem sq_integrable {u v : ℝ} (h1 : IntervalIntegrable f volume u v)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume u v) (h : ℝ) :
    IntervalIntegrable (fun x => (h - f x)^2) volume u v := by
  have : (fun x => (h - f x)^2) = fun x => h^2 - 2*h * f x + f x ^ 2 := by ext x; ring
  rw [this]
  exact (intervalIntegrable_const.sub (h1.const_mul _)).add h2

theorem bin_eq {u v : ℝ} (h1 : IntervalIntegrable f volume u v)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume u v) (h : ℝ) :
    ∫ x in u..v, (h - f x)^2 =
      (∫ x in u..v, f x ^ 2) + h^2 * (v-u) - 2*h * ∫ x in u..v, f x := by
  have : (fun x => (h - f x)^2) = fun x => h^2 - 2*h * f x + f x ^ 2 := by ext x; ring
  rw [this, intervalIntegral.integral_add (intervalIntegrable_const.sub (h1.const_mul _)) h2,
    intervalIntegral.integral_sub intervalIntegrable_const (h1.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- The loss is a sum over the bins. -/
theorem loss_cons {a r : Cut X} {cs : List (Cut X)} (hi : Cuts a cs r)
    (h1 : IntervalIntegrable f volume a.x r.x)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume a.x r.x) :
    IntervalIntegrable (fun x => (hist a cs r x - f x)^2) volume a.x r.x ∧
    ∀ c cs', cs = c :: cs' → loss f a cs r = loss f a [] c + loss f c cs' r := by
  induction cs generalizing a with
  | nil => exact ⟨sq_integrable h1 h2 _, fun _ _ h => by simp at h⟩
  | cons c cs ih =>
    obtain ⟨hac, hi⟩ := increasing_cons.mp hi
    have hcr : c.x < r.x := hi.lt
    have s1 : uIcc a.x c.x ⊆ uIcc a.x r.x := by
      rw [uIcc_of_le hac.le, uIcc_of_le (hac.trans hcr).le]
      exact Icc_subset_Icc le_rfl hcr.le
    have s2 : uIcc c.x r.x ⊆ uIcc a.x r.x := by
      rw [uIcc_of_le hcr.le, uIcc_of_le (hac.trans hcr).le]
      exact Icc_subset_Icc hac.le le_rfl
    have e1 : ∀ x ∈ Ι a.x c.x, (height a c - f x)^2 = (hist a (c::cs) r x - f x)^2 := by
      intro x hx
      rw [uIoc_of_le hac.le] at hx
      rw [hist, ite_eq_left hx.2]
    have e2 : ∀ x ∈ Ι c.x r.x, (hist c cs r x - f x)^2 = (hist a (c::cs) r x - f x)^2 := by
      intro x hx
      rw [uIoc_of_le hcr.le] at hx
      rw [hist, ite_eq_right (not_le.mpr hx.1)]
    have i1 := sq_integrable (h1.mono_set s1) (h2.mono_set s1) (height a c)
    have i2 := (ih hi (h1.mono_set s2) (h2.mono_set s2)).1
    have j1 := i1.congr e1
    have j2 := i2.congr e2
    refine ⟨j1.trans j2, ?_⟩
    intro d ds hd
    obtain ⟨rfl, rfl⟩ := List.cons.inj hd
    rw [loss, ← intervalIntegral.integral_add_adjacent_intervals j1 j2, loss, loss]
    exact congrArg₂ (· + ·)
      (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => (e1 x hx).symm))
      (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => (e2 x hx).symm))

/-- Primitive of the target on the bin from l to r, minus its chord. -/
def target (f : ℝ → ℝ) (l r c : Cut X) : ℝ :=
  (∫ x in l.x..c.x, f x) - (c.x - l.x) / (r.x - l.x) * ∫ x in l.x..r.x, f x

/-- Empirical mass minus target mass from l to c, minus its chord. -/
def noise (f : ℝ → ℝ) (l r c : Cut X) : ℝ :=
  ((c.k:ℝ) - l.k) / X.length - (∫ x in l.x..c.x, f x) -
    (c.x - l.x) / (r.x - l.x) * (((r.k:ℝ) - l.k) / X.length - ∫ x in l.x..r.x, f x)

theorem target_ends {l r : Cut X} (h : l.x < r.x) :
    target f l r l = 0 ∧ target f l r r = 0 := by
  have := (sub_pos.mpr h).ne'
  simp [target, div_self this]

theorem noise_ends {l r : Cut X} (h : l.x < r.x) :
    noise f l r l = 0 ∧ noise f l r r = 0 := by
  have := (sub_pos.mpr h).ne'
  simp [noise, div_self this]

theorem loss_expand {l r : Cut X} (hlr : l.x < r.x)
    (h1 : IntervalIntegrable f volume l.x r.x)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume l.x r.x)
    {cs : List (Cut X)} : ∀ {a : Cut X}, l.x ≤ a.x → Cuts a cs r →
    ∃ A B C : ℝ, A = (((r.k:ℝ) - l.k) / X.length - ∫ x in l.x..r.x, f x) / (r.x - l.x) ∧
      B = (∫ x in l.x..r.x, f x) / (r.x - l.x) ∧ C = A^2 - B^2 ∧
    loss f a cs r = (∫ x in a.x..r.x, f x ^ 2) - energy Cut.x (target f l r) (noise f l r) a cs r +
      2*A*(noise f l r r - noise f l r a) - 2*B*(target f l r r - target f l r a) +
      C*(r.x - a.x) := by
  have sub {u v : ℝ} (hu : l.x ≤ u) (huv : u < v) (hv : v ≤ r.x) : uIcc u v ⊆ uIcc l.x r.x := by
    rw [uIcc_of_le huv.le, uIcc_of_le hlr.le]
    exact Icc_subset_Icc hu hv
  have one {a b : Cut X} (ha : l.x ≤ a.x) (hab : a.x < b.x) (hb : b.x ≤ r.x)
      (A B : ℝ) (hA : A = (((r.k:ℝ) - l.k) / X.length - ∫ x in l.x..r.x, f x) / (r.x - l.x))
      (hB : B = (∫ x in l.x..r.x, f x) / (r.x - l.x)) :
      loss f a [] b = (∫ x in a.x..b.x, f x ^ 2) -
        edge Cut.x (target f l r) (noise f l r) a b +
        2*A*(noise f l r b - noise f l r a) - 2*B*(target f l r b - target f l r a) +
        (A^2 - B^2)*(b.x - a.x) := by
    have i1 := h1.mono_set (sub ha hab hb)
    have i2 := h2.mono_set (sub ha hab hb)
    have i3 : IntervalIntegrable f volume l.x a.x := h1.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le hlr.le]; exact Icc_subset_Icc le_rfl (hab.le.trans hb))
    have hF : (∫ x in a.x..b.x, f x) = (∫ x in l.x..b.x, f x) - ∫ x in l.x..a.x, f x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals i3 i1]; ring
    have hN : noise f l r b - noise f l r a =
        ((b.k:ℝ) - a.k) / X.length - (∫ x in a.x..b.x, f x) - A * (b.x - a.x) := by
      rw [hF, hA]; unfold noise; ring
    have hT : target f l r b - target f l r a = (∫ x in a.x..b.x, f x) - B * (b.x - a.x) := by
      rw [hF, hB]; unfold target; ring
    have hw := (sub_pos.mpr hab).ne'
    unfold loss edge
    simp only [hist]
    rw [bin_eq i1 i2, hN, hT, height]
    generalize ((b.k:ℝ) - a.k) / X.length = m
    field_simp
    ring
  intro a ha hi
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  induction cs generalizing a with
  | nil => exact one ha (increasing_nil.mp hi) le_rfl _ _ rfl rfl
  | cons c cs ih =>
    have hi' := hi
    obtain ⟨hac, hcr⟩ := increasing_cons.mp hi
    have hcr' : c.x < r.x := hcr.lt
    have har := hac.trans hcr'
    rw [(loss_cons hi (h1.mono_set (sub ha har le_rfl)) (h2.mono_set (sub ha har le_rfl))).2
      c cs rfl, ih (ha.trans hac.le) hcr, one ha hac hcr'.le _ _ rfl rfl,
      ← intervalIntegral.integral_add_adjacent_intervals
        (h2.mono_set (sub ha hac hcr'.le)) (h2.mono_set (sub (ha.trans hac.le) hcr' le_rfl))]
    simp only [energy]
    ring

/-- The gain of a set of cuts is the energy of the target minus the energy of the noise. -/
theorem gain_eq {l r : Cut X} {cs : List (Cut X)} (hcs : Cuts l cs r)
    (h1 : IntervalIntegrable f volume l.x r.x)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume l.x r.x) :
    loss f l [] r - loss f l cs r = energy Cut.x (target f l r) (noise f l r) l cs r := by
  have hlr : l.x < r.x := hcs.lt
  obtain ⟨_, _, _, rfl, rfl, rfl, e1⟩ := loss_expand hlr h1 h2 le_rfl hcs
  obtain ⟨_, _, _, rfl, rfl, rfl, e2⟩ := loss_expand hlr h1 h2 le_rfl (increasing_nil.mpr hlr)
  rw [e1, e2]
  simp only [energy, edge, (target_ends hlr).1, (target_ends hlr).2,
    (noise_ends hlr).1, (noise_ends hlr).2]
  ring

end GreedyStuck

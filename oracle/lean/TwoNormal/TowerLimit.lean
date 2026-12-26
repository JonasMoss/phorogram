module

public import TwoNormal.TowerNext
public import CantorBins.SlowTower
import Mathlib.Tactic

/-!
# The limit of the moves

`u (k+1) = u k + φ k`, and each `φ k` is a move. The limit `U` is smooth. For each `k` its density
is a tilted copy of the density of `u k` (`Chain.tilted`), and its slope is that of `u k` up to a
small set (`Chain.slope`). It is constant on no interval (`Chain.moves`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins
open CantorBins.Bumps (dens dens_eq dens_zero)

/-- A row of moves that starts at the constant density. -/
structure Chain (η : ℝ) (w : ℕ → ℝ → ℝ≥0) (u φ : ℕ → ℝ → ℝ) (r : ℕ → ℝ) : Prop where
  pos : 0 < η
  half : η ≤ 1 / 2
  zero : ∀ x, u 0 x = 0
  next : ∀ k x, u (k + 1) x = u k x + φ k x
  state : ∀ k, State η k (u k) (r k)
  move : ∀ k, Move η (w k) k (u k) (r k) (φ k) (r (k + 1))

variable {η : ℝ} {w : ℕ → ℝ → ℝ≥0} {u φ : ℕ → ℝ → ℝ} {r : ℕ → ℝ} {a b c x y : ℝ} {k : ℕ}

/-- The limit. -/
def top (φ : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := ∑' k, φ k x

namespace Chain
variable (h : Chain η w u φ r)
include h

theorem mild (k : ℕ) : Mild (u k) := (h.state k).mild h.pos h.half

theorem bound (k : ℕ) (x : ℝ) : ‖φ k x‖ ≤ η * (1 / 2) ^ (k + 1) := by
  simpa only [norm_iteratedFDeriv_zero] using (h.move k).small 0 (Nat.zero_le _) x

theorem bound' (k : ℕ) (x : ℝ) : ‖deriv (φ k) x‖ ≤ η * (1 / 2) ^ (k + 1) := by
  have := (h.move k).small 1 (by omega) x
  rwa [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv] at this

omit h in
theorem sums (η : ℝ) (j : ℕ) : HasSum (fun k : ℕ => η * (1 / 2 : ℝ) ^ (k + j + 1))
    (η * (1 / 2) ^ j) := by
  have := hasSum_geometric_two.mul_left (η * (1 / 2 : ℝ) ^ (j + 1))
  convert this using 1
  · funext k; rw [show k + j + 1 = (j + 1) + k by ring, pow_add]; ring
  · rw [pow_succ]; ring

theorem summable (x : ℝ) : Summable fun k => φ k x :=
  Summable.of_norm_bounded (sums η 0).summable fun k => h.bound k x

theorem partial_sum (k : ℕ) (x : ℝ) : u k x = ∑ i ∈ Finset.range k, φ i x := by
  induction k with
  | zero => simpa using h.zero x
  | succ k ih => rw [h.next, ih, Finset.sum_range_succ]

/-- What is still to come after `k` moves. -/
theorem tail (k : ℕ) (x : ℝ) : top φ x - u k x = ∑' i, φ (i + k) x := by
  rw [h.partial_sum, sub_eq_iff_eq_add', top, (h.summable x).sum_add_tsum_nat_add k]

theorem near (k : ℕ) (x : ℝ) : |top φ x - u k x| ≤ η * (1 / 2) ^ k := by
  rw [h.tail, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (sums η k) fun i => h.bound _ x

theorem radius (k i : ℕ) : r (i + k) ≤ r k * (1 / 2) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := (h.move (i + k)).half
    rw [show i + 1 + k = i + k + 1 by ring, pow_succ]; linarith

/-- The later moves are small against the radius. -/
theorem near_radius (k : ℕ) (x : ℝ) : |top φ x - u k x| ≤ r k / 2 := by
  rw [h.tail, ← Real.norm_eq_abs]
  have h1 := hasSum_geometric_two.mul_left (r k / 4)
  rw [show r k / 4 * 2 = r k / 2 by ring] at h1
  exact tsum_of_norm_bounded h1 fun i => ((h.move (i + k)).size x).trans (by
    have := h.radius k i; linarith)

theorem lim (x : ℝ) : Tendsto (fun k => u k x) atTop (𝓝 (top φ x)) := by
  have := (h.summable x).hasSum.tendsto_sum_nat
  exact this.congr fun k => (h.partial_sum k x).symm

theorem smooth : ContDiff ℝ ∞ (top φ) :=
  contDiff_tsum_of_eventually (v := fun _ k => η * (1 / 2) ^ (k + 0 + 1))
    (fun k => (h.move k).smooth) (fun _ _ => (sums η 0).summable) fun m _ => by
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop m] with k hk x using (h.move k).small m (by omega) x

theorem size (x : ℝ) : |top φ x| ≤ η := by
  have := h.near 0 x
  rwa [h.zero, sub_zero, pow_zero, mul_one] at this

omit h in
theorem pow_zero_lim (c : ℝ) : Tendsto (fun k : ℕ => c * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul c

theorem mild_top : Mild (top φ) := by
  refine ⟨h.smooth, ?_, fun x => (h.size x).trans h.half⟩
  have h1 (k : ℕ) : |∫ t in (0 : ℝ)..1, top φ t| ≤ η * (1 / 2) ^ k := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t => top φ t - u k t) fun t _ => h.near k t
    rw [intervalIntegral.integral_sub (h.smooth.continuous.intervalIntegrable _ _)
      ((h.state k).smooth.continuous.intervalIntegrable _ _), (h.state k).mean] at h3
    simpa using h3
  exact abs_nonpos_iff.1 (ge_of_tendsto (pow_zero_lim η) (.of_forall h1))

/-- **Slopes stay.** On an interval that is free after `k` moves only a constant is added. -/
theorem frozen (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) (hf : Free (u k) a b) :
    ∃ c, ∀ x ∈ Ioo a b, top φ x = u k x + c := by
  have key (i : ℕ) : Free (u (i + k)) a b ∧ ∃ c, ∀ x ∈ Ioo a b, u (i + k) x = u k x + c := by
    induction i with
    | zero => rw [Nat.zero_add]; exact ⟨hf, 0, fun x _ => (add_zero _).symm⟩
    | succ i ih =>
      obtain ⟨g1, c, g2⟩ := ih
      obtain ⟨d, g3⟩ := (h.move (i + k)).free a b h0 hab h1 g1
      have g4 : ∀ x ∈ Ioo a b, u (i + k + 1) x = u (i + k) x + d := fun x hx => by
        rw [h.next, g3 x hx]
      rw [show i + 1 + k = i + k + 1 by ring]
      exact ⟨(h.mild _).free (h.mild _) g1 g4, c + d, fun x hx => by
        rw [g4 x hx, g2 x hx, add_assoc]⟩
  set z := (a + b) / 2
  have hz : z ∈ Ioo a b := ⟨by simp only [z]; linarith, by simp only [z]; linarith⟩
  have l (x : ℝ) := (h.lim x).comp (tendsto_add_atTop_nat k)
  refine ⟨top φ z - u k z, fun x hx => ?_⟩
  have g : Tendsto (fun i => u (i + k) x - u (i + k) z) atTop (𝓝 (top φ x - top φ z)) :=
    (l x).sub (l z)
  have := tendsto_nhds_unique g (tendsto_const_nhds.congr fun i => by
    obtain ⟨c, hc⟩ := (key i).2
    exact (show u k x - u k z = _ by rw [hc x hx, hc z hz]; ring))
  linarith

/-- **The limit is a tilted copy of each stage.** -/
theorem tilted (k : ℕ) : Tilted (dens (u k)) (r k) (dens (top φ)) := by
  have r0 := (h.state k).pos
  refine ⟨h.mild_top.density, isDomain_dens _, fun x hx => ?_, fun a b h0 hab h1 hf => ?_,
    fun S hS => ?_⟩
  · rw [dens_eq hx, dens_eq hx, add_sub_add_left_eq_sub]
    linarith [h.near_radius k x]
  · obtain ⟨c, hc⟩ := h.frozen h0 hab h1 hf
    refine ⟨c, fun x hx => ?_⟩
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hx.1.le, hx.2.le.trans h1⟩
    rw [dens_eq hx', dens_eq hx', hc x hx, add_assoc]
  · obtain ⟨δ, d0, d1, ht⟩ := (h.move k).tilt
    obtain ⟨κ, hκ⟩ := ht S hS
    obtain ⟨g1, c, hc⟩ := (h.mild k).flat_const hS
    refine ⟨1 + c + κ, δ, d0, fun x hx => ?_⟩
    rw [dens_eq (Ioo_subset_Icc_self (g1 hx))]
    have e : 1 + top φ x - (1 + c + κ + δ * x) =
        (top φ x - u (k + 1) x) + (φ k x - (κ + δ * x)) := by rw [h.next, hc x hx]; ring
    rw [e]
    have g2 := h.near_radius (k + 1) x
    have : 0 < r k * δ := by positivity
    exact (abs_add_le _ _).trans (by linarith [hκ x hx])

/-- **The limit is constant on no interval.** -/
theorem moves (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) : ¬ ∀ x ∈ Ioo a b, dens (top φ) x = c := by
  intro hc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (b - a) / 3 by linarith)
  have short : ∀ S, IsFlat (dens (u (k + 1))) S → ∀ x ∈ S, ∀ y ∈ S, y - x ≤ 1 / ((k : ℝ) + 1) := by
    have := (h.move k).short
    rwa [show (fun x => u k x + φ k x) = u (k + 1) from funext fun x => (h.next k x).symm] at this
  set p := a + (b - a) / 3 with hp
  set q := b - (b - a) / 3 with hq
  have hpq : p < q := by linarith
  have p0 : 0 ≤ p := by linarith
  have q1 : q ≤ 1 := by linarith
  by_cases hf : Free (u (k + 1)) p q
  · obtain ⟨d, hd⟩ := h.frozen p0 hpq q1 hf
    refine (hf _ ((h.mild _).flat_of_const p0 hpq q1 (c := c - 1 - d) fun x hx => ?_)).ne_of_mem
      (a := (p + q) / 2) (b := (p + q) / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ rfl
    have g1 := hc x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [dens_eq ⟨p0.trans hx.1.le, hx.2.le.trans q1⟩, hd x hx] at g1
    linarith
  · unfold Free at hf
    push Not at hf
    obtain ⟨S, hS, hd⟩ := hf
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
    obtain ⟨S', hS', hsub, x, hx, y, hy, hlong⟩ := (h.state (k + 1)).long S hS
    have inn {t : ℝ} (ht : t ∈ S') : t ∈ Ioo a b := by
      have g1 := short S' hS' z (hsub hz) t ht
      have g2 := short S' hS' t ht z (hsub hz)
      exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
    obtain ⟨κ, δ, d0, hκ⟩ := (h.tilted (k + 1)).flat S' hS'
    have g1 := abs_le.1 (hκ x hx)
    have g2 := abs_le.1 (hκ y hy)
    rw [hc x (inn hx)] at g1
    rw [hc y (inn hy)] at g2
    nlinarith [g1.1, g1.2, g2.1, g2.2]

/-- The slope of the limit is that of each stage, up to a small set. -/
theorem slope (k : ℕ) : volume.real {x ∈ Ioo (0 : ℝ) 1 | deriv (top φ) x ≠ deriv (u k) x} ≤
    η * (1 / 2) ^ (k + 2) := by
  have hd (i : ℕ) (x : ℝ) : HasDerivAt (φ i) (deriv (φ i) x) x :=
    ((h.move i).smooth.differentiable (by simp) x).hasDerivAt
  have h1 : {x ∈ Ioo (0 : ℝ) 1 | deriv (top φ) x ≠ deriv (u k) x} ⊆
      ⋃ i, active (φ (i + k)) := by
    intro x hx
    by_contra h2
    have h3 (i : ℕ) : deriv (φ (i + k)) x = 0 := by_contra fun h4 =>
      h2 (mem_iUnion.2 ⟨i, hx.1, h4⟩)
    refine hx.2 ?_
    have h4 := hasDerivAt_tsum (sums η k).summable (fun i y => hd (i + k) y)
      (fun i y => h.bound' (i + k) y) ((summable_nat_add_iff k).2 (h.summable x)) x
    simp only [h3, tsum_zero] at h4
    have h5 : top φ = fun y => u k y + ∑' i, φ (i + k) y := funext fun y => by
      rw [← h.tail]; ring
    have h6 := ((h.state k).smooth.differentiable (by simp) x).hasDerivAt.fun_add h4
    rw [add_zero, ← h5] at h6
    exact h6.deriv
  have fin : volume (⋃ i, active (φ (i + k))) ≠ ⊤ :=
    ((measure_mono (iUnion_subset fun i => sep_subset _ _ :
      (⋃ i, active (φ (i + k))) ⊆ Ioo 0 1)).trans_lt (by simp)).ne
  refine (measureReal_mono h1 fin).trans (CantorBins.union_small (c := fun i => η * (1 / 2) ^ (i + k + 3))
    (fun i x hx => Ioo_subset_Icc_self hx.1) (fun i => (h.move _).act) fun n => ?_)
  have h2 := sums η (k + 2)
  simp only [show ∀ i, i + (k + 2) + 1 = i + k + 3 by intro i; ring] at h2
  exact sum_le_hasSum _ (fun i _ => mul_nonneg h.pos.le (by positivity)) h2

end Chain

end TwoNormal

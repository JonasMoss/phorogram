module

public import TwoNormal.TowerLimit
public import TwoNormal.TowerBump
public import CantorBins.SmoothLimit
import Mathlib.Tactic

/-!
# The tower

The moves with an even number have no harmless change, and those with an odd number have the bumps.
The limit is close to a stage of each kind infinitely often. So it has two normal limits (`tower`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins
open CantorBins (mixedVar NormalAlong)
open CantorBins.Bumps (dens dens_eq dens_zero)

variable {η : ℝ} {w : ℕ → ℝ → ℝ≥0} {u φ : ℕ → ℝ → ℝ} {r : ℕ → ℝ}

/-- The constant density. -/
theorem state_zero (η : ℝ) : ∃ r, State η 0 (fun _ => 0) r := by
  have h : Mild fun _ => 0 := ⟨contDiff_const, by simp, fun _ => by simp⟩
  have hs : Shape (dens fun _ => 0) := h.shape (Z := {0, 1}) (by simp) (by simp)
    fun a b _ _ _ _ => .inl ⟨0, fun _ _ => rfl⟩
  obtain ⟨r, r0, hr⟩ := h.exists_long hs
  exact ⟨r, contDiff_const, by simp, fun _ => by simp, hs, r0, hr⟩

/-- **The moves one after the other.** -/
theorem exists_moves (η0 : 0 < η) (η1 : η ≤ 1 / 2) (hw : ∀ k, ∃ β N, Harmless β ∧ Req β N (w k) ∧
    Tendsto N atTop atTop) : ∃ u φ r, Chain η w u φ r := by
  let P : ℕ → (ℝ → ℝ) × ℝ → Prop := fun k s => State η k s.1 s.2 ∧ (k = 0 → ∀ x, s.1 x = 0)
  let R : ℕ → (ℝ → ℝ) × ℝ → (ℝ → ℝ) × ℝ → Prop := fun k s s' =>
    Move η (w k) k s.1 s.2 (fun x => s'.1 x - s.1 x) s'.2
  obtain ⟨r₀, hr⟩ := state_zero η
  obtain ⟨s, hs⟩ := CantorBins.Bumps.exists_chain (P := P) (R := R)
    ⟨(fun _ => 0, r₀), hr, fun _ _ => rfl⟩ (by
      rintro k ⟨U, r⟩ ⟨h1, -⟩
      obtain ⟨β, N, b1, b2, b3⟩ := hw k
      obtain ⟨φ, r', h2, h3⟩ := exists_move b1 b2 b3 η0 η1 h1
      refine ⟨(fun x => U x + φ x, r'), ⟨h3, by simp⟩, ?_⟩
      simpa only [R, add_sub_cancel_left] using h2)
  exact ⟨fun k => (s k).1, fun k x => (s (k + 1)).1 x - (s k).1 x, fun k => (s k).2, η0, η1,
    (hs 0).1.2 rfl, fun k x => by ring, fun k => (hs k).1.1, fun k => (hs k).2⟩

namespace Chain
variable (h : Chain η w u φ r)
include h

/-- The slope masses of the stages converge. -/
theorem slope_close (k : ℕ) {V : ℝ → ℝ} (hV : Mild V)
    (h1 : ∀ x, |u k x + φ k x - V x| ≤ (1 / 2) ^ k)
    (h2 : volume.real (active fun x => u k x + φ k x - V x) ≤ η * (1 / 2) ^ (k + 3)) :
    dist (slopeMass (dens V)) (slopeMass (dens (top φ))) ≤ 4 * (1 / 2) ^ k := by
  have e : (fun x => u k x + φ k x) = u (k + 1) := funext fun x => (h.next k x).symm
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hη := h.half
  have hη0 := h.pos
  have c1 (x : ℝ) : |top φ x - V x| ≤ 2 * (1 / 2) ^ k := by
    have a1 := h.near (k + 1) x
    have a2 := h1 x
    rw [← h.next] at a2
    have a3 := abs_sub_le (top φ x) (u (k + 1) x) (V x)
    rw [pow_succ] at a1
    nlinarith
  have fin {S : Set ℝ} (hS : S ⊆ Ioo 0 1) : volume S ≠ ⊤ :=
    ((measure_mono hS).trans_lt (by simp : volume (Ioo (0 : ℝ) 1) < ⊤)).ne
  have c2 : volume.real {x ∈ Ioo (0 : ℝ) 1 | deriv (top φ) x ≠ deriv V x} ≤ (1 / 2) ^ k := by
    have a1 : {x ∈ Ioo (0 : ℝ) 1 | deriv (top φ) x ≠ deriv V x} ⊆
        {x ∈ Ioo (0 : ℝ) 1 | deriv (top φ) x ≠ deriv (u (k + 1)) x} ∪
          active fun x => u k x + φ k x - V x := by
      intro x hx
      by_cases a2 : deriv (top φ) x = deriv (u (k + 1)) x
      · refine .inr ⟨hx.1, fun a3 => hx.2 ?_⟩
        have a4 : (fun x => u k x + φ k x - V x) = fun x => u (k + 1) x - V x :=
          funext fun x => by rw [h.next]
        rw [a4, deriv_fun_sub ((h.state _).smooth.differentiable (by simp) x)
          (hV.smooth.differentiable (by simp) x)] at a3
        rw [a2]; linarith
      · exact .inl ⟨hx.1, a2⟩
    refine (measureReal_mono a1 (fin (union_subset (sep_subset _ _) (sep_subset _ _)))).trans
      ((measureReal_union_le _ _).trans ((add_le_add (h.slope (k + 1)) h2).trans ?_))
    rw [show k + 1 + 2 = k + 3 by ring, pow_add]; nlinarith
  have d1 := h.mild_top.slopeMass_close hV c1
  have d2 := hV.slopeMass_close h.mild_top fun x => (abs_sub_comm _ _).trans_le (c1 x)
  simp only [ne_comm (a := deriv V _)] at d2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- **The limit along the moves of one kind.** -/
theorem along {e : ℕ → ℕ} (he : StrictMono e) {v : ℝ → ℝ≥0} (hv : Continuous v)
    (hw : ∀ i, w (e i) = v) : ∃ M : ℕ → ℕ, StrictMono M ∧
      NormalAlong M (v (slopeMass (dens (top φ)))) (dens (top φ)) ∧
      Tendsto (fun j => gapSq (dens (top φ)) (M j) / M j) atTop (𝓝 0) := by
  choose V n hV hn h1 h2 h3 using fun k => (h.move k).good
  have good (k : ℕ) : Good (1 / ((k : ℝ) + 1)) (w k (slopeMass (dens (V k)))) (dens (top φ))
      (n k) := by
    refine h3 k _ ?_
    rw [show (fun x => u k x + φ k x) = u (k + 1) from funext fun x => (h.next k x).symm]
    exact h.tilted (k + 1)
  obtain ⟨ψ, g1, g2⟩ := strictMono_subseq_of_tendsto_atTop
    (tendsto_atTop_mono (fun i => (he.le_apply (x := i)).trans (hn (e i))) tendsto_id)
  have hk : Tendsto (fun j => e (ψ j)) atTop atTop := (he.comp g1).tendsto_atTop
  have e0 (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have e1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have lim : Tendsto (fun k => slopeMass (dens (V k))) atTop
      (𝓝 (slopeMass (dens (top φ)))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => h.slope_close k (hV k) (h1 k) (h2 k))
      (pow_zero_lim 4)
  refine ⟨_, g2, CantorBins.Stair.normalAlong_of_stage h.mild_top.density (isDomain_dens _)
    (fun j => e0 (e (ψ j))) e1 (((hv.tendsto _).comp lim).comp hk) fun j => ?_, ?_⟩
  · have := (good (e (ψ j))).1
    rwa [hw] at this
  · refine squeeze_zero (fun j => ?_) (fun j => ?_) e1
    · exact div_nonneg (integral_nonneg fun X => sq_nonneg _) (Nat.cast_nonneg _)
    · exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (e0 _).le (good (e (ψ j))).2

end Chain

theorem continuous_mixedWith (s : ℝ) : Continuous (mixedWith s) := by unfold mixedWith; fun_prop

/-- **The tower.** -/
theorem tower : Tower := by
  intro N s hN _ hB h1 h2 η η0 η1
  classical
  let w : ℕ → ℝ → ℝ≥0 := fun k => if Even k then mixedVar else mixedWith s
  obtain ⟨u, φ, r, h⟩ := exists_moves (w := w) η0 η1.le fun k => by
    by_cases hk : Even k
    · exact ⟨_, id, harmless_zero, by simpa only [w, hk, ite_true] using req_zero h1, tendsto_id⟩
    · exact ⟨_, N, harmless_bump hB hN, by simpa only [w, hk, ite_false] using req_bump h2,
        hN.tendsto_atTop⟩
  obtain ⟨M, a1, a2, a3⟩ := h.along (e := fun i => 2 * i) (fun i j hij => by
    simp only; omega) CantorBins.Stair.continuous_mixedVar fun i => by simp [w]
  obtain ⟨M', b1, b2, b3⟩ := h.along (e := fun i => 2 * i + 1) (fun i j hij => by
    simp only; omega) (continuous_mixedWith s) fun i => by simp [w]
  refine ⟨dens (top φ), ⟨h.mild_top.density, isDomain_dens _, fun x hx => ?_⟩, ?_, ?_,
    fun a b c h0 hab h1 => h.moves h0 hab h1, M, M', a1, b1, a2, b2, ?_⟩
  · rw [dens_eq hx, add_sub_cancel_left]; exact h.size x
  · exact (contDiff_const.add h.smooth).contDiffOn.congr fun x hx => dens_eq hx
  · have c1 := h.mild_top.slopeMass_le
    have c2 := h.slope 0
    have c3 (x : ℝ) : deriv (u 0) x = 0 := by
      rw [show u 0 = fun _ => 0 from funext h.zero, deriv_const]
    simp only [c3] at c2
    have c4 : volume.real (active (top φ)) ≤ η * (1 / 2) ^ (0 + 2) := c2
    norm_num at c4
    linarith
  · rintro L (rfl | rfl)
    exacts [a3, b3]

end TwoNormal

module

public import TameBins.CriticalShape
import Mathlib.Tactic

/-!
# A heavy end

At index 3/2 all live ends have a limit of at least 3/2 (`three_halves_le`). If `rate f` is not
integrable, then it is not integrable on the arm of some end with limit 3/2 (`exists_heavy`). At the
other live ends the rate is integrable by a moment near the end only (`rate_light`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

namespace CritRange
open CritShape

variable {f : ℝ → ℝ} {e : End} {l : Filter ℝ} {L : EReal} {a r C : ℝ}

theorem three_halves_le (hf : Shape f) (hidx : index f = 3 / 2) (h : Live f e)
    (hL : HasLim f e L) : ((3 / 2 : ℝ) : EReal) ≤ L := by
  by_contra! h1
  obtain ⟨r, h2, h3⟩ := EReal.lt_iff_exists_real_btwn.1 h1
  have h4 := index_le hf h hL h2
  have h5 : r < 3 / 2 := by exact_mod_cast h3
  have h6 : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [hidx, h6] at h4
  exact absurd h4 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h5))

/-- The rate near a live end with a limit greater than 3/2. -/
theorem rate_light (hf : Shape f) (h : Live f e) (hL : HasLim f e L)
    (hr : ((3 / 2 : ℝ) : EReal) < L) (hl : IsEnd l fun x => |x - e.z|)
    (harm : ∀ a, e.arm a ∈ l) : IntegrableAtFilter (TameBins.rate f) l := by
  obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hr
  have h1 : 3 / 2 < r := by exact_mod_cast h1
  obtain ⟨C, hC, h3⟩ := exists_bound h hL h2
  obtain ⟨-, a, ha, hn, hs⟩ := id h
  obtain ⟨b, h4, hb⟩ := (h3.and (eventually_ge_atTop a)).exists
  have hb0 : 0 < b := by linarith
  set q := r / 2 - 1 / 4 with hq
  refine hl.rate_of_falls (q := q) (by linarith) hf.density.meas ?_ ?_ ⟨e.arm b, harm b, ?_⟩
  · filter_upwards [harm a] with x hx
    exact ⟨(hn.pos x hx).le, hn.differentiableAt (e.isOpen_arm a) hx⟩
  · filter_upwards [harm a] with x hx
    have h5 := (e.mem_arm.1 hx).1
    have h6 : (fun y => |y - e.z|) =ᶠ[𝓝 x] fun y => e.σ * (y - e.z) := by
      have h7 : ∀ᶠ y in 𝓝 x, 0 < e.σ * (y - e.z) :=
        (by fun_prop : ContinuousAt (fun y => e.σ * (y - e.z)) x).eventually_const_lt h5
      filter_upwards [h7] with y hy
      rw [← abs_of_pos hy, abs_mul, e.abs_dir, one_mul]
    have h8 : HasDerivAt (fun y => e.σ * (y - e.z)) e.σ x := by
      simpa using ((hasDerivAt_id x).sub_const e.z).const_mul e.σ
    rw [h6.deriv_eq, h8.deriv]
    exact (hs x hx).le
  · rw [End.arm, e.integrableOn_slice measurableSet_Ioi]
    refine ((integrableOn_Ioi_rpow_of_lt (a := q - r) (by linarith) hb0).const_mul C).mono' ?_ ?_
    · have h5 : Measurable fun x => |Real.log (|x - e.z|)| ^ q * f x := by
        have := hf.density.meas; fun_prop
      have h6 : Measurable fun u => Real.exp (e.ρ * u) := by fun_prop
      exact (h6.mul (h5.comp e.continuous_pt.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hb0.trans hu
      have h5 : e.psi (fun x => |Real.log (|x - e.z|)| ^ q * f x) u = u ^ q * e.psi f u := by
        simp only [End.psi, e.dist_pt, Real.log_exp, abs_mul, e.abs_rho, one_mul, abs_of_pos hu0]
        ring
      have h6 := psi_nonneg hf.density e u
      rw [h5, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (h4 u (le_of_lt hu)) (by positivity)).trans (le_of_eq ?_)
      rw [sub_eq_add_neg, Real.rpow_add hu0]; ring

/-- The rate near any end, if it is integrable at the live ends with limit 3/2. -/
theorem rate_at (hf : Shape f) (hlog : LogShape f) (hidx : index f = 3 / 2)
    (hno : ∀ e, Live f e → HasLim f e ((3 / 2 : ℝ) : EReal) →
      ∃ a, IntegrableOn (TameBins.rate f) (e.arm a))
    (he : e.ρ = 1 ∨ e.z ∈ poles f) (hl : IsEnd l fun x => |x - e.z|) (harm : ∀ a, e.arm a ∈ l)
    (hz : e.ρ = -1 → l = 𝓝[>] e.z ∨ l = 𝓝[<] e.z) : IntegrableAtFilter (TameBins.rate f) l := by
  have hD : IsDomain f univ := ⟨isClosed_univ, ordConnected_univ, fun x hx => (hx trivial).elim⟩
  rcases dead_or_falls hf hD e with ⟨a, ⟨C, -, hC, -⟩, h0⟩ | h
  · rcases e.rho with h1 | h1
    · refine ⟨e.arm a, harm a, (integrableOn_zero : IntegrableOn (fun _ => (0 : ℝ)) _ _).congr_fun (fun x hx => ?_)
        (e.isOpen_arm a).measurableSet⟩
      exact (Exhaust.rate_eq_zero (.inl (h0 h1 x hx))).symm
    · exact rate_at_bounded hf (hz h1) (eventually_of_mem (harm a) hC)
  · have hlive : Live f e := ⟨he, h⟩
    obtain ⟨L, hL⟩ := exists_drop_lim hlog e
    rcases (three_halves_le hf hidx hlive hL).eq_or_lt with h1 | h1
    · obtain ⟨a, h2⟩ := hno e hlive (by rw [h1]; exact hL)
      exact ⟨_, harm a, h2⟩
    · exact rate_light hf hlive hL h1 hl harm

/-- **Lemma 1.** Some end with limit 3/2 is heavy. -/
theorem exists_heavy (hf : Shape f) (hlog : LogShape f) (hidx : index f = 3 / 2)
    (hr : ¬Integrable (TameBins.rate f)) : ∃ e, Live f e ∧ HasLim f e ((3 / 2 : ℝ) : EReal) ∧
      ∀ a, ¬IntegrableOn (TameBins.rate f) (e.arm a) := by
  by_contra! hno
  have line : ∀ (σ : ℝ) (h : σ = 1 ∨ σ = -1) (l : Filter ℝ), (l = atTop ∨ l = atBot) →
      (∀ c, ∀ᶠ x in l, c < σ * x) → IntegrableAtFilter (TameBins.rate f) l := fun σ h l h1 h2 =>
    rate_at (e := lineEnd σ h) hf hlog hidx hno (.inl rfl) (.inl ⟨h1, by simp [lineEnd]⟩)
      (fun a => by
        filter_upwards [h2 (Real.exp a)] with x hx using ((lineEnd σ h).mem_arm_top rfl).2 hx)
      fun h3 => by norm_num [lineEnd] at h3
  have side : ∀ z ∈ poles f, ∀ (σ : ℝ) (h : σ = 1 ∨ σ = -1) (l : Filter ℝ),
      (l = 𝓝[>] z ∨ l = 𝓝[<] z) → (∀ᶠ x in l, 0 < σ * (x - z)) →
        IntegrableAtFilter (TameBins.rate f) l := fun z hz σ h l h1 h2 =>
    rate_at (e := sideOf z σ h) hf hlog hidx hno (.inr hz) (.inr ⟨z, h1, rfl⟩)
      (fun a => by
        have h3 : l ≤ 𝓝 z := by rcases h1 with rfl | rfl <;> exact nhdsWithin_le_nhds
        have h4 : ∀ᶠ x in 𝓝 z, σ * (x - z) < Real.exp (-a) :=
          (by fun_prop : ContinuousAt (fun x => σ * (x - z)) z).eventually_lt_const
            (by simpa using Real.exp_pos _)
        filter_upwards [h2, h4.filter_mono h3] with x hx hx'
          using ((sideOf z σ h).mem_arm_zero rfl).2 ⟨hx, hx'⟩)
      fun _ => h1
  refine hr (rate_integrable_of_ends hf
    (line 1 (.inl rfl) _ (.inl rfl) fun c => ?_) (line (-1) (.inr rfl) _ (.inr rfl) fun c => ?_)
    fun z hz => ⟨side z hz 1 (.inl rfl) _ (.inl rfl) ?_, side z hz (-1) (.inr rfl) _ (.inr rfl) ?_⟩)
  · filter_upwards [eventually_gt_atTop c] with x hx; linarith
  · filter_upwards [eventually_lt_atBot (-c)] with x hx; linarith
  · filter_upwards [self_mem_nhdsWithin] with x (hx : z < x); linarith
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < z); linarith

end CritRange
end TameBins.Profile.Tails

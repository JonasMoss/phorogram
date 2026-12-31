import RandomCuts.CalmStep
import RandomCuts.CalmMean
import RandomCuts.CalmWindow
import RandomCuts.Main
import Mathlib.Tactic

/-! # Greedy splitting with known slope costs at most a constant per length, for all M

Part (b) of the theorem in oracle/notes/why-cart-fails.md. For a fixed path W the mean over the candidates is
bounded by induction on the number of rounds (`rounds`). The bound is the noise of the bin, 1/12 per length, a
share (3/4)^d of the bias, and a multiple of the charges `upTo` of `CalmWindow`. In each round the noise at one
cut is paid from the charges that the round uses up. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
variable {m : ℕ} {a c l : ℝ} {W : Path}

/-- One number for all M. -/
def rateC : ℝ := 48*thinC.toReal

theorem rateC_nonneg : 0 ≤ rateC := by unfold rateC; positivity

/-- The bound for d rounds, without the charges. -/
def plain (W : Path) (e a c : ℝ) : ℝ := (W c - W a)^2/(c-a) + (c-a)/12 + e*((c-a)^3/12)

theorem plain_nonneg {e : ℝ} (he : 0 ≤ e) (h : a < c) : 0 ≤ plain W e a c := by
  have := sub_pos.2 h; unfold plain; positivity

/-- Cuts never raise the cost. -/
theorem greedy_first {M : ℕ} {w : ℝ → ℝ} {V : Tree (Fin M → ℝ)} (d : ℕ) : greedy w d V a c ≤ cost w a c := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (greedy_succ d V a c).trans ih

/-- The largest movement on a bin is attained. -/
theorem largest (W : Path) (h : a < c) : ∃ O, (∃ u ∈ Icc a c, ∃ v ∈ Icc a c, O = |W u - W v|) ∧
    ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, |W s - W t| ≤ O := by
  have k : IsCompact (Icc a c ×ˢ Icc a c) := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous fun p : ℝ × ℝ => |W p.1 - W p.2| := by fun_prop
  obtain ⟨p, hp, m⟩ := k.exists_isMaxOn ⟨(a,a), ⟨le_rfl, h.le⟩, ⟨le_rfl, h.le⟩⟩ hc.continuousOn
  exact ⟨_, ⟨p.1, hp.1, p.2, hp.2, rfl⟩, fun s hs t ht => m (show (s,t) ∈ _ from ⟨hs, ht⟩)⟩

/-- **The mean over the candidates, for a fixed path.** -/
theorem rounds (W : Path) (d : ℕ) : ∀ {a c : ℝ}, 0 ≤ a → a < c →
    ∫⁻ V : Tree (Fin (m+3) → ℝ), ENNReal.ofReal (greedy W d V a c) ∂cutLaw (m+3) ≤
      ENNReal.ofReal (plain W ((3/4)^d) a c) + ENNReal.ofReal rateC * upTo W a c (c-a) := by
  have sf : SFinite (cutLaw (m+3)) := inferInstance
  induction d with
  | zero =>
    intro a c _ h
    have := sub_pos.2 h
    simp only [greedy, lintegral_const, measure_univ, mul_one]
    refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    unfold cost plain; rw [pow_zero, one_mul]; linarith
  | succ d ih =>
    intro a c ha h
    have r0 := sub_pos.2 h
    have θ0 : (0:ℝ) ≤ (3/4)^d := by positivity
    have good : ∀ᵐ V ∂cutLaw (m+3), Inside V := inside_ae
    rcases le_or_gt (c-a) 1 with hr | hr
    · -- short bins: the bias is small
      refine le_add_right ((lintegral_mono_ae (good.mono fun V hV => ENNReal.ofReal_le_ofReal ?_)).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one]))
      have h1 : greedy W (d+1) V a c ≤ cost W a c :=
        greedy_first (d+1)
      have h2 : (c-a)^3 ≤ c-a := by nlinarith [mul_pos r0 r0, mul_nonneg r0.le (sub_nonneg.2 hr)]
      have h3 : 0 ≤ (3/4:ℝ)^(d+1)*((c-a)^3/12) := by positivity
      unfold cost at h1; unfold plain; linarith
    obtain ⟨O, hO1, hO2⟩ := largest W h
    set D := O^2/(c-a)
    have D0 : 0 ≤ D := by positivity
    set ν : Measure (Fin (m+3) → ℝ) := Measure.pi fun _ => uniform
    have mb {d : ℕ} {a c : ℝ} : Measurable fun V : Tree (Fin (m+3) → ℝ) => ENNReal.ofReal (greedy W d V a c) :=
      (greedy_meas d (W := fun _ => W) measurable_const measurable_id measurable_const measurable_const).ennreal_ofReal
    have e : ∫⁻ V, ENNReal.ofReal (greedy W (d+1) V a c) ∂cutLaw (m+3) =
        ∫⁻ U, ∫⁻ q : Tree (Fin (m+3) → ℝ) × Tree (Fin (m+3) → ℝ), ENNReal.ofReal (greedy W (d+1) (join (U, q)) a c)
          ∂(cutLaw (m+3)).prod (cutLaw (m+3)) ∂ν := by
      rw [cutLaw, ← (split ν).lintegral_comp mb]
      exact lintegral_prod _ (mb.comp join_meas).aemeasurable
    -- the charge that a round uses up, for the first candidate
    let s (U : Fin (m+3) → ℝ) : ℝ := U 0*(1-U 0)
    let A : ℝ := (W c - W a)^2/(c-a) + (c-a)/12
    let B : ℝ := (3/4)^d*((c-a)^3/12)
    have A0 : 0 ≤ A := by positivity
    have B0 : 0 ≤ B := by positivity
    have inner : ∀ᵐ U ∂ν, ∫⁻ q : Tree (Fin (m+3) → ℝ) × Tree (Fin (m+3) → ℝ),
        ENNReal.ofReal (greedy W (d+1) (join (U, q)) a c) ∂(cutLaw (m+3)).prod (cutLaw (m+3)) +
          ENNReal.ofReal (rateC*D/8*s U) ≤
        ENNReal.ofReal (A + B*(1-3/2*s U)) + ENNReal.ofReal rateC * upTo W a c (c-a) + ENNReal.ofReal D * thins U := by
      filter_upwards [root_ae] with U hU
      obtain ⟨j, hj⟩ := Finite.exists_max fun i => U i*(1-U i)
      set β := U j*(1-U j)
      obtain ⟨β0, β1⟩ := frac_pos (hU j)
      have sβ : s U ≤ β := hj 0
      have s0 : 0 < s U := (frac_pos (hU 0)).1
      have th : ENNReal.ofReal (D/β^2) ≤ ENNReal.ofReal D * thins U := by
        rw [div_eq_mul_one_div, ENNReal.ofReal_mul D0]
        exact mul_le_mul_right (thins_le β0 hU hj) _
      have drop := upTo_drop (W := W) ha hr.le β0 β1 hO1
      have drop' : ENNReal.ofReal (rateC*D/8*s U) + ENNReal.ofReal rateC * upTo W a c ((1-β/2)*(c-a)) ≤
          ENNReal.ofReal rateC * upTo W a c (c-a) := by
        refine le_trans ?_ (mul_le_mul_right drop _)
        rw [mul_add, ← ENNReal.ofReal_mul rateC_nonneg]
        refine add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _
        have := mul_le_mul_of_nonneg_left sβ (show 0 ≤ rateC*D/8 by have := rateC_nonneg; positivity)
        calc _ ≤ rateC*D/8*β := this
          _ = _ := by ring
      -- a bin that is kept, or whose bias is small
      have stop (hb : (c-a)^3/12 ≤ D/β^2) (hle : ∀ᵐ q ∂(cutLaw (m+3)).prod (cutLaw (m+3)), greedy W (d+1) (join (U, q)) a c ≤ cost W a c) :
          ∫⁻ q : Tree (Fin (m+3) → ℝ) × Tree (Fin (m+3) → ℝ),
            ENNReal.ofReal (greedy W (d+1) (join (U, q)) a c) ∂(cutLaw (m+3)).prod (cutLaw (m+3)) +
              ENNReal.ofReal (rateC*D/8*s U) ≤
            ENNReal.ofReal (A + B*(1-3/2*s U)) + ENNReal.ofReal rateC * upTo W a c (c-a) + ENNReal.ofReal D * thins U := by
        have h1 : ∫⁻ q : Tree (Fin (m+3) → ℝ) × Tree (Fin (m+3) → ℝ),
            ENNReal.ofReal (greedy W (d+1) (join (U, q)) a c) ∂(cutLaw (m+3)).prod (cutLaw (m+3)) ≤
              ENNReal.ofReal (A + B*(1-3/2*s U)) + ENNReal.ofReal (D/β^2) := by
          have B1 : 0 ≤ B*(1-3/2*s U) := mul_nonneg B0 (by linarith)
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine (lintegral_mono_ae (hle.mono fun q hq => ENNReal.ofReal_le_ofReal (hq.trans ?_))).trans_eq
            (by rw [lintegral_const, measure_univ, mul_one])
          change (c-a)^3/12 + (W c - W a)^2/(c-a) ≤ (W c - W a)^2/(c-a) + (c-a)/12 + _ + _
          linarith
        calc _ ≤ (ENNReal.ofReal (A + B*(1-3/2*s U)) + ENNReal.ofReal D * thins U) + ENNReal.ofReal rateC * upTo W a c (c-a) :=
              add_le_add (h1.trans (add_le_add_right th _)) (le_self_add.trans drop')
          _ = _ := by ring
      have le0 (q : Tree (Fin (m+3) → ℝ) × Tree (Fin (m+3) → ℝ)) : greedy W (d+1) (join (U, q)) a c ≤ cost W a c :=
        greedy_first (d+1)
      obtain ⟨c1, c2⟩ := calm_step h hO2 hU hj
      rcases atBest_cases (Best W a c U) with ⟨i, hi, ei⟩ | ⟨hn, _⟩
      swap
      · exact stop (c1 hn) (ae_of_all _ le0)
      rcases c2 i hi with hb | ⟨hp, hV⟩
      · exact stop hb (ae_of_all _ le0)
      -- a real cut
      have hu := place_mem h (hU i)
      set u := place a c (U i)
      have u1 := sub_pos.2 hu.1
      have u2 := sub_pos.2 hu.2
      have q0 := sub_pos.2 (hU i).2
      have l1 : u-a = U i*(c-a) := by simp only [u, place]; ring
      have l2 : c-u = (1-U i)*(c-a) := by simp only [u, place]; ring
      have p1 : U i ≤ 1-β/2 := by nlinarith [mul_pos (hU i).1 (hU i).1, (hU i).1]
      have p2 : 1-U i ≤ 1-β/2 := by nlinarith [(hU i).1, (hU i).2, mul_pos (hU i).1 (hU i).1]
      have h1 (q : Tree (Fin (m+3) → ℝ) × Tree (Fin (m+3) → ℝ)) : ENNReal.ofReal (greedy W (d+1) (join (U, q)) a c) ≤
          ENNReal.ofReal (greedy W d q.1 a u) + ENNReal.ofReal (greedy W d q.2 u c) := by
        rw [greedy, join_root, ei, join_false, join_true]; exact ENNReal.ofReal_add_le
      have s1 := (measurePreserving_fst (μ := cutLaw (m+3)) (ν := cutLaw (m+3))).lintegral_comp (mb (d := d) (a := a) (c := u))
      have s2 := (measurePreserving_snd (μ := cutLaw (m+3)) (ν := cutLaw (m+3))).lintegral_comp (mb (d := d) (a := u) (c := c))
      have h2 : ∫⁻ q : Tree (Fin (m+3) → ℝ) × Tree (Fin (m+3) → ℝ),
          ENNReal.ofReal (greedy W (d+1) (join (U, q)) a c) ∂(cutLaw (m+3)).prod (cutLaw (m+3)) ≤
          (ENNReal.ofReal (plain W ((3/4)^d) a u) + ENNReal.ofReal (plain W ((3/4)^d) u c)) +
            ENNReal.ofReal rateC * upTo W a c ((1-β/2)*(c-a)) := by
        refine (lintegral_mono h1).trans ((le_of_eq (lintegral_add_left (mb.comp measurable_fst) _)).trans
          ((le_of_eq (congrArg₂ (· + ·) s1 s2)).trans ((add_le_add (ih ha hu.1) (ih (ha.trans hu.1.le) hu.2)).trans ?_)))
        have m1 := upTo_mono (W := W) (a := a) (c := u) (show u-a ≤ (1-β/2)*(c-a) by rw [l1]; gcongr)
        have m2 := upTo_mono (W := W) (a := u) (c := c) (show c-u ≤ (1-β/2)*(c-a) by rw [l2]; gcongr)
        calc _ = (ENNReal.ofReal (plain W ((3/4)^d) a u) + ENNReal.ofReal (plain W ((3/4)^d) u c)) +
              ENNReal.ofReal rateC * (upTo W a u (u-a) + upTo W u c (c-u)) := by ring
          _ ≤ _ := by rw [← upTo_split hu.1.le hu.2.le]; gcongr
      have h3 : ENNReal.ofReal (plain W ((3/4)^d) a u) + ENNReal.ofReal (plain W ((3/4)^d) u c) ≤
          ENNReal.ofReal (A + B*(1-3/2*s U)) + ENNReal.ofReal (D/β^2) := by
        have B1 : 0 ≤ B*(1-3/2*s U) := mul_nonneg B0 (by linarith)
        rw [← ENNReal.ofReal_add (plain_nonneg θ0 hu.1) (plain_nonneg θ0 hu.2), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have n1 : (W u - W a)^2/(u-a) + (W c - W u)^2/(c-u) = (W c - W a)^2/(c-a) + bump W a c u := by unfold bump; ring
        have n2 : bump W a c u ≤ D/β^2 := by
          refine hV.trans ?_
          rw [div_le_div_iff₀ β0 (by positivity)]
          have : β^2 ≤ β := by nlinarith
          exact mul_le_mul_of_nonneg_left this D0
        have n3 : (u-a)^3 + (c-u)^3 = (c-a)^3*(1-3*(U i*(1-U i))) := by rw [l1, l2]; ring
        have n4 : (3/4:ℝ)^d*((u-a)^3/12) + (3/4)^d*((c-u)^3/12) ≤ B*(1-3/2*s U) := by
          calc _ = (3/4:ℝ)^d*(((u-a)^3 + (c-u)^3)/12) := by ring
            _ = B*(1-3*(U i*(1-U i))) := by rw [n3]; simp only [B]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) B0
        unfold plain; simp only [A]; linarith
      calc _ ≤ ((ENNReal.ofReal (A + B*(1-3/2*s U)) + ENNReal.ofReal D * thins U) +
              ENNReal.ofReal rateC * upTo W a c ((1-β/2)*(c-a))) + ENNReal.ofReal (rateC*D/8*s U) := by
            exact add_le_add_left (h2.trans (add_le_add_left (h3.trans (add_le_add_right th _)) _)) _
        _ = (ENNReal.ofReal (A + B*(1-3/2*s U)) + ENNReal.ofReal D * thins U) +
              (ENNReal.ofReal (rateC*D/8*s U) + ENNReal.ofReal rateC * upTo W a c ((1-β/2)*(c-a))) := by ring
        _ ≤ (ENNReal.ofReal (A + B*(1-3/2*s U)) + ENNReal.ofReal D * thins U) +
              ENNReal.ofReal rateC * upTo W a c (c-a) := add_le_add_right drop' _
        _ = _ := by ring
    -- the mean over the candidates of this bin
    obtain ⟨si, sm⟩ := sixth (0 : Fin (m+3))
    have si : Integrable s ν := si
    have sm : ∫ U, s U ∂ν = 1/6 := sm
    have spos : ∀ᵐ U ∂ν, 0 ≤ s U ∧ s U ≤ 1/4 := root_ae.mono fun U hU => ⟨(frac_pos (hU 0)).1.le, (frac_pos (hU 0)).2⟩
    have K0 : 0 ≤ rateC*D/8 := by have := rateC_nonneg; positivity
    have g1 : ∫⁻ U, ENNReal.ofReal (rateC*D/8*s U) ∂ν = ENNReal.ofReal D * thinC := by
      rw [← ofReal_integral_eq_lintegral_ofReal (si.const_mul _) (spos.mono fun U h => mul_nonneg K0 h.1),
        integral_const_mul, sm]
      conv_rhs => rw [← ENNReal.ofReal_toReal thinC_fin.ne, ← ENNReal.ofReal_mul D0]
      congr 1; unfold rateC; ring
    have g2 : ∫⁻ U, ENNReal.ofReal (A + B*(1-3/2*s U)) ∂ν = ENNReal.ofReal (plain W ((3/4)^(d+1)) a c) := by
      have i2 : Integrable (fun U => A + B*(1-3/2*s U)) ν := (integrable_const A).add (((integrable_const 1).sub (si.const_mul (3/2))).const_mul B)
      rw [← ofReal_integral_eq_lintegral_ofReal i2 (spos.mono fun U h => add_nonneg A0 (mul_nonneg B0 (by linarith [h.2])))]
      congr 1
      have e1 : ∀ U, A + B*(1-3/2*s U) = (A+B) - B*(3/2)*s U := fun U => by ring
      simp only [e1]
      rw [integral_sub (integrable_const _) (si.const_mul _), integral_const_mul, sm, integral_const, probReal_univ, one_smul]
      simp only [A, B, plain]; rw [pow_succ]; ring
    have fin : ENNReal.ofReal D * thinC ≠ ∞ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top thinC_fin).ne
    refine (ENNReal.add_le_add_iff_right fin).1 ?_
    have ms : Measurable fun U : Fin (m+3) → ℝ => ENNReal.ofReal (rateC*D/8*s U) := by
      simp only [s]; fun_prop
    rw [e]
    nth_rewrite 1 [← g1]
    rw [← lintegral_add_right _ ms]
    refine (lintegral_mono_ae inner).trans_eq ?_
    rw [lintegral_add_right _ (thins_meas.const_mul _), lintegral_add_right _ measurable_const, g2,
      lintegral_const_mul _ thins_meas, thins_mean, lintegral_const, measure_univ, mul_one]
end OracleCount.RandomCuts

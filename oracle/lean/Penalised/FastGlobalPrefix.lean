module
public import Penalised.FastPrefixSum
import Mathlib.Tactic

/-! A single unit-interval bound for exceptional bins. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter
open scoped Classical

variable {a A d L : ℝ} {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ}

def globalFactor (a A : ℝ) := 2*√(priceL a A+1)

def GlobalPrefix (f : ℝ → ℝ) (X : Fin n → ℝ) (a A L d : ℝ) :=
  ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 →
    |centered (densLaw f) X l r| ≤ globalFactor a A * d * √d * (crossRate L*L)

theorem global_budget {P : ℝ} (hP : 1 ≤ P) (hf : Dens f g) (hn : 2 ≤ n)
    (ha : 0 < a) (hA : 0 < A) (hd : 0 < d) (hl : 0 < L) (hg : 1 ≤ log L)
    (hn' : (n:ℝ) = d^3*L)
    (h : PrefixBudget (densLaw f) X 1 (longPrice a A (2*log L)) P) :
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 →
    |centered (densLaw f) X l r| ≤ √P * globalFactor a A * d * √d * (crossRate L*L) := by
  have hP' : 0 < P := by linarith
  obtain ⟨Y,hy,hY,hb⟩ := h {(0,1)} (by simp) (by simp [Set.PairwiseDisjoint,Set.Pairwise])
  rw [Finset.sum_singleton] at hY
  let U := √P * √(priceL a A+1) * d * √d * (crossRate L*L)
  have hlog : 0 < log L := by linarith
  have h1 (t) (ht : t ∈ Icc (0:ℝ) 1) : |centered (densLaw f) X 0 t| ≤ U := by
    have hu := hb (0,1) (by simp) t ht
    change centered (densLaw f) X 0 t ^ 2 ≤
      (longPrice a A (2*log L)+Y (0,1))*mean (densLaw f) n (Ico 0 1) at hu
    rw [mass_eq hf hn le_rfl zero_le_one le_rfl,prim_sub hf.cont,hf.mass,mul_one,hn'] at hu
    have hp : 0 < priceL a A := by unfold priceL longPrice; positivity
    apply le_of_sq_le_sq _ (by unfold U crossRate; positivity)
    rw [sq_abs]
    refine hu.trans ?_
    have he : (crossRate L*L)^2 = L*log L := by
      rw [mul_pow,crossRate,sq_sqrt (by positivity)]
      field_simp
    have hh : longPrice a A (2*log L)+Y (0,1) ≤ P*(priceL a A+1)*log L := by
      have hle := mul_le_mul_of_nonneg_right hP (show 0 ≤ priceL a A*log L by unfold priceL longPrice; positivity)
      unfold priceL longPrice at *
      linarith only [hY,hle,mul_le_mul_of_nonneg_left hg hP'.le,show 0 ≤ (4*A/a+2)*log L by positivity]
    unfold U
    rw [mul_pow,he,mul_pow,mul_pow,mul_pow,sq_sqrt hP'.le,sq_sqrt (by positivity),sq_sqrt hd.le]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ d^3*L by positivity)]
  intro l r h0 hlr hr
  have he : centered (densLaw f) X l r =
      centered (densLaw f) X 0 r - centered (densLaw f) X 0 l := by
    rw [centered_eq hf (by omega) X h0 hlr hr,centered_eq hf (by omega) X le_rfl (h0.trans hlr) hr,
      centered_eq hf (by omega) X le_rfl h0 (hlr.trans hr)]
    unfold massErr
    rw [sampleMass_eq X hlr,sampleMass_eq X (h0.trans hlr),sampleMass_eq X h0]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (h1 r ⟨h0.trans hlr,hr⟩)
    (h1 l ⟨h0,hlr.trans hr⟩)).trans_eq ?_)
  unfold U globalFactor
  ring

theorem global_of_unit (hf : Dens f g) (hn : 2 ≤ n)
    (ha : 0 < a) (hA : 0 < A) (hd : 0 < d) (hl : 0 < L) (hg : 1 ≤ log L)
    (hn' : (n:ℝ) = d^3*L)
    (h : PrefixBudget (densLaw f) X 1 (longPrice a A (2*log L)) 1) :
    GlobalPrefix f X a A L d := by
  simpa [GlobalPrefix] using global_budget (P := 1) le_rfl hf hn ha hA hd hl hg hn' h

theorem Scales.global_bound {w L d : ℕ → ℝ} (h : Scales w L d) (hf : Dens f g)
    (hs : Slopes f a A) (ha : 0 < a) (hA : 0 < A)
    (hn : ∀ᶠ n : ℕ in atTop, (n:ℝ) = d n^3*L n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ GlobalPrefix f X a A (L n) (d n)} ≤ B/L n := by
  have := hf.prob
  obtain ⟨B,hB,hb⟩ := prefix_tail
  have hB' : 0 < B := by linarith
  refine ⟨192*B*(4*A/a+1),by positivity,?_⟩
  filter_upwards [h.ready ha hA,eventually_ge_atTop 2,hn,
    (tendsto_log_atTop.comp h.gap_top).eventually (eventually_ge_atTop 1)] with n hh hn' he hg
  change 1 ≤ log (L n) at hg
  have hl : 0 < L n := by linarith [hh.1.large]
  have hm : 2*log (L n) ≤ n*a*1/2 := by
    linarith [hh.2,mul_le_mul_of_nonneg_left hh.1.support (by positivity : 0 ≤ n*a)]
  have ht := hb hf hn' hs ha hA one_pos (by linarith : 1 ≤ 2*log (L n)) hm one_pos hl (by
    rw [show -(2*log (L n))/2 = -log (L n) by ring,exp_neg,exp_log hl,div_one,one_div])
  refine (measureReal_mono ?_).trans ht
  intro X hbad hu
  exact hbad (global_of_unit hf hn' ha hA hh.1.count hl hg he hu)

end OracleCount.Penalised.Extreme.Fast

module

public import TameBins.NormalPieces
public import TameBins.FlatBirthday
public import TameBins.FlatSplit
import CountClt.EnvelopeCurve
import Mathlib.Tactic

/-!
# The greatest count on a flat interval

The greatest count of the problem on a flat interval is almost surely the number of meetings of the
sample in the interval, scaled to [0,1) (`flat_hi`). The scaled sample is a uniform sample
(`flat_restricts`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open OracleCount (flat Batch Bins draw countIn inside sub iidLaw
  mem_inside uniformLaw uniform_greatest unitCell)
open OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {J : Set ℝ} {a b c d : ℝ} {n : ℕ}

/-! ### The height of the constant does not matter -/

theorem winCost_shift (hn : 0 < n) (hab : a ≤ b) (c d : ℝ) (w : Batch) {P : Bins}
    (hP : PartOn a b P) : winCost (fun _ => c) n w P =
      winCost (fun _ => d) n w P + ((c^2-d^2)*(n*(b-a)) - 2*(c-d)*cnt w a b) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ∑ e ∈ P, ((cnt w a e.2 : ℝ) - cnt w a e.1) = cnt w a b - cnt w a a :=
    partOn_telescope (fun t => (cnt w a t : ℝ)) hP hab
  have h2 : ∑ e ∈ P, (e.2 - e.1) = b - a := partOn_telescope (fun t => t) hP hab
  have h3 : cnt w a a = 0 := by simp [cnt, OracleCount.countIn]
  rw [h3, Nat.cast_zero, sub_zero] at h1
  rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    winCost, winCost, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨g1, g2, -⟩ := hP.proper e he
  have g3 : e.2 - e.1 ≠ 0 := (sub_pos.mpr g2).ne'
  have g4 : (cnt w a e.2 : ℝ) = cnt w a e.1 + cnt w e.1 e.2 := by
    exact_mod_cast cnt_add g1 g2.le
  simp only [binCost, intervalIntegral.integral_const, smul_eq_mul, g4]
  field_simp
  ring

theorem winCounts_const (hn : 0 < n) (hab : a ≤ b) (c d : ℝ) (w : Batch) :
    winCounts (fun _ => c) n a b w = winCounts (fun _ => d) n a b w := by
  ext m
  refine forall₂_congr fun ε _ => exists_congr fun P => and_congr_right fun hP =>
    and_congr_left fun _ => forall₂_congr fun Q hQ => ?_
  rw [winCost_shift hn hab c d w hP, winCost_shift hn hab c d w hQ]
  constructor <;> intro h <;> linarith

/-! ### Meetings depend on counts only -/

theorem below_slot {k : ℕ} {Y : Fin k → ℝ} (hY : ∀ i, Y i ∈ Ico (0:ℝ) 1) (j : ℕ) :
    OracleCount.below (unitCell Y) j = countIn (Iio ((j:ℝ)/k)) ⟨k, Y⟩ := by
  classical
  rw [countIn_eq, OracleCount.below]
  congr 1
  ext i
  have hk : (0:ℝ) < k := by exact_mod_cast i.pos
  refine (Finset.mem_filter_univ _).trans (Iff.trans ?_ (Finset.mem_filter_univ _).symm)
  change ⌊(k:ℝ) * Y i⌋₊ < j ↔ Y i < (j:ℝ)/k
  rw [Nat.floor_lt (mul_nonneg hk.le (hY i).1), lt_div_iff₀ hk, mul_comm]

theorem meetNo_congr {v v' : Batch} (h : v.1 = v'.1) (hv : ∀ i, v.2 i ∈ Ico (0:ℝ) 1)
    (hv' : ∀ i, v'.2 i ∈ Ico (0:ℝ) 1)
    (hc : ∀ t : ℝ, countIn (Iio t) v = countIn (Iio t) v') : meetNo v.2 = meetNo v'.2 := by
  unfold meetNo
  congr 1
  ext j
  rw [OracleCount.mem_meetTimes, OracleCount.mem_meetTimes, below_slot hv, below_slot hv']
  change _ ∧ countIn (Iio ((j:ℝ)/v.1)) v = j ↔ _ ∧ countIn (Iio ((j:ℝ)/v'.1)) v' = j
  rw [hc, h]

/-- The scaled sample in [a,b). -/
def part (a b : ℝ) (X : Fin n → ℝ) : Batch :=
  ⟨(inside X (Ico a b)).card, sub a (b-a) (inside X (Ico a b)) X⟩

/-- The number of meetings of the scaled sample in [a,b). -/
def flatNo (a b : ℝ) (X : Fin n → ℝ) : ℕ := meetNo (part a b X).2

theorem unit_mem (h : a < b) {x : ℝ} : (x-a)/(b-a) ∈ Ico (0:ℝ) 1 ↔ x ∈ Ico a b := by
  have h0 := sub_pos.mpr h
  rw [mem_Ico, mem_Ico, div_lt_one h0, le_div_iff₀ h0, zero_mul, sub_nonneg, sub_lt_sub_iff_right]

theorem part_mem (h : a < b) (X : Fin n → ℝ) (i) : (part a b X).2 i ∈ Ico (0:ℝ) 1 := by
  change (X ((inside X (Ico a b)).orderEmbOfFin rfl i) - a)/(b-a) ∈ _
  rw [unit_mem h, ← mem_inside]
  exact (inside X (Ico a b)).orderEmbOfFin_mem rfl i

theorem count_part (h : a < b) (X : Fin n → ℝ) (t : ℝ) : countIn (Iio t) (part a b X) =
    countIn (Iio (aff a b t) ∩ Ico a b) (draw n X) := by
  classical
  let A := inside X (Ico a b)
  have h1 : countIn (Iio t) (part a b X) =
      ∑ i : Fin A.card, if X (A.orderEmbOfFin rfl i) ∈ Iio (aff a b t) then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine if_congr ?_ rfl rfl
    change (X (A.orderEmbOfFin rfl i) - a)/(b-a) < t ↔ _ < _
    rw [← aff_lt h, aff_back h]
  rw [h1, countIn_eq, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun i _ => A.orderEmbOfFin rfl i) ?_ ?_ ?_
  · intro i hi
    have hi' : X (A.orderEmbOfFin rfl i) ∈ Iio (aff a b t) := (Finset.mem_filter_univ i).mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi', mem_inside.mp (A.orderEmbOfFin_mem rfl i)⟩
  · intro i _ j _ hij; exact (A.orderEmbOfFin rfl).injective hij
  · intro i hi
    have hi := (Finset.mem_filter_univ _).mp hi
    have h2 : i ∈ A := mem_inside.mpr hi.2
    obtain ⟨j, hj⟩ : i ∈ range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact h2
    exact ⟨j, (Finset.mem_filter_univ _).mpr (by rw [hj]; exact hi.1), hj⟩

theorem unit_mem_data (h : a < b) (w : Batch) (i) : (unitData a b w).2 i ∈ Ico (0:ℝ) 1 := by
  classical
  by_contra hi
  have h1 : countIn (Ico (0:ℝ) 1)ᶜ (unitData a b w) = 0 := by
    rw [countIn_unit h w _ (Ico a b)ᶜ fun y _ => by
      rw [mem_compl_iff, mem_compl_iff, ← unit_mem h (x := aff a b y)]
      have : (aff a b y - a)/(b-a) = y := by
        have := (sub_pos.mpr h).ne'
        unfold aff; field_simp; ring
      rw [this]]
    simp [countIn]
  rw [countIn_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
  exact h1 (Finset.mem_univ i) hi

theorem flatNo_unit (h : a < b) (X : Fin n → ℝ) :
    flatNo a b X = meetNo (unitData a b (draw n X)).2 := by
  refine meetNo_congr ?_ (part_mem h X) (unit_mem_data h _) fun t => ?_
  · rw [unit_size, cnt, OracleCount.countIn]
    change (inside X (Ico a b)).card = _
    rw [inside, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by congr
  · rw [count_part h, countIn_unit h _ _ (Iio (aff a b t)) fun y _ => by
      rw [mem_Iio, mem_Iio, aff_lt h]]

/-! ### The greatest count -/

theorem hi_const (hn : 0 < n) (h : a < b) (c : ℝ) {X : Fin n → ℝ}
    (hX : ∀ i (j k : ℕ), X i ≠ aff a b ((j:ℝ)/k)) :
    winHi (fun _ => c) n a b (draw n X) = flatNo a b X := by
  classical
  set w := draw n X
  rw [flatNo_unit h]
  have hu := unitFactor_pos (w := w) hn h
  have h1 : winCounts (fun _ => c) n a b w = OracleCount.oracleCounts flat (unitData a b w).2 := by
    rw [winCounts_const hn h.le c (unitFactor n a b w)⁻¹, winCounts_eq continuous_const hn h]
    congr 1
    funext y
    simp only [unitTarget, flat]
    exact mul_inv_cancel₀ hu.ne'
  rcases Nat.eq_zero_or_pos (unitData a b w).1 with h0 | h0
  · have h2 : meetNo (unitData a b w).2 = 0 := Nat.le_zero.mp ((meetNo_le _).trans h0.le)
    rw [h2, winHi]
    norm_cast
    refine Nat.le_zero.mp (csSup_le (winCounts_nonempty continuous_const hn h w) fun m hm => ?_)
    refine (winCounts_le continuous_const hn h hm).trans ?_
    rw [← unit_size, h0]
  · have h2 := uniform_greatest h0 (unit_mem_data h w) fun i j _ hij => by
      have h3 : countIn {(j:ℝ)/(unitData a b w).1} (unitData a b w) = 0 := by
        rw [countIn_unit h w _ {aff a b ((j:ℝ)/(unitData a b w).1)} fun y _ => by
          simp only [mem_singleton_iff, (aff_inj h).eq_iff]]
        refine Nat.le_zero.mp ((countIn_mono inter_subset_left w).trans (le_of_eq ?_))
        rw [countIn_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun i _ => hX i j _
      rw [countIn_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h3
      exact h3 (Finset.mem_univ i) hij
    rw [winHi, h1, h2.csSup_eq]; rfl

theorem flat_hi (hf : Density f) (h : IsFlat f J) (hn : 0 < n) : ∀ᵐ X ∂samples f n,
    onFlat winHi f J n (draw n X) = flatNo (sInf J) (sSup J) X := by
  have := hf.prob
  obtain ⟨c, -, h1, h2, h3⟩ := h.shape hf
  have hx : ∀ᵐ x ∂law f, ∀ j k : ℕ, x ≠ aff (sInf J) (sSup J) ((j:ℝ)/k) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume _)
  have hX : ∀ᵐ X ∂samples f n, ∀ i (j k : ℕ), X i ≠ aff (sInf J) (sSup J) ((j:ℝ)/k) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => law f) i).ae hx
  filter_upwards [hX] with X hX
  rw [onFlat, win_congr (g := fun _ => c) (Or.inr rfl) (by rwa [← h2])]
  exact hi_const hn h1 c hX

/-! ### The sample in a flat interval is uniform -/

theorem dens_one : OracleCount.densLaw (fun _ => 1) = uniformLaw := by
  simp only [OracleCount.densLaw, ENNReal.ofReal_one]
  exact withDensity_one.trans (Measure.restrict_congr_set Ico_ae_eq_Ioc.symm)

theorem flat_restricts (hf : Density f) (h : IsFlat f J) (n : ℕ) : Restricts n (law f) uniformLaw
    (Ico (sInf J) (sSup J)) (sInf J) (sSup J - sInf J) := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h.shape hf
  set a := sInf J
  set b := sSup J
  have h0 := sub_pos.mpr h1
  let g : ℝ → ℝ := (Icc a b).piecewise (fun _ => c) f
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [h3, Measure.ae_ne volume a, Measure.ae_ne volume b] with x hx ha hb
    by_cases hxI : x ∈ Icc a b
    · simp only [g, piecewise_eq_of_mem _ _ _ hxI]
      exact hx (h2 ▸ ⟨lt_of_le_of_ne hxI.1 ha.symm, lt_of_le_of_ne hxI.2 hb⟩)
    · simp only [g, piecewise_eq_of_notMem _ _ _ hxI]
  have hg : Density g := ⟨Measurable.piecewise measurableSet_Icc measurable_const hf.meas,
    fun x => by
      by_cases hxI : x ∈ Icc a b
      · simp only [g, piecewise_eq_of_mem _ _ _ hxI]; exact hc.le
      · simp only [g, piecewise_eq_of_notMem _ _ _ hxI]; exact hf.nonneg x,
    hf.integrable.congr hfg, (integral_congr_ae hfg).symm.trans hf.total⟩
  have hl : law f = law g := withDensity_congr_ae (hfg.mono fun x hx => by simp only [hx])
  have hP : OracleCount.Piece g a (b-a) (c*(b-a)) (fun _ => 1) (fun _ => 0) :=
    ⟨h0, mul_pos hc h0, ⟨continuous_const, fun _ => zero_le_one, fun _ _ => by simp,
      fun _ _ => by simp, fun _ _ => by simp, by simp⟩, fun x hx => by
        have hxI : a + (b-a)*x ∈ Icc a b := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
        simp only [g, piecewise_eq_of_mem _ _ _ hxI]
        field_simp⟩
  intro A
  have h4 := sub_law (n := n) hP hg A
  rw [dens_one, add_sub_cancel] at h4
  rw [hl]; exact h4

end TameBins.FlatPiece

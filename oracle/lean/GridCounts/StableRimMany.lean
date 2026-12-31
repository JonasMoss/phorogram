module
public import GridCounts.StableRimMoment
import Mathlib.Tactic

/-! # A visit threshold at the ends of a bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The strip height times the square root of the time margin controls the number of visits. The test applies to arbitrarily wide bins.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u l r b c : ℝ}

def rimMany (hu : 0 < u) (s H : ℝ) (N : ℕ) (W : ℝ → ℝ) (b c : ℝ) : Prop :=
  N ≤ (rimPoints hu s H W b c).card

theorem measurableSet_rimMany (hu : 0 < u) (s H : ℝ) (N : ℕ) (b c : ℝ) :
    MeasurableSet {W | rimMany hu s H N W b c} := by
  let C (z : ℝ) := {W : ℝ → ℝ | |W z - splitChord W z b c| ≤ H}
  have hc (z) : MeasurableSet (C z) := by
    unfold C splitChord
    exact measurableSet_le (by fun_prop) measurable_const
  have hh : (fun W => (rimPoints hu s H W b c).card) =
      fun W => ∑ z ∈ rimGrid hu s b c, (C z).indicator (fun _ => (1:ℕ)) W := by
    ext W
    simp [rimPoints,Set.indicator,C]
  have hm : Measurable (fun W => (rimPoints hu s H W b c).card) := by
    rw [hh]
    exact Finset.measurable_sum _ fun z _ => measurable_const.indicator (hc z)
  exact measurableSet_le (measurable_const (a:=N)) hm

theorem rimMany_trace (hu : 0 < u) (s H : ℝ) (N : ℕ)
    (hb : b ∈ Icc l r) (hc : c ∈ Icc l r) (p : Path × Path) :
    rimMany hu s H N (slopeTrace l r p) b c ↔ rimMany hu s H N (linePath p) b c := by
  have he : rimPoints hu s H (slopeTrace l r p) b c = rimPoints hu s H (linePath p) b c := by
    refine Finset.filter_congr fun z hz => ?_
    obtain ⟨_,h₁,h₂⟩ := stripGrid_mem hu (Finset.mem_filter.mp hz).1
    have h : z ∈ Icc l r := ⟨by linarith [hb.1],by linarith [hc.2]⟩
    have ht (v) (hv : v ∈ Icc l r) : slopeTrace l r p v = linePath p v - linePath p l :=
      by simp [slopeTrace,max_eq_right hv.1,min_eq_right hv.2]
    rw [splitChord,ht _ h,ht _ hb,ht _ hc,splitChord,sub_sub_sub_cancel_right]
    ring_nf
  unfold rimMany
  rw [he]


/-- Group the visits in batches when the strip is too large for
the single-visit test. The exponential rate per batch stays fixed. -/
theorem rimMany_chunk_rule {P : ℕ} (hp : 0 < P) {t s A : ℝ} (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (hs : 0 < s) (hA : 0 < A) (hsmall : (exp 3-1)*(32*A*√s) ≤ P) (n : ℕ) :
    SideRule (2/(exp 3)^n) (rimMany hu (s/t^2) (A/t^4) (P*n)) := by
  refine ⟨measurableSet_rimMany hu _ _ _,fun hb hc => rimMany_trace hu _ _ _ hb hc,?_⟩
  intro l b c hl hbc F hF
  let I := rimGrid hu (s/t^2) b c
  let E := {p | (slopeTrace l b p,linePath p c-linePath p b) ∈ F}
  let G := {p | p ∈ E ∧ rimMany hu (s/t^2) (A/t^4) (P*n) (linePath p) b c}
  have he : stripKnown l b c E := ⟨F,hF,rfl⟩
  have hg : MeasurableSet G := he.measurableSet.inter
    ((measurableSet_rimMany hu _ _ _ _ _).preimage (show Measurable linePath by
      unfold linePath; fun_prop))
  have hi {z} (hz : z ∈ I) := stripGrid_mem hu (Finset.mem_filter.mp hz).1
  have he' : 1 ≤ exp 3 := one_le_exp (by norm_num)
  let a := (exp 3-1)/P
  have hP : (0:ℝ) < P := by exact_mod_cast hp
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr he') hP.le
  have hsmall' : a*(32*A*√s) ≤ 1 := by
    unfold a
    rwa [div_mul_eq_mul_div,div_le_one hP]
  obtain ⟨h₁,h₂⟩ := he.rim_moment ht hu hut hA hs ha hsmall' hl I le_rfl hbc
    (fun z hz v hv => lattice_sep 0 hu _ (hi hz).1 _ (hi hv).1)
    (fun z hz => by linarith only [(hi hz).2.1]) (fun z hz => by linarith only [(hi hz).2.2])
    (fun _ hz => min_le_iff.mpr (Finset.mem_filter.mp hz).2)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ (2:ℝ)]
  change lineLaw.real G * _ ≤ _
  rw [← smul_eq_mul,← integral_indicator_const _ hg]
  refine (integral_mono ((integrable_const _).indicator hg) h₁ ?_).trans h₂
  intro p
  by_cases hp : p ∈ G
  · rw [Set.indicator_of_mem hp,stripWeight,Set.indicator_of_mem hp.1]
    have h : exp 3 ≤ (1+a)^P := by
      refine le_trans ?_ (one_add_mul_le_pow (by linarith only [ha] : -2 ≤ a) P)
      unfold a
      rw [mul_div_cancel₀ _ hP.ne',add_sub_cancel]
    refine (pow_le_pow_left₀ (exp_pos _).le h n).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith only [ha] : 1 ≤ 1+a) hp.2
  rw [Set.indicator_of_notMem hp,stripWeight,Set.indicator]
  split <;> positivity

theorem rimMany_rule {t s A : ℝ} (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (hs : 0 < s) (hA : 0 < A) (hsmall : (exp 3-1)*(32*A*√s) ≤ 1) (n : ℕ) :
    SideRule (2/(exp 3)^n) (rimMany hu (s/t^2) (A/t^4) n) := by
  simpa only [one_mul] using rimMany_chunk_rule (P:=1) Nat.one_pos ht hu hut hs hA
    (by simpa only [Nat.cast_one] using hsmall) n

end OracleCount.GridCone

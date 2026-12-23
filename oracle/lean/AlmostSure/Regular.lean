module

public import AlmostSure.Cut
import Mathlib.Tactic

/-! # Regular partitions, and the bound on a block value without a price (Lemma 4)

An interval of length at least v has a partition into bins of length between v and 2v. On the
regular event each of them costs little. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {a b v q : ℝ} {f g : ℝ → ℝ} {n K : ℕ} {z : ℕ → ℝ}

/-- m equal bins. -/
theorem exists_equal (m : ℕ) (hu : 0 < v) : ∀ a, ∃ P, PartOn a (a + m*v) P ∧ P.card = m ∧
    ∀ e ∈ P, e.2 - e.1 = v := by
  induction m with
  | zero => exact fun a => ⟨∅, by simpa using PartOn.empty a, rfl, by simp⟩
  | succ m ih =>
    intro a
    obtain ⟨P, h1, h2, h3⟩ := ih a
    have h0 : (0:ℝ) ≤ m*v := by positivity
    have h4 : PartOn (a+m*v) (a+(m+1:ℕ)*v) {(a+m*v, a+(m+1:ℕ)*v)} :=
      .single (by push_cast; linarith)
    refine ⟨P ∪ {(a+m*v, a+(m+1:ℕ)*v)}, h1.union h4 (by linarith) (by push_cast; linarith), ?_,
      fun e he => ?_⟩
    · rw [Finset.card_union_of_disjoint (h1.disjoint h4), h2, Finset.card_singleton]
    · rcases Finset.mem_union.mp he with h | h
      · exact h3 e h
      · rw [Finset.mem_singleton] at h; subst h; push_cast; ring

/-- **A regular partition.** All bins have length between v and 2v. -/
theorem exists_regular (hv : 0 < v) (h : v ≤ b - a) : ∃ P, PartOn a b P ∧
    (∀ e ∈ P, v ≤ e.2 - e.1 ∧ e.2 - e.1 ≤ 2*v) ∧ (P.card : ℝ) ≤ (b-a)/v := by
  let m := ⌊(b-a)/v⌋₊
  have h1 : 1 ≤ (b-a)/v := (one_le_div hv).mpr h
  have hm : 1 ≤ m := Nat.one_le_floor_iff _ |>.mpr h1
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ) < m := by linarith
  have h2 : (m:ℝ) ≤ (b-a)/v := Nat.floor_le (by linarith)
  have h3 : (b-a)/v < m+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hv] at h2
  rw [div_lt_iff₀ hv] at h3
  have hu : 0 < (b-a)/m := div_pos (by linarith) hm'
  obtain ⟨P, p1, p2, p3⟩ := exists_equal m hu a
  rw [mul_div_cancel₀ _ hm'.ne', add_sub_cancel] at p1
  refine ⟨P, p1, fun e he => ?_, ?_⟩
  · rw [p3 e he, le_div_iff₀ hm', div_le_iff₀ hm']
    constructor <;> nlinarith
  · rw [p2, le_div_iff₀ hv]; exact h2

/-- A partition as a state without free cells. -/
theorem PartOn.state {P : Bins} (hP : PartOn a b P) (hab : a ≤ b)
    (hF : ∀ e ∈ P, Full w e.1 e.2) (L R : Prop) : IsState w a b L R ⟨a, b, P⟩ :=
  ⟨le_rfl, hab, le_rfl, fun _ => rfl, fun _ => rfl, hP, hF⟩

/-- States exist. -/
theorem exists_state (w : Batch) (hab : a < b) (L R : Prop) : ∃ s, IsState w a b L R s := by
  obtain ⟨Q, h1, h2, -⟩ := complete (PartOn.single hab) w
  exact ⟨_, h1.state hab.le h2 L R⟩

/-- Integrals over the bins of a partition add up. -/
theorem PartOn.sum_integral {P : Bins} (hP : PartOn a b P) (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume a b) :
    ∑ e ∈ P, ∫ x in e.1..e.2, φ x = ∫ x in a..b, φ x := by
  have hU : (⋃ e ∈ P, Ico e.1 e.2) = Ico a b := by
    ext t
    simp only [mem_iUnion]
    constructor
    · rintro ⟨e, he, h⟩
      have := hP.proper e he
      exact ⟨this.1.trans h.1, h.2.trans_le this.2.2⟩
    · intro ht
      obtain ⟨e, he, h⟩ := hP.covers t ht
      exact ⟨e, he, h⟩
  have hd : (P : Set (ℝ × ℝ)).PairwiseDisjoint fun e => Ico e.1 e.2 := by
    intro e he d hd hed
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases (hP.sep e he d hd).resolve_left hed with h | h
    · exact hx.2.not_ge (h.trans hy.1)
    · exact hy.2.not_ge (h.trans hx.1)
  have hi : IntegrableOn φ (Ico a b) := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hφ
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc, ← hU,
    integral_biUnion_finset P (fun _ _ => measurableSet_Ico) hd fun e he =>
      hi.mono_set (hU ▸ subset_biUnion_of_mem (u := fun e : ℝ × ℝ => Ico e.1 e.2) he)]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [intervalIntegral.integral_of_le (hP.proper e he).2.1.le, integral_Ico_eq_integral_Ioc]

/-- On the regular event the best state of an interval costs little. -/
theorem exists_cheap (h : Dens f g) (hn : 0 < n) (hv : 0 < v) (hR : RegAt f n v q w)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : v ≤ b - a) (L R : Prop) :
    ∃ s, IsState w a b L R s ∧ stateCost f n w a b s ≤
      q * ((b-a)/v) + 4*n*v^2 * ∫ x in a..b, g x ^ 2 := by
  have hq := hR.nonneg hn (by linarith)
  have hab' : a < b := by linarith
  obtain ⟨P, p1, p2, p3⟩ := exists_regular hv hab
  obtain ⟨Q, q1, q2, -, -, q5⟩ := complete p1 w
  refine ⟨_, q1.state hab'.le q2 L R, ?_⟩
  simp only [stateCost, freeCost_self, zero_add]
  rw [q5 f n h.cont, ← p1.sum_integral hab'.le (h.sq a b)]
  have h1 : ∀ e ∈ P, binCost f n w e ≤ q + 4*n*v^2 * ∫ x in e.1..e.2, g x ^ 2 := fun e he => by
    have hp := p1.proper e he
    have h2 := binCost_le h.cont hn hv hR (ha.trans hp.1) (hp.2.2.trans hb) (p2 e he).1
    have h3 := freeCost_le h n hp.2.1.le
    have h4 : 0 ≤ ∫ x in e.1..e.2, g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hp.2.1.le fun x => sq_nonneg (g x)
    have h5 : (e.2-e.1)^2 ≤ (2*v)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp.2.1.le) (p2 e he).2 2
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 h4)
      (n.cast_nonneg (α := ℝ))
    change binCost f n w (e.1, e.2) ≤ _
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_comm q]
  exact add_le_add (mul_le_mul_of_nonneg_right p3 hq) le_rfl

/-- **Lemma 4.** -/
theorem val_zero_le (h : Dens f g) (hn : 0 < n) (hz : IsBlocks K z v) (hv : 0 < v)
    (hR : RegAt f n v q w) {J : ℕ} (hJ : J < K) :
    0 ≤ val f n 0 noCount K z J w ∧ val f n 0 noCount K z J w ≤
      q * ((z (J+1) - z J) / v) + 4 * n * v^2 * ∫ x in z J..z (J+1), g x ^ 2 := by
  have hlt := hz.lt hv hJ
  have : Nonempty {s // IsState w (z J) (z (J+1)) (J ≠ 0) (J+1 ≠ K) s} :=
    let ⟨s, hs⟩ := exists_state w hlt _ _; ⟨⟨s, hs⟩⟩
  refine ⟨le_ciInf fun s => ?_, ?_⟩
  · simpa [stateVal] using stateCost_nonneg f n s.2
  · obtain ⟨s, h1, h2⟩ := exists_cheap h hn hv hR (hz.mem hv hJ.le).1 (hz.mem hv hJ).2
      (by linarith [hz.gap J hJ]) (J ≠ 0) (J+1 ≠ K)
    refine (blockVal_le (A := noCount J) (IsCount.zero _ _) le_rfl h1).trans ?_
    simpa [stateVal] using h2

end OracleCount.AlmostSure

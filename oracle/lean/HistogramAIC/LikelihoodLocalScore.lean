module
public import HistogramAIC.LikelihoodDecode
import Mathlib.Tactic

/-! Measurable priced histogram scores.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.PoissonGrid

variable {n j : ℕ} {l r : Sample n → ℝ}

theorem count_meas (hl : Measurable l) (hr : Measurable r) :
    Measurable (fun X => binCount X (l X) (r X)) := by
  unfold binCount
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite ((measurableSet_lt hl (measurable_pi_apply i)).inter
    (measurableSet_le (measurable_pi_apply i) hr)) measurable_const measurable_const

theorem bin_meas (K : ℕ) (hl : Measurable l) (hr : Measurable r) :
    MeasurableSet {X | Bin X (l X) (r X) ∧ cap X K (l X) (r X)} := by
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ (measurableSet_le (count_meas hl hr) measurable_const)
  have he (X : Sample n) : Bin X (l X) (r X) ↔
      1/(n:ℝ) ≤ r X-l X ∧ ∃ i, X i ∈ Ioc (l X) (r X) :=
    ⟨fun h => ⟨h.width,h.occ⟩, fun h => ⟨h.1,h.2⟩⟩
  simp only [he,ofPred_and,ofPred_exists]
  refine (measurableSet_le measurable_const (hr.sub hl)).inter (MeasurableSet.iUnion fun i => ?_)
  exact (measurableSet_lt hl (measurable_pi_apply i)).inter (measurableSet_le (measurable_pi_apply i) hr)

theorem offset_meas (hl : Measurable l) : Measurable (fun X => offset X (l X)) := by
  unfold offset
  refine Measurable.sub (by fun_prop) (Finset.measurable_sum _ fun i _ => ?_)
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) hl)
    (by unfold density; fun_prop) measurable_const

theorem gain_meas (hl : Measurable l) (hr : Measurable r) :
    Measurable (fun X => gain X (l X) (r X)) := by
  have hc := count_meas hl hr
  unfold gain Trade.val Trade.trial Trade.ht
  refine Measurable.ite ((measurableSet_le measurable_const hl).inter
    (measurableSet_le hr measurable_const)) ?_ measurable_const
  exact ((Measurable.sub (by fun_prop) (by fun_prop)).add (offset_meas hr)).sub (offset_meas hl)

/-- Eliminate the real-valued existential by following the observed cuts. -/
theorem path_meas (K k : ℕ) (hl : Measurable l) (hr : Measurable r)
    (P : Sample n → ℝ → Prop)
    (hp : ∀ v : Sample n → ℝ, Measurable v → MeasurableSet {X | P X (v X)}) :
    MeasurableSet {X | ∃ v, Seg X (cap X K) (gain X) (l X) (r X) k v ∧ P X v} := by
  induction k generalizing l P with
  | zero =>
    have he (X : Sample n) (v : ℝ) : ¬ Seg X (cap X K) (gain X) (l X) (r X) 0 v :=
      fun h => (Nat.lt_irrefl 0) h.pos
    simp [he]
  | succ k ih =>
    have he (X : Sample n) :
        (∃ v, Seg X (cap X K) (gain X) (l X) (r X) (k+1) v ∧ P X v) ↔
        (k = 0 ∧ (Bin X (l X) (r X) ∧ cap X K (l X) (r X)) ∧ P X (gain X (l X) (r X))) ∨
        ∃ i, (Bin X (l X) (X i) ∧ cap X K (l X) (X i)) ∧
          ∃ v, Seg X (cap X K) (gain X) (X i) (r X) k v ∧ P X (gain X (l X) (X i)+v) := by
      constructor
      · rintro ⟨v,p,h⟩
        cases p with
        | single e c => exact .inl ⟨rfl,⟨e,c⟩,h⟩
        | cons e c a p =>
          obtain ⟨i,rfl⟩ := a
          exact .inr ⟨i,⟨e,c⟩,_,p,h⟩
      · rintro (⟨rfl,⟨e,c⟩,h⟩|⟨i,⟨e,c⟩,v,p,h⟩)
        · exact ⟨_,.single e c,h⟩
        · exact ⟨_,.cons e c ⟨i,rfl⟩ p,h⟩
    simp only [he,ofPred_or]
    apply MeasurableSet.union
    · rw [ofPred_and,ofPred_and]
      exact (MeasurableSet.const _).inter ((bin_meas K hl hr).inter (hp _ (gain_meas hl hr)))
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    rw [ofPred_and]
    refine (bin_meas K hl (measurable_pi_apply i)).inter ?_
    exact ih (measurable_pi_apply i) (fun X v => P X (gain X (l X) (X i)+v))
      (fun v hv => hp _ ((gain_meas hl (measurable_pi_apply i)).add hv))

def bestValue (K : ℕ) (p : ℝ) (i : Fin (j+1)) (X : Sample n) :=
  Menu.net p ((menu X K start stop).best p i)

theorem best_meas (K : ℕ) (p : ℝ) (i : Fin (j+1)) :
    Measurable (bestValue (n:=n) K p i) := by
  apply measurable_of_Ioi
  intro x
  let A := fun X : Sample n => choices X K (gain X) (start i) (stop i)
  have ha : MeasurableSet {X | (A X).Nonempty} := by
    have he (X : Sample n) : (A X).Nonempty ↔ ∃ k v,
        Seg X (cap X K) (gain X) (start i) (stop i) k v ∧ True := by
      constructor
      · rintro ⟨v,hv⟩
        obtain ⟨k,_,h⟩ := mem_choices.mp hv
        exact ⟨k,_,h,trivial⟩
      · rintro ⟨k,v,h,_⟩
        exact ⟨(k,v),mem_choices.mpr ⟨k,rfl,h⟩⟩
    simp only [he,ofPred_exists (fun k X => ∃ v,
      Seg X (cap X K) (gain X) (start i) (stop i) k v ∧ True)]
    exact MeasurableSet.iUnion fun k => path_meas K k measurable_const measurable_const
      (fun _ _ => True) (fun _ _ => MeasurableSet.const _)
  have he : bestValue (n:=n) K p i ⁻¹' Ioi x =
      ({X | (A X).Nonempty}ᶜ ∩ {_X : Sample n | x < 0}) ∪
        ⋃ k : ℕ, {X | ∃ v, Seg X (cap X K) (gain X) (start i) (stop i) k v ∧ x < v-p*k} := by
    ext X
    simp only [mem_preimage,mem_Ioi,mem_union,mem_inter_iff,mem_compl_iff,mem_ofPred,mem_iUnion]
    let M := menu X K (start (m:=j)) stop
    obtain ⟨hb,hu⟩ := M.wins p i
    change x < Menu.net p (M.best p i) ↔ _
    by_cases h : (A X).Nonempty
    · have hm : M.paths i = A X := by simp only [M,menu]; unfold A at h; rw [ite_eq_left h]
      rw [hm] at hb hu
      obtain ⟨k,hk,hp⟩ := mem_choices.mp hb
      constructor
      · intro hx
        rw [Menu.net,hk] at hx
        exact .inr ⟨k,_,hp,hx⟩
      · rintro (⟨hn,_⟩|⟨m,v,hv,hx⟩)
        · exact (hn h).elim
        exact hx.trans_le (hu (m,v) (mem_choices.mpr ⟨m,rfl,hv⟩))
    · have hm : M.paths i = {(0,0)} := by simp only [M,menu]; unfold A at h; rw [ite_eq_right h]
      rw [hm,Finset.mem_singleton] at hb
      rw [hb]
      simp only [Menu.net,mul_zero,sub_zero]
      refine ⟨fun hx => .inl ⟨h,hx⟩,?_⟩
      rintro (⟨_,hx⟩|⟨m,v,hv,_⟩)
      · exact hx
      exact (h ⟨(m,v),mem_choices.mpr ⟨m,rfl,hv⟩⟩).elim
  rw [he]
  exact (ha.compl.inter (MeasurableSet.const _)).union (MeasurableSet.iUnion fun k =>
    path_meas K k measurable_const measurable_const (fun _ v => x < v-p*k)
      (fun _ hv => measurableSet_lt measurable_const (hv.sub measurable_const)))

theorem Match.best {i : Fin (j+1)} {X Y : Sample n} (h : Match i X Y) (K : ℕ) (p : ℝ) :
    bestValue K p i X = bestValue K p i Y := by
  obtain ⟨hx,hX⟩ := (menu X K start stop).wins p i
  obtain ⟨hy,hY⟩ := (menu Y K start stop).wins p i
  rw [h.paths K] at hx hX
  exact le_antisymm (hY _ hx) (hX _ hy)

def clipped (n K : ℕ) (B p : ℝ) (i : Fin (j+1)) (z : ℝ → ℕ) :=
  max (-B) (min B (bestValue K p i (decode n z)))

theorem clipped_meas (n K : ℕ) (B p : ℝ) (i : Fin (j+1)) :
    Measurable (clipped n K B p i) :=
  measurable_const.max (measurable_const.min ((best_meas K p i).comp (decode_meas n)))

theorem clipped_bound (n K : ℕ) {B : ℝ} (hB : 0 ≤ B) (p : ℝ) (i : Fin (j+1)) (z : ℝ → ℕ) :
    |clipped n K B p i z| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clipped_eq (K : ℕ) (B p : ℝ) (X : Sample n)
    (h : ∀ i : Fin (j+1), |bestValue K p i X| ≤ B) :
    total (j:=j) (clipped n K B p) X = (menu X K (start (m:=j)) stop).W p := by
  unfold total Menu.W Menu.value
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hl,hu⟩ := abs_le.mp (h i)
  rw [clipped,(decode_match i X).best,min_eq_right hu,max_eq_right hl]
  rfl

theorem clipped_sum (n j K : ℕ) {B : ℝ} (hB : 0 ≤ B) (p : ℝ) :
    let S : Score j := clipped n K B p
    IndependentSum (n:=n) ∅ (j+1) (2*B) (atom n) (fun X => total S X - mean n S) := by
  intro S
  have hm (i) : Measurable (S i) := clipped_meas n K B p i
  apply representation S hm (fun i _ => clipped_bound n K hB p i _) _ (fun _ _ => rfl)
  exact (Finset.measurable_sum _ (fun i _ =>
    (hm i).comp ((record_meas i).comp (measurable_draw n)))).sub measurable_const

private theorem path_bound {X : Sample n} {K k : ℕ} {a b s C : ℝ}
    (h : ∀ {u v}, Bin X u v → cap X K u v → |gain X u v| ≤ C)
    (p : Seg X (cap X K) (gain X) a b k s) : |s| ≤ k*C := by
  induction p with
  | single e c => simpa using h e c
  | cons e c _ _ ih =>
    push_cast
    exact (abs_add_le _ _).trans (by linarith [h e c])

/-- The bracket controls clipping at every mesh price simultaneously. -/
theorem bracket_bound {X : Sample n} {K : ℕ} {C B t δ p : ℝ} {s : Finset ℝ}
    (hc : 0 ≤ C) (h : ∀ {u v}, Bin X u v → cap X K u v → |gain X u v| ≤ C)
    (br : (menu X K (start (m:=j)) stop).Bracket s t B δ) (hp : p ∈ s)
    (i : Fin (j+1)) : |bestValue K p i X| ≤ B*(C+|p|) := by
  let M := menu X K (start (m:=j)) stop
  have hm : M.best p i ∈ M.paths i := (M.wins p i).1
  obtain ⟨lo,hi⟩ := br.cap p hp i
  change 0 ≤ (M.best p i).1 at lo
  change (M.best p i).1 ≤ B at hi
  have hv : |(M.best p i).2| ≤ (M.best p i).1*C := by
    change M.best p i ∈ (menu X K start stop).paths i at hm
    simp only [menu] at hm
    split at hm
    · obtain ⟨k,he,hs⟩ := mem_choices.mp hm
      rw [he]
      exact path_bound h hs
    · rw [Finset.mem_singleton] at hm
      simp [hm]
  change |(M.best p i).2-p*(M.best p i).1| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg lo]
  linarith [mul_le_mul_of_nonneg_right hi hc,mul_le_mul_of_nonneg_left hi (abs_nonneg p)]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.PoissonGrid

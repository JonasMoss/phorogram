module
public import HistogramAIC.LikelihoodEdgeTest
import Mathlib.Tactic

/-! Minimum width exceptions for the short motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short


open Rate PoissonGrid MeasureTheory Broad

open Rate.Insert


variable {n E D C P K : ℕ} {u M s : ℝ} {i j k : Fin n}
variable {l : Fin n} {v : ℝ}

def neighborhood (i j l : Fin n) (u M : ℝ) :=
  Insert.window i j univ (2*M/n) ∩ near i l univ u

def weight (i j l : Fin n) (u : ℝ) :=
  4*u + (if l = i then 1 else 0) + (if l = j then 1 else 0)

theorem neighborhood_meas (i j l : Fin n) (u M : ℝ) :
    MeasurableSet (neighborhood i j l u M) :=
  (window_meas _ _ MeasurableSet.univ _).inter (near_meas _ _ MeasurableSet.univ _)

theorem neighborhood_bound (hij : i ≠ j) (l : Fin n) (hu : 0 ≤ u) (hm : 0 < M) :
    (iid n).real (neighborhood i j l u M) ≤ 2*(2*M/n) * weight i j l u := by
  have h := window_bound hij MeasurableSet.univ (show 0 ≤ 2*M/n by positivity)
  rw [probReal_univ,one_mul] at h
  by_cases hl : l = i ∨ l = j
  · have hw : 1 ≤ weight i j l u := by
      unfold weight
      split_ifs <;> first | linarith | tauto
    exact (measureReal_mono inter_subset_left (measure_ne_top _ _)).trans
      (h.trans (le_mul_of_one_le_right (by positivity) hw))
  obtain ⟨hli,hlj⟩ := not_or.mp hl
  rw [weight,ite_eq_right hli,ite_eq_right hlj,add_zero,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  apply extend_strip (S:={i,j}) (j:=l) (neighborhood_meas _ _ _ _ _)
    (window_meas _ _ MeasurableSet.univ _) hu (fun X => X i)
  intro X Y hX
  simpa [neighborhood,Insert.window,near,mix,hli,hlj] using hX

theorem sum_weight (i j : Fin n) (u : ℝ) :
    ∑ l, weight i j l u = n*(4*u)+2 := by
  simp [weight,Finset.sum_add_distrib]
  ring



theorem others_bound {A : Fin n → Fin n → Set (Sample n)}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M)
    (ha : ∀ l k, MeasurableSet (A l k))
    (sub : ∀ l k X, X ∈ A l k → i ≠ j ∧ k ∉ ({i,j,l} : Finset (Fin n)) ∧
      High X (X i) (X j) K M s)
    (test : ∀ l k, k ∉ ({i,j,l} : Finset (Fin n)) →
      ∃ G : Set (Sample n), MeasurableSet G ∧
        (∀ X Y, mix {i,j,l,k} (X,Y) ∈ A l k → X ∈ G) ∧
        (iid n).real G ≤ (iid n).real (neighborhood i j l u M) * v) :
    (iid n).real (⋃ l, ⋃ k, A l k) ≤
      (n*(4*u)+2) * (n * (2*(2*M/n) * v * Insert.cost K 4 M s)) := by
  have hm : 0 < M := by linarith
  rw [← sum_weight i j,Finset.sum_mul]
  apply (measureReal_iUnion_fintype_le _).trans
  apply Finset.sum_le_sum
  intro l _
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _k : Fin n, 2*(2*M/n) * weight i j l u * v * Insert.cost K 4 M s := by
      apply Finset.sum_le_sum
      intro k _
      rcases (A l k).eq_empty_or_nonempty with he|⟨Z,hZ⟩
      · rw [he,measureReal_empty]
        unfold Insert.cost weight
        split_ifs <;> positivity
      obtain ⟨hij,hk,_⟩ := sub l k Z hZ
      obtain ⟨G,hG,inside,bound⟩ := test l k hk
      have hc : ({i,j,l,k} : Finset (Fin n)).card ≤ 4 := by
        have a := Finset.card_insert_le i ({j,l,k} : Finset (Fin n))
        have b := Finset.card_insert_le j ({l,k} : Finset (Fin n))
        have c := Finset.card_insert_le l ({k} : Finset (Fin n))
        simp only [Finset.card_singleton] at c
        omega
      exact (anchored (i:=i) (j:=j) (by simp) (by simp) hM hK hc (ha l k) hG inside
        (fun X hX => (sub l k X hX).2.2)).trans (mul_le_mul_of_nonneg_right
          (bound.trans (mul_le_mul_of_nonneg_right (neighborhood_bound hij l hu hm) hv))
          (by unfold Insert.cost; positivity))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]; ring


def shifted (l k : Fin n) (z v : ℝ) := {X : Sample n | X k ∈ strip (X l+z) v}

theorem shifted_meas (l k : Fin n) (z v : ℝ) : MeasurableSet (shifted l k z v) := by
  have hl : Measurable (fun X : Sample n => X l+z) := (measurable_pi_apply _).add_const _
  have hk : Measurable (fun X : Sample n => X k) := measurable_pi_apply _
  exact (measurableSet_lt (measurable_const.max (hl.sub_const v)) hk).inter
    (measurableSet_le hk (measurable_const.min (hl.add_const v)))

def other (i j : Fin n) (K : ℕ) (M s u v z : ℝ) (l k : Fin n) :=
  {_X : Sample n | k ∉ ({i,j,l} : Finset (Fin n))} ∩
    (neighborhood i j l u M ∩ shifted l k z v) ∩ witness i j univ K M s

theorem other_meas (i j l k : Fin n) (z : ℝ) :
    MeasurableSet (other i j K M s u v z l k) :=
  ((MeasurableSet.const _).inter ((neighborhood_meas _ _ _ _ _).inter
    (shifted_meas _ _ _ _))).inter (witness_meas _ _ MeasurableSet.univ)

theorem other_bound (i j : Fin n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (s z : ℝ) :
    (iid n).real (⋃ l, ⋃ k, other i j K M s u v z l k) ≤
      (n*(4*u)+2) * (n * (2*(2*M/n) * (4*v) * Insert.cost K 4 M s)) := by
  apply others_bound (i:=i) (j:=j) hu (by positivity) hM hK (fun l k => other_meas _ _ l k _)
  · intro l k X hX
    exact ⟨ne_of_apply_ne X hX.2.1.2.2.1.ne,hX.1.1,hX.2.2⟩
  intro l k hk
  refine ⟨neighborhood i j l u M ∩ shifted l k z v,
    (neighborhood_meas _ _ _ _ _).inter (shifted_meas _ _ _ _),?_,?_⟩
  · intro X Y h
    simpa [neighborhood,near,Insert.window,shifted,mix] using h.1.2
  apply extend_strip (S:={i,j,l}) (j:=k)
    ((neighborhood_meas _ _ _ _ _).inter (shifted_meas _ _ _ _))
    (neighborhood_meas _ _ _ _ _) hv (fun X => X l+z)
  intro X Y h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  simpa [neighborhood,near,Insert.window,shifted,mix,hk.1,hk.2.1,hk.2.2] using h

theorem own_bound (i j : Fin n) (hv : 0 ≤ v)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (s z : ℝ) :
    (iid n).real (witness i j univ K M s ∩ shifted i j z v) ≤ 4*v * Insert.cost K 4 M s := by
  have hm : 0 < M := by linarith
  by_cases he : i = j
  · have h : witness i j univ K M s ∩ shifted i j z v = ∅ :=
      eq_empty_of_forall_notMem fun X hx => (ne_of_apply_ne X hx.1.1.2.2.1.ne) he
    rw [h,measureReal_empty]
    unfold Insert.cost
    positivity
  have hg := shifted_meas i j z v
  have hb : (iid n).real (shifted i j z v) ≤ 4*v := by
    rw [← one_mul (4*v),← probReal_univ (μ:=iid n)]
    apply extend_strip (S:={i}) (j:=j) hg MeasurableSet.univ hv (fun X => X i+z)
    intro X Y h
    exact ⟨mem_univ _,by simpa [shifted,mix,Ne.symm he] using h⟩
  refine le_trans (anchored (S:={i,j}) (i:=i) (j:=j) (d:=4)
    (by simp) (by simp) hM hK (by simp [he])
    ((witness_meas _ _ MeasurableSet.univ).inter hg) hg ?_ (fun _ hx => hx.1.2))
    (mul_le_mul_of_nonneg_right hb (by unfold Insert.cost; positivity))
  intro X Y h
  simpa [shifted,mix] using h.2


def fault (i j : Fin n) (K : ℕ) (M s u v : ℝ) :=
  (witness i j univ K M s ∩ shifted i j (1/n) v) ∪
  (⋃ l, ⋃ k, other i j K M s u v (1/n) l k) ∪
  (⋃ l, ⋃ k, other i j K M s u v (-(1/n)) l k)

theorem fault_meas (i j : Fin n) :
    MeasurableSet (fault i j K M s u v) :=
  (((witness_meas _ _ MeasurableSet.univ).inter (shifted_meas _ _ _ _)).union
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => other_meas _ _ _ _ _)).union
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => other_meas _ _ _ _ _)

theorem fault_bound (i j : Fin n) {U V : ℝ} (hU : 1 ≤ U) (hV : 0 < V)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (s : ℝ) :
    (iid n).real (fault i j K M s (2*U/n) (4*(1/V/n))) ≤
      20736 * U * M^6 * exp (-s) / (V*n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast i.pos
  have hu : 0 ≤ 2*U/n := div_nonneg (by linarith) hn.le
  have hv : 0 ≤ 4*(1/V/n) := by positivity
  have hm : 0 < M := by linarith
  have hp : 0 < U := by linarith
  have hb := other_bound i j hu hv hM hK s
  apply (measureReal_union_le _ _).trans
  apply (add_le_add ((measureReal_union_le _ _).trans (add_le_add
    (own_bound i j hv hM hK s _) (hb _))) (hb _)).trans
  have ha : 1 + 2*(8*U+2)*(4*M) ≤ 81*U*M := by nlinarith
  unfold Insert.cost
  calc
    _ = (1 + 2*(8*U+2)*(4*M)) * K * (256 * M^4 * exp (-s)) / (V*n) := by
      field_simp
      ring
    _ ≤ 81*U*M * M * (256 * M^4 * exp (-s)) / (V*n) := by
      gcongr ?_ * ?_ * _ / _
    _ = _ := by ring

def widthEvent (n E D C P : ℕ) (p : Fin n × Fin n) :=
  fault p.1 p.2 ⌊size n (D+2)⌋₊ (size n (D+2)) (price n C)
    (2*size n E/n) (4*(1/size n P/n))

def widthCount (n E D C P : ℕ) := Insert.total (widthEvent n E D C P)


theorem Scale.width_bound (h : Scale n E) {q : ℕ}
    (large : C + E + 6*D + 13 + q ≤ P) (t : ℝ) :
    t * (iid n).real {X | t ≤ widthCount n E D C P X} ≤ ∫ X, widthCount n E D C P X ∂iid n ∧
    (∫ X, widthCount n E D C P X ∂iid n) ≤ 20736 * scale n / size n q := by
  have hn := h.base.pos
  have hl : 1 ≤ log n := by linarith [h.base.logLarge]
  have hp (a : ℕ) : 0 < size n a := pow_pos (by linarith : 0 < log n) _
  have hs : 0 ≤ scale n := by
    have : 0 < log n := by linarith
    unfold scale root factor
    positivity
  let M := size n (D+2)
  have hm : 1 ≤ M := one_le_pow₀ hl
  have hm' : 0 < M := hp _
  have hu : 1 ≤ size n E := one_le_pow₀ hl
  have he := hp E
  have hv := hp P
  have hk : (⌊M⌋₊:ℝ) ≤ M := Nat.floor_le hm'.le
  obtain ⟨a,b⟩ := total_bound (A:=widthEvent n E D C P)
    (fun _ => fault_meas _ _) (fun _ => fault_bound _ _ hu hv hm hk (price n C)) t
  refine ⟨a,b.trans ?_⟩
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  calc
    _ = 20736 * (n*exp (-price n C)) * size n E * M^6 / size n P := by field_simp
    _ ≤ 20736 * (scale n * log n * size n C) * size n E * M^6 / size n P := by
      gcongr 20736 * ?_ * size n E * M^6 / size n P
      exact h.price_bound C
    _ ≤ _ := by
      rw [div_le_div_iff₀ hv (hp q)]
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl large)
        (show 0 ≤ 20736*scale n by positivity)
      unfold M size
      convert ht using 1
      rw [show C+E+6*D+13+q = 1+C+E+(D+2)*6+q by omega]
      simp only [pow_add,pow_mul,pow_one]
      ring

theorem Scale.width_tail (h : Scale n E) (large : C + E + 6*D + 21 ≤ P) :
    (iid n).real {X | scale n / size n 4 ≤ widthCount n E D C P X} ≤ 20736 / size n 4 := by
  have hl : 0 < log n := by linarith [h.base.logLarge]
  have hn := h.base.pos
  have hs : 0 < scale n := by unfold scale root factor; positivity
  have hp : 0 < size n 4 := pow_pos hl _
  obtain ⟨a,b⟩ := h.width_bound (P:=P) (C:=C) (D:=D) (q:=8) (by omega) (scale n / size n 4)
  apply le_of_mul_le_mul_left _ (div_pos hs hp)
  apply (a.trans b).trans_eq
  rw [show size n 8 = size n 4 * size n 4 by exact pow_add (log n) 4 4]
  ring


variable {X : Sample n} {a : Fin (Pair.joins n+1)} {b : Fin (pieces n E)}

theorem Scale.width_test [NeZero n] (h : Scale n E) (hD : 1 ≤ D)
    (hx : Regular X) (w : Window X (start a) (stop a) (scanLevel n))
    (e : Bin X (X i) (X j)) (tiny : Rate.mass n (X i) (X j) ≤ size n D)
    (high : price n C ≤ excess X (X i) (X j))
    (left : lower E a b ≤ X i) (right : X j ≤ upper E a b)
    (safe : X ∉ widthEvent n E D C P (i,j)) :
    ∀ l k, lower E a b < X l → X l < X k → X k < upper E a b →
      4*(1/size n P/n) ≤ |X k-X l-1/(n:ℝ)| := by
  obtain ⟨ha,hb⟩ := (layout a).inside b
  have hc := (h.small_pair hD w (ha.trans left) (right.trans hb) e tiny).1
  have hw := mem_witness hx (mem_univ (X i)) e (tiny.trans
    (show size n D ≤ size n (D+2) from pow_le_pow_right₀
      (by linarith [h.base.logLarge] : 1 ≤ log n) (by omega))) hc high
  have hi : X i ∈ Icc (lower E a b) (upper E a b) := ⟨left,e.lt.le.trans right⟩
  intro l k h₁ h₂ h₃
  by_contra! hf
  obtain ⟨f,g⟩ := abs_lt.mp hf
  have plus : X ∈ shifted l k (1/n) (4*(1/size n P/n)) :=
    ⟨max_lt (hx.inside k).1 (by linarith),le_min (hx.inside k).2.le (by linarith)⟩
  have minus : X ∈ shifted k l (-(1/n)) (4*(1/size n P/n)) :=
    ⟨max_lt (hx.inside l).1 (by linarith),le_min (hx.inside l).2.le (by linarith)⟩
  apply safe
  by_cases hk : k ∈ ({i,j} : Finset (Fin n))
  · by_cases hl : l ∈ ({i,j} : Finset (Fin n))
    · left; left
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk hl
      rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> first | exact ⟨hw,plus⟩ | linarith [e.lt]
    right
    refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨l,⟨?_,⟨hw.1,mem_univ _,
      h.same_cell hx ⟨(h₁.trans h₂).le,h₃.le⟩ hi⟩,minus⟩,hw⟩⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl ⊢
    exact fun h' => hl (h'.imp_right fun h'' => h''.resolve_right (ne_of_apply_ne X h₂.ne))
  left; right
  refine mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨k,⟨?_,⟨hw.1,mem_univ _,
    h.same_cell hx ⟨h₁.le,(h₂.trans h₃).le⟩ hi⟩,plus⟩,hw⟩⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk ⊢
  exact fun h' => hk (h'.imp_right fun h'' => h''.resolve_right (ne_of_apply_ne X h₂.ne.symm))

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

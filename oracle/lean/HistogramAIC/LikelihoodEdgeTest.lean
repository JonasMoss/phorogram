module
public import HistogramAIC.LikelihoodCollar
import Mathlib.Tactic

/-! All-point edge exceptions for the short motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short


open Rate PoissonGrid MeasureTheory Broad

open Rate.Insert

variable {n E D C P K : ℕ} {u M s : ℝ} {i j k : Fin n} {T : Set ℝ}

def near (k i : Fin n) (T : Set ℝ) (u : ℝ) :=
  {X : Sample n | X k ∈ T ∧ X i ∈ strip (X k) u}

theorem near_meas (k i : Fin n) (hT : MeasurableSet T) (u : ℝ) :
    MeasurableSet (near k i T u) := by
  have hk : Measurable (fun X : Sample n => X k) := measurable_pi_apply _
  have hi : Measurable (fun X : Sample n => X i) := measurable_pi_apply _
  exact (hT.preimage hk).inter ((measurableSet_lt (measurable_const.max (hk.sub_const u)) hi).inter
    (measurableSet_le hi (measurable_const.min (hk.add_const u))))

theorem near_bound (hki : k ≠ i) (hT : MeasurableSet T) (hu : 0 ≤ u) :
    (iid n).real (near k i T u) ≤ linearLaw.real T * (4*u) := by
  have eval (a : Fin n) : MeasurePreserving (Function.eval a) (iid n) linearLaw :=
    measurePreserving_eval _ _
  rw [← (eval k).measureReal_preimage hT.nullMeasurableSet]
  apply slice (S:={k}) (near_meas k i hT u) (hT.preimage (eval k).measurable) (by positivity)
  · intro X Y h
    change X k ∈ T
    simpa [mix] using h.1
  intro X _
  have h := strip_bound (X k) hu
  unfold strip at h
  rw [← (eval i).measureReal_preimage measurableSet_Ioc.nullMeasurableSet] at h
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
  intro Y hY
  change Y i ∈ strip (X k) u
  simpa [mix,hki.symm] using hY.2

def triple (k i j : Fin n) (T : Set ℝ) (u : ℝ) (K : ℕ) (M s : ℝ) :=
  {_X : Sample n | k ≠ i ∧ k ≠ j ∧ i ≠ j} ∩ near k i T u ∩
    witness i j univ K M s ∩ {X | X j ∈ strip (X i) (2*M/n)}

theorem triple_meas (k i j : Fin n) (hT : MeasurableSet T) :
    MeasurableSet (triple k i j T u K M s) := by
  have he : MeasurableSet {X : Sample n | X j ∈ strip (X i) (2*M/n)} := by
    simpa [near] using near_meas i j MeasurableSet.univ (2*M/n)
  exact (((MeasurableSet.const _).inter (near_meas k i hT u)).inter
    (witness_meas _ _ MeasurableSet.univ)).inter he


theorem extend_strip {A G : Set (Sample n)} {S : Finset (Fin n)}
    (hA : MeasurableSet A) (hG : MeasurableSet G) (hu : 0 ≤ u)
    (center : Sample n → ℝ)
    (sub : ∀ X Y, mix S (X,Y) ∈ A → X ∈ G ∧ Y j ∈ strip (center X) u) :
    (iid n).real A ≤ (iid n).real G * (4*u) := by
  apply slice (S:=S) hA hG (by positivity) (fun X Y h => (sub X Y h).1)
  intro X _
  have eval : MeasurePreserving (Function.eval j) (iid n) linearLaw := measurePreserving_eval _ _
  have h := strip_bound (center X) hu
  unfold strip at h
  rw [← eval.measureReal_preimage measurableSet_Ioc.nullMeasurableSet] at h
  exact le_trans (measureReal_mono (fun Y hY => (sub X Y hY).2) (measure_ne_top _ _)) h

theorem triple_bound (k i j : Fin n) (hT : MeasurableSet T) (hu : 0 ≤ u)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (s : ℝ) :
    (iid n).real (triple k i j T u K M s) ≤
      linearLaw.real T * (4*u) * (4*(2*M/n)) * Insert.cost K 3 M s := by
  have hm : 0 < M := by linarith
  rcases (triple k i j T u K M s).eq_empty_or_nonempty with he|⟨Z,hZ⟩
  · rw [he,measureReal_empty]
    unfold Insert.cost
    positivity
  obtain ⟨hki,hkj,hij⟩ := hZ.1.1.1
  let G := near k i T u ∩ {X | X j ∈ strip (X i) (2*M/n)}
  have hG : MeasurableSet G := by
    apply (near_meas k i hT u).inter
    simpa [near] using near_meas i j MeasurableSet.univ (2*M/n)
  have hg : (iid n).real G ≤ (iid n).real (near k i T u) * (4*(2*M/n)) := by
    apply extend_strip (S:={k,i}) (j:=j) hG
      (near_meas _ _ hT _) (by positivity) (fun X => X i)
    intro X Y h
    simpa [G,near,mix,hkj.symm,hij.symm] using h
  refine le_trans (anchored (S:={k,i,j}) (i:=i) (j:=j) (d:=3) (G:=G)
    (by simp) (by simp) hM hK (by simp [hki,hkj,hij]) (triple_meas k i j hT)
    hG ?_ (fun _ hx => hx.1.2.2)) ?_
  · intro X Y h
    exact ⟨by simpa [near,mix] using h.1.1.2,by simpa [mix] using h.2⟩
  exact mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_right
    (near_bound hki hT hu) (by positivity))) (by unfold Insert.cost; positivity)


def edgeEvent (n E D C P : ℕ) (p : Fin n × Fin n × Fin n) :=
  triple p.1 p.2.1 p.2.2 (boundary n E (4*(1/size n P/n))) (2*size n E/n)
    ⌊size n (D+2)⌋₊ (size n (D+2)) (price n C)

def edgeCount (n E D C P : ℕ) := total (edgeEvent n E D C P)

theorem Scale.edge_bound (h : Scale n E) {q : ℕ}
    (large : C + 5*D + 11 + q ≤ P) (t : ℝ) :
    t * (iid n).real {X | t ≤ edgeCount n E D C P X} ≤ ∫ X, edgeCount n E D C P X ∂iid n ∧
    (∫ X, edgeCount n E D C P X ∂iid n) ≤ 16384 * scale n / size n q := by
  have hn := h.base.pos
  have hl : 1 ≤ log n := by linarith [h.base.logLarge]
  have hp (a : ℕ) : 0 < size n a := pow_pos (by linarith : 0 < log n) _
  have hs : 0 ≤ scale n := by
    have : 0 < log n := by linarith
    unfold scale root factor
    positivity
  let M := size n (D+2)
  let U := size n E
  have hm : 1 ≤ M := one_le_pow₀ hl
  have hm' : 0 < M := hp _
  have hu : 0 < U := hp _
  have hv := hp P
  have hk : (⌊M⌋₊:ℝ) ≤ M := Nat.floor_le hm'.le
  have hT := boundary_meas n E (4*(1/size n P/n))
  obtain ⟨a,b⟩ := total_bound (A:=edgeEvent n E D C P)
    (fun p => triple_meas _ _ _ hT)
    (fun p => triple_bound _ _ _ hT (show 0 ≤ 2*U/n by positivity) hm hk (price n C)) t
  refine ⟨a,b.trans ?_⟩
  have hb := h.boundary_mass (show 0 ≤ 4*(1/size n P/n) by positivity)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Insert.cost]
  calc
    _ ≤ (n:ℝ)*(n*n:ℝ) * (n / U * (8*(4*(1/size n P/n))) * (4*(2*U/n)) *
        (4*(2*M/n)) * (M*(2*M)^3*exp (-price n C))) := by gcongr
    _ = 16384 * (n*exp (-price n C)) * M^5 / size n P := by field_simp; ring
    _ ≤ 16384 * (scale n * log n * size n C) * M^5 / size n P := by
      gcongr 16384 * ?_ * M^5 / size n P
      exact h.price_bound C
    _ ≤ _ := by
      rw [div_le_div_iff₀ hv (hp q)]
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl large)
        (show 0 ≤ 16384*scale n by positivity)
      unfold M size
      convert ht using 1
      rw [show C+5*D+11+q = 1+C+(D+2)*5+q by omega]
      simp only [pow_add,pow_mul,pow_one]
      ring


variable {X : Sample n} {a : Fin (Pair.joins n+1)} {b : Fin (pieces n E)}

theorem Scale.same_cell (h : Scale n E) (hx : Regular X)
    (hi : X i ∈ Icc (lower E a b) (upper E a b))
    (hk : X k ∈ Icc (lower E a b) (upper E a b)) :
    X i ∈ strip (X k) (2*size n E/n) := by
  have he : upper E a b-lower E a b < 2*size n E/n := by
    rw [length,lt_div_iff₀ h.base.pos]
    linarith [h.step_bounds.2,h.size_pos]
  exact ⟨max_lt (hx.inside i).1 (by linarith [hi.1,hk.2]),
    le_min (hx.inside i).2.le (by linarith [hi.2,hk.1])⟩

theorem Scale.edge_test [NeZero n] (h : Scale n E) (hD : 1 ≤ D)
    (hx : Regular X) (w : Window X (start a) (stop a) (scanLevel n))
    (e : Bin X (X i) (X j)) (tiny : Rate.mass n (X i) (X j) ≤ size n D)
    (high : price n C ≤ excess X (X i) (X j))
    (left : 7*size n (D+4) ≤ n*(X i-lower E a b))
    (right : 7*size n (D+4) ≤ n*(upper E a b-X j))
    (safe : ∀ k, X ∉ edgeEvent n E D C P (k,i,j)) :
    ∀ k, X k ∈ Icc (lower E a b) (upper E a b) →
      4*(1/size n P/n) ≤ min (X k-lower E a b) (upper E a b-X k) := by
  have hn := h.base.pos
  have hl : 1 ≤ log n := by linarith [h.base.logLarge]
  have hc : 1 ≤ size n (D+4) := one_le_pow₀ hl
  have hv : 1 ≤ size n P := one_le_pow₀ hl
  let v := 4*(1/size n P/n)
  have he : v * n ≤ 4 := by
    unfold v
    rw [mul_assoc,div_mul_cancel₀ _ hn.ne']
    linarith [one_div_le_one_div_of_le zero_lt_one hv]
  have hp : 0 < v := by
    have : 0 < size n P := by linarith
    unfold v
    positivity
  have h₁ : v ≤ X i-lower E a b := le_of_mul_le_mul_right (by linarith) hn
  have h₂ : v ≤ upper E a b-X j := le_of_mul_le_mul_right (by linarith) hn
  have hi : X i ∈ Icc (lower E a b) (upper E a b) := ⟨by linarith,by linarith [e.lt]⟩
  intro k hk
  by_contra! hbad
  change min _ _ < v at hbad
  have hki : k ≠ i := by
    rintro rfl
    exact (not_lt_of_ge (le_min h₁ (by linarith [e.lt]))) hbad
  have hkj : k ≠ j := by
    rintro rfl
    exact (not_lt_of_ge (le_min (by linarith [e.lt]) h₂)) hbad
  have hb : X k ∈ boundary n E v := by
    refine mem_iUnion.mpr ⟨(a,b),?_⟩
    rcases min_lt_iff.mp hbad with h'|h'
    · left
      exact ⟨max_lt (hx.inside k).1 (by dsimp; linarith [hk.1]),
        le_min (hx.inside k).2.le (by dsimp; linarith)⟩
    right
    exact ⟨max_lt (hx.inside k).1 (by dsimp; linarith),
      le_min (hx.inside k).2.le (by dsimp; linarith [hk.2])⟩
  obtain ⟨ha,hb'⟩ := (layout a).inside b
  have hr : X j ≤ stop a := by linarith
  have hc' := (h.small_pair hD w (ha.trans hi.1) hr e tiny).1
  have hw := mem_witness hx (mem_univ (X i)) e (tiny.trans
    (show size n D ≤ size n (D+2) from pow_le_pow_right₀ hl (by omega))) hc' high
  apply safe k
  refine ⟨⟨⟨⟨hki,hkj,ne_of_apply_ne X e.lt.ne⟩,hb,h.same_cell hx hi hk⟩,hw⟩,?_,hw.1.2.2.2⟩
  have hm : 0 < size n (D+2) := pow_pos (by linarith : 0 < log n) _
  exact max_lt (hx.inside j).1 ((sub_lt_self _ (by positivity)).trans e.lt)

theorem Scale.edge_tail (h : Scale n E) (large : C + 5*D + 19 ≤ P) :
    (iid n).real {X | scale n / size n 4 ≤ edgeCount n E D C P X} ≤ 16384 / size n 4 := by
  have hl : 0 < log n := by linarith [h.base.logLarge]
  have hn := h.base.pos
  have hs : 0 < scale n := by unfold scale root factor; positivity
  have hp : 0 < size n 4 := pow_pos hl _
  obtain ⟨a,b⟩ := h.edge_bound (P:=P) (C:=C) (D:=D) (q:=8) (by omega) (scale n / size n 4)
  apply le_of_mul_le_mul_left _ (div_pos hs hp)
  apply (a.trans b).trans_eq
  rw [show size n 8 = size n 4 * size n 4 by exact pow_add (log n) 4 4]
  ring


/-- Project an exceptional tuple onto the pair that it spoils. -/
theorem projection_le {α β : Type} [Fintype α] [Fintype β]
    (A : α × β → Set (Sample n)) (X : Sample n) :
    total (fun p : β => ⋃ k, A (k,p)) X ≤ total A X := by
  unfold Insert.total
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  have hn (k : α) (_ : k ∈ Finset.univ) :
      0 ≤ (A (k,p)).indicator (fun _ => (1:ℝ)) X := indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h : X ∈ ⋃ k, A (k,p)
  · rw [indicator_of_mem h]
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact le_trans (indicator_of_mem hk (fun _ => (1:ℝ))).symm.le
      (Finset.single_le_sum hn (Finset.mem_univ k))
  rw [indicator_of_notMem h]
  exact Finset.sum_nonneg hn

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

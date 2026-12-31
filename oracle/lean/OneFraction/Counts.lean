import TwoNormal.PinBClt
import SharpRisk.MassVar
import Mathlib.Tactic

/-! # The counts of a sample in a fixed hierarchy of bins

Every bin [l,r) is cut at one prescribed point. Given the number of observations in a bin, the
number in its left part is binomial, and what happens in the two parts is independent. `seen_mean`
states this for all counts down to a fixed depth at once. The proof adds one observation at a
time. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.OneFraction
open TwoNormal

/-- Where the bin [l,r) is cut, when F l r is the share that goes to the left. -/
def cut (F : ℝ → ℝ → ℝ) (l r : ℝ) : ℝ := l + F l r*(r-l)

/-- The counts in the 2^j bins at depth j. -/
def CT : ℕ → Type
  | 0 => ℕ
  | j+1 => CT j × CT j

/-- The number of observations. -/
def tot : (j : ℕ) → CT j → ℕ
  | 0, k => k
  | j+1, (x, y) => tot j x + tot j y

/-- The number of observations in a set. -/
def num {n : ℕ} (X : Fin n → ℝ) (S : Set ℝ) : ℕ := (inside X S).card

/-- The counts of the sample X below the bin [l,r). -/
def seen (F : ℝ → ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : (j : ℕ) → ℝ → ℝ → CT j
  | 0, l, r => num X (Ico l r)
  | j+1, l, r => (seen F X j l (cut F l r), seen F X j (cut F l r) r)

/-- The mean of Φ when N observations fall in the bin [l,r) and each cut splits them at random. The
share of the left part is q l r. -/
def op (F q : ℝ → ℝ → ℝ) : (j : ℕ) → ℝ → ℝ → ℕ → (CT j → ℝ) → ℝ
  | 0, _, _, N, Φ => Φ N
  | j+1, l, r, N, Φ => binMean (q l r) N fun a =>
      op F q j l (cut F l r) a fun x => op F q j (cut F l r) r (N-a) fun y => Φ (x, y)

/-- Add one observation at random. -/
def addOne (F q : ℝ → ℝ → ℝ) : (j : ℕ) → ℝ → ℝ → (CT j → ℝ) → CT j → ℝ
  | 0, _, _, Φ => fun k => Φ (Nat.succ k)
  | j+1, l, r, Φ => fun p =>
      q l r * addOne F q j l (cut F l r) (fun x => Φ (x, p.2)) p.1 +
      (1 - q l r) * addOne F q j (cut F l r) r (fun y => Φ (p.1, y)) p.2

variable {F q : ℝ → ℝ → ℝ} {j N : ℕ} {l r : ℝ}

theorem op_add (j : ℕ) (l r : ℝ) (N : ℕ) (Φ Ψ : CT j → ℝ) :
    op F q j l r N (fun x => Φ x + Ψ x) = op F q j l r N Φ + op F q j l r N Ψ := by
  induction j generalizing l r N with
  | zero => rfl
  | succ j ih => simp only [op, ih, binMean_add]

theorem op_smul (j : ℕ) (l r : ℝ) (N : ℕ) (c : ℝ) (Φ : CT j → ℝ) :
    op F q j l r N (fun x => c * Φ x) = c * op F q j l r N Φ := by
  induction j generalizing l r N with
  | zero => rfl
  | succ j ih =>
    simp only [op, ih]
    exact binMean_smul _ _ c _

theorem op_const (j : ℕ) (l r : ℝ) (N : ℕ) (c : ℝ) : op F q j l r N (fun _ => c) = c := by
  induction j generalizing l r N with
  | zero => rfl
  | succ j ih => simp only [op, ih, binMean_const]

/-- `addOne` commutes with linear maps. -/
theorem addOne_comm {β : Type} (V : (β → ℝ) → ℝ)
    (ha : ∀ f g, V (fun y => f y + g y) = V f + V g) (hs : ∀ (c : ℝ) f, V (fun y => c * f y) = c * V f)
    (j : ℕ) (l r : ℝ) (Φ : CT j → β → ℝ) (x : CT j) :
    addOne F q j l r (fun x => V (Φ x)) x = V fun y => addOne F q j l r (fun x => Φ x y) x := by
  induction j generalizing l r with
  | zero => rfl
  | succ j ih =>
    simp only [addOne]
    rw [ih, ih, ha, hs, hs]

theorem op_succ (j : ℕ) (l r : ℝ) (N : ℕ) (Φ : CT j → ℝ) (h0 : ∀ l r, 0 ≤ q l r ∧ q l r ≤ 1) :
    op F q j l r (N+1) Φ = op F q j l r N (addOne F q j l r Φ) := by
  induction j generalizing l r N with
  | zero => rfl
  | succ j ih =>
    simp only [op, addOne]
    rw [binMean_succ]
    have e1 : binMean (q l r) N (fun a => op F q j l (cut F l r) a fun x =>
        op F q j (cut F l r) r (N+1-a) fun y => Φ (x, y)) =
        binMean (q l r) N fun a => op F q j l (cut F l r) a fun x =>
          op F q j (cut F l r) r (N-a) (addOne F q j (cut F l r) r fun y => Φ (x, y)) := by
      refine binMean_congr (h0 l r).1 (h0 l r).2 N fun a ha => ?_
      rw [Nat.sub_add_comm ha]
      simp only [ih]
    have e2 : (fun a => op F q j l (cut F l r) (a+1) fun x =>
        op F q j (cut F l r) r (N+1-(a+1)) fun y => Φ (x, y)) =
        fun a => op F q j l (cut F l r) a fun x => op F q j (cut F l r) r (N-a) fun y =>
          addOne F q j l (cut F l r) (fun x => Φ (x, y)) x := by
      funext a
      rw [ih, Nat.add_sub_add_right]
      congr 1; funext x
      exact addOne_comm _ (op_add j _ _ _) (op_smul j _ _ _) j _ _ (fun x y => Φ (x, y)) x
    rw [e1, e2, ← binMean_smul, ← binMean_smul, ← binMean_add]
    congr 1; funext a
    simp only [op_add, op_smul, smul_eq_mul]
    ring

theorem num_cons {n : ℕ} (x : ℝ) (X : Fin n → ℝ) (S : Set ℝ) [Decidable (x ∈ S)] :
    num (Fin.cons x X : Fin (n+1) → ℝ) S = num X S + if x ∈ S then 1 else 0 := by
  classical
  unfold num inside
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact add_comm _ _

/-- A bin is cut inside, at every depth. -/
structure Proper (F : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ l r, 0 < F l r
  lt : ∀ l r, F l r < 1

theorem Proper.mem (hF : Proper F) (h : l < r) : l < cut F l r ∧ cut F l r < r := by
  have := sub_pos.2 h
  have a := hF.pos l r
  have b := hF.lt l r
  unfold cut
  constructor <;> nlinarith

theorem seen_out (hF : Proper F) {n : ℕ} (X : Fin n → ℝ) {x : ℝ} (j : ℕ) {l r : ℝ} (h : l < r)
    (hx : x ∉ Ico l r) : seen F (Fin.cons x X : Fin (n+1) → ℝ) j l r = seen F X j l r := by
  classical
  induction j generalizing l r with
  | zero => simp only [seen]; rw [num_cons, ite_eq_right hx]; exact Nat.add_zero _
  | succ j ih =>
    obtain ⟨h1, h2⟩ := hF.mem h
    simp only [seen]
    rw [ih h1 fun a => hx ⟨a.1, a.2.trans h2⟩, ih h2 fun a => hx ⟨h1.le.trans a.1, a.2⟩]

instance (j : ℕ) : MeasurableSpace (CT j) := ⊤
instance (j : ℕ) : DiscreteMeasurableSpace (CT j) := ⟨fun _ => trivial⟩
instance (j : ℕ) : Countable (CT j) := by
  induction j with
  | zero => exact inferInstanceAs (Countable ℕ)
  | succ j ih => exact inferInstanceAs (Countable (CT j × CT j))

theorem num_meas {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S) : Measurable fun X : Fin n → ℝ => num X S :=
  measurable_card hS

theorem seen_meas {n : ℕ} (j : ℕ) (l r : ℝ) : Measurable fun X : Fin n → ℝ => seen F X j l r := by
  induction j generalizing l r with
  | zero => exact num_meas measurableSet_Ico
  | succ j ih =>
    refine measurable_to_countable' fun p => ?_
    have e : (fun X : Fin n → ℝ => seen F X (j+1) l r) ⁻¹' {p} =
        (fun X : Fin n → ℝ => seen F X j l (cut F l r)) ⁻¹' {p.1} ∩
        (fun X : Fin n → ℝ => seen F X j (cut F l r) r) ⁻¹' {p.2} := by
      ext X; exact Prod.ext_iff
    rw [e]
    exact (ih _ _ trivial).inter (ih _ _ trivial)

/-- The largest value of Φ at counts with at most n observations. The counts of a sample take
finitely many values, so every function of them is integrable. -/
theorem seen_bound {n : ℕ} (j : ℕ) (l r : ℝ) (Φ : CT j → ℝ) :
    ∃ C, ∀ X : Fin n → ℝ, |Φ (seen F X j l r)| ≤ C := by
  have hf (j : ℕ) (l r : ℝ) : (range fun X : Fin n → ℝ => seen F X j l r).Finite := by
    induction j generalizing l r with
    | zero =>
      refine (Finset.finite_toSet (Finset.range (n+1))).subset ?_
      rintro _ ⟨X, rfl⟩
      have h : (inside X (Ico l r)).card ≤ n := by simpa using (inside X (Ico l r)).card_le_univ
      simp only [Finset.coe_range]
      exact Nat.lt_succ_of_le h
    | succ j ih =>
      refine ((ih l (cut F l r)).prod (ih (cut F l r) r)).subset ?_
      rintro _ ⟨X, rfl⟩
      exact ⟨⟨X, rfl⟩, ⟨X, rfl⟩⟩
  obtain ⟨C, hC⟩ := ((hf j l r).image fun x => |Φ x|).bddAbove
  exact ⟨C, fun X => hC ⟨_, ⟨X, rfl⟩, rfl⟩⟩

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem seen_int {n : ℕ} (j : ℕ) (l r : ℝ) (Φ : CT j → ℝ) :
    Integrable (fun X => Φ (seen F X j l r)) (iidLaw μ n) := by
  obtain ⟨C, hC⟩ := seen_bound (F := F) (n := n) j l r Φ
  exact (integrable_const C).mono' ((measurable_of_countable Φ).comp (seen_meas j l r)).aestronglyMeasurable
    (ae_of_all _ hC)

/-- One observation in the bin [l,r) moves down the hierarchy like `addOne`. -/
theorem one_mean (hF : Proper F) {n : ℕ} (X : Fin n → ℝ) (j : ℕ) {l r : ℝ} (h : l < r) (h0 : 0 ≤ l) (h1 : r ≤ 1)
    (hq : ∀ l r, 0 ≤ l → l < r → r ≤ 1 → μ.real (Ico l (cut F l r)) = q l r * μ.real (Ico l r) ∧
      μ.real (Ico (cut F l r) r) = (1 - q l r) * μ.real (Ico l r)) (Φ : CT j → ℝ) :
    ∫ x in Ico l r, Φ (seen F (Fin.cons x X : Fin (n+1) → ℝ) j l r) ∂μ =
      μ.real (Ico l r) * addOne F q j l r Φ (seen F X j l r) := by
  classical
  induction j generalizing l r with
  | zero =>
    rw [setIntegral_congr_fun (g := fun _ => Φ (Nat.succ (num X (Ico l r)))) measurableSet_Ico
      fun x hx => ?_, setIntegral_const, smul_eq_mul]
    · rfl
    · simp only [seen]; rw [num_cons, ite_eq_left hx]
  | succ j ih =>
    obtain ⟨k1, k2⟩ := hF.mem h
    obtain ⟨q1, q2⟩ := hq l r h0 h h1
    have a := ih k1 h0 (k2.le.trans h1) fun x => Φ (x, seen F X j (cut F l r) r)
    have b := ih k2 (h0.trans k1.le) h1 fun y => Φ (seen F X j l (cut F l r), y)
    have m (j : ℕ) (l r : ℝ) (Ψ : CT j → ℝ) :
        Integrable (fun x : ℝ => Ψ (seen F (Fin.cons x X : Fin (n+1) → ℝ) j l r)) μ := by
      obtain ⟨C, hC⟩ := seen_bound (F := F) (n := n+1) j l r Ψ
      refine (integrable_const C).mono' ?_ (ae_of_all _ fun x => hC _)
      refine ((measurable_of_countable Ψ).comp ((seen_meas j l r).comp ?_)).aestronglyMeasurable
      refine Measurable.of_eval fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using measurable_id'
      · simp
    rw [← Ico_union_Ico_eq_Ico k1.le k2.le, setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
      (m (j+1) l r Φ).integrableOn (m (j+1) l r Φ).integrableOn, Ico_union_Ico_eq_Ico k1.le k2.le]
    have e1 : ∫ x in Ico l (cut F l r), Φ (seen F (Fin.cons x X : Fin (n+1) → ℝ) (j+1) l r) ∂μ =
        ∫ x in Ico l (cut F l r), Φ (seen F (Fin.cons x X : Fin (n+1) → ℝ) j l (cut F l r),
          seen F X j (cut F l r) r) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      simp only [seen]
      rw [seen_out hF X j k2 fun a => absurd hx.2 (not_lt.2 a.1)]
    have e2 : ∫ x in Ico (cut F l r) r, Φ (seen F (Fin.cons x X : Fin (n+1) → ℝ) (j+1) l r) ∂μ =
        ∫ x in Ico (cut F l r) r, Φ (seen F X j l (cut F l r),
          seen F (Fin.cons x X : Fin (n+1) → ℝ) j (cut F l r) r) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      simp only [seen]
      rw [seen_out hF X j k1 fun a => absurd a.2 (not_lt.2 hx.1)]
    rw [e1, e2, a, b, q1, q2]
    simp only [addOne, seen]
    ring

theorem cons_mean {n : ℕ} (H : (Fin (n+1) → ℝ) → ℝ) (hH : Integrable H (iidLaw μ (n+1))) :
    ∫ X, H X ∂iidLaw μ (n+1) = ∫ X, ∫ x, H (Fin.cons x X) ∂μ ∂iidLaw μ n := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have e : ∀ p : ℝ × (Fin n → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p =
      Fin.cons p.1 p.2 := fun p => by simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have h1 := h.integral_comp' H
  have h2 : Integrable (fun p : ℝ × (Fin n → ℝ) => H (Fin.cons p.1 p.2)) (μ.prod (iidLaw μ n)) := by
    have := (h.integrable_comp hH.aestronglyMeasurable).2 hH
    exact this.congr (ae_of_all _ fun p => by simp only [Function.comp, e])
  simp only [e] at h1
  rw [iidLaw, ← h1]
  exact integral_prod_symm _ h2

/-- **The law of all counts below a bin.** -/
theorem seen_mean (hF : Proper F) (j : ℕ) {l r : ℝ} (h : l < r) (h0 : 0 ≤ l) (h1 : r ≤ 1)
    (hq : ∀ l r, 0 ≤ l → l < r → r ≤ 1 → μ.real (Ico l (cut F l r)) = q l r * μ.real (Ico l r) ∧
      μ.real (Ico (cut F l r) r) = (1 - q l r) * μ.real (Ico l r))
    (hq1 : ∀ l r, 0 ≤ q l r ∧ q l r ≤ 1) (n : ℕ) (Φ : CT j → ℝ) :
    ∫ X, Φ (seen F X j l r) ∂iidLaw μ n =
      binMean (μ.real (Ico l r)) n fun N => op F q j l r N Φ := by
  have base (j : ℕ) (l r : ℝ) (X : Fin 0 → ℝ) (Φ : CT j → ℝ) : Φ (seen F X j l r) = op F q j l r 0 Φ := by
    induction j generalizing l r with
    | zero => simp [seen, op, num, inside]
    | succ j ih =>
      simp only [op, seen, binMean]
      rw [Nat.sub_zero, ← ih, ← ih]
  induction n generalizing Φ with
  | zero =>
    simp only [binMean, base j l r _ Φ, integral_const, probReal_univ, one_smul]
  | succ n ih =>
    rw [cons_mean _ (seen_int j l r Φ), binMean_succ]
    have e (X : Fin n → ℝ) : ∫ x, Φ (seen F (Fin.cons x X : Fin (n+1) → ℝ) j l r) ∂μ =
        μ.real (Ico l r) * addOne F q j l r Φ (seen F X j l r) +
          (1 - μ.real (Ico l r)) * Φ (seen F X j l r) := by
      have i : Integrable (fun x : ℝ => Φ (seen F (Fin.cons x X : Fin (n+1) → ℝ) j l r)) μ := by
        obtain ⟨C, hC⟩ := seen_bound (F := F) (n := n+1) j l r Φ
        refine (integrable_const C).mono' ?_ (ae_of_all _ fun x => hC _)
        refine ((measurable_of_countable Φ).comp ((seen_meas j l r).comp ?_)).aestronglyMeasurable
        refine Measurable.of_eval fun i => ?_
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using measurable_id'
        · simp
      rw [← integral_add_compl (measurableSet_Ico (a := l) (b := r)) i, one_mean hF X j h h0 h1 hq,
        setIntegral_congr_fun (g := fun _ => Φ (seen F X j l r)) measurableSet_Ico.compl
          fun x hx => by simp only [seen_out hF X j h hx], setIntegral_const, smul_eq_mul,
        measureReal_compl measurableSet_Ico, probReal_univ]
    simp only [e]
    rw [integral_add ((seen_int j l r _).const_mul _) ((seen_int j l r _).const_mul _),
      integral_const_mul, integral_const_mul, ih, ih, smul_eq_mul, smul_eq_mul]
    simp only [op_succ j l r _ Φ hq1]
    ring

/-- `op` does not see counts with another total. -/
theorem op_mono (h0 : ∀ l r, 0 ≤ q l r ∧ q l r ≤ 1) (j : ℕ) (l r : ℝ) (N : ℕ) {Φ Ψ : CT j → ℝ}
    (h : ∀ x, tot j x = N → Φ x ≤ Ψ x) : op F q j l r N Φ ≤ op F q j l r N Ψ := by
  induction j generalizing l r N with
  | zero => exact h N rfl
  | succ j ih =>
    refine binMean_mono (h0 l r).1 (h0 l r).2 N fun a ha => ih _ _ _ fun x hx => ih _ _ _ fun y hy => h _ ?_
    simp only [tot]; omega

theorem op_congr (h0 : ∀ l r, 0 ≤ q l r ∧ q l r ≤ 1) (j : ℕ) (l r : ℝ) (N : ℕ) {Φ Ψ : CT j → ℝ}
    (h : ∀ x, tot j x = N → Φ x = Ψ x) : op F q j l r N Φ = op F q j l r N Ψ :=
  le_antisymm (op_mono h0 j l r N fun x hx => (h x hx).le) (op_mono h0 j l r N fun x hx => (h x hx).ge)

/-- The total of the counts is the count of the whole bin. -/
theorem tot_seen (hF : Proper F) {n : ℕ} (X : Fin n → ℝ) (j : ℕ) {l r : ℝ} (h : l < r) :
    tot j (seen F X j l r) = num X (Ico l r) := by
  classical
  induction j generalizing l r with
  | zero => rfl
  | succ j ih =>
    obtain ⟨k1, k2⟩ := hF.mem h
    simp only [seen, tot]
    rw [ih k1, ih k2]
    unfold num
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i
      simp only [Finset.mem_union, mem_inside]
      rw [← mem_union, Ico_union_Ico_eq_Ico k1.le k2.le]
    · refine Finset.disjoint_left.2 fun i a b => ?_
      exact absurd (mem_inside.1 a).2 (not_lt.2 (mem_inside.1 b).1)

end OracleCount.OneFraction

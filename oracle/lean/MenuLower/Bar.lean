module

public import SharpRisk.BlockLimit

/-! # Least cost of the chains through a set of allowed points

`barCost A m c` is the cost c, with a penalty for every step that ends outside A. The penalty is
the cost of the single step from 0 to m, so a least cost chain has no use for a forbidden point. All
facts on `opt` stay available for the new cost. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open SharpRisk

/-- The cost c with a penalty for steps to a point outside A. -/
def barCost (A : Finset ℕ) (m : ℕ) (c : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  c i j + if j ∈ A then 0 else c 0 m

variable {A : Finset ℕ} {m i j : ℕ} {c c' : ℕ → ℕ → ℝ}

theorem barCost_mem (h : j ∈ A) : barCost A m c i j = c i j := by simp [barCost, h]

/-- One more step to an allowed point. -/
theorem bar_step (hj : j ∈ A) (h : i < j) :
    opt (barCost A m c) j ≤ opt (barCost A m c) i + c i j := by
  rw [← barCost_mem (m := m) (c := c) (i := i) hj]; exact opt_le _ h

theorem barCost_nonneg (hm : 0 < m) (hc : ∀ i j, i < j → 0 ≤ c i j) (h : i < j) :
    0 ≤ barCost A m c i j := by
  have h1 := hc i j h
  have h2 := hc 0 m hm
  unfold barCost; split_ifs <;> linarith

theorem bar_nonneg (hm : 0 < m) (hc : ∀ i j, i < j → 0 ≤ c i j) (j : ℕ) :
    0 ≤ opt (barCost A m c) j := opt_nonneg (fun _ _ h => barCost_nonneg hm hc h) j

theorem bar_le_one (hm : 0 < m) (hA : m ∈ A) : opt (barCost A m c) m ≤ c 0 m := by
  simpa [opt_zero] using bar_step (c := c) (m := m) hA hm

/-- A function that grows at most by the cost along steps between allowed points is a lower
bound for the least cost. -/
theorem le_bar {Φ : ℕ → ℝ} (hm : 0 < m) (hA : m ∈ A) (hc : ∀ i j, i < j → 0 ≤ c i j)
    (h0 : Φ 0 ≤ 0)
    (h : ∀ i j, i < j → j ≤ m → (i = 0 ∨ i ∈ A) → j ∈ A → Φ j ≤ Φ i + c i j) :
    Φ m ≤ opt (barCost A m c) m := by
  have key : ∀ j ≤ m, c 0 m ≤ opt (barCost A m c) j ∨
      ((j = 0 ∨ j ∈ A) ∧ Φ j ≤ opt (barCost A m c) j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Or.inr ⟨Or.inl rfl, by rwa [opt_zero]⟩
      · obtain ⟨i, hi, he⟩ := opt_eq (barCost A m c) hj0
        have p1 := hc i j hi
        have p2 := bar_nonneg (A := A) hm hc i
        rw [he]
        by_cases hjA : j ∈ A
        · rw [barCost_mem hjA]
          rcases ih i hi (by omega) with h1 | ⟨h1, h2⟩
          · exact Or.inl (by linarith)
          · exact Or.inr ⟨Or.inr hjA, by linarith [h i j hi hj h1 hjA]⟩
        · left
          simp only [barCost, hjA, ite_false]; linarith
  rcases key m le_rfl with h1 | h1
  · exact (h 0 m hm le_rfl (Or.inl rfl) hA).trans (by linarith)
  · exact h1.2

theorem bar_congr (h : ∀ i j, i < j → j ≤ m → c i j = c' i j) :
    opt (barCost A m c) m = opt (barCost A m c') m := by
  refine opt_congr fun i j hi hj => ?_
  rw [barCost, barCost, h i j hi hj, h 0 m (by omega) le_rfl]

theorem bar_smul (c : ℕ → ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (A : Finset ℕ) (m : ℕ) :
    opt (barCost A m fun i j => r * c i j) m = r * opt (barCost A m c) m := by
  rw [← opt_smul _ hr]
  refine opt_congr fun i j _ _ => ?_
  unfold barCost; split_ifs <;> ring

/-- The least cost is Lipschitz in the costs. -/
theorem bar_lip (c c' : ℕ → ℕ → ℝ) (A : Finset ℕ) (m : ℕ) :
    |opt (barCost A m c) m - opt (barCost A m c') m| ≤
      ∑ p ∈ (Finset.range (m+1) ×ˢ Finset.range (m+1)).filter (fun p => p.1 < p.2),
        (|c p.1 p.2 - c' p.1 p.2| + |c 0 m - c' 0 m|) := by
  refine (opt_lip_lt _ _ m).trans (Finset.sum_le_sum fun p _ => ?_)
  unfold barCost
  split_ifs
  · simp
  · rw [add_sub_add_comm]; exact abs_add_le _ _

theorem bar_continuous {E : Type*} [TopologicalSpace E] {c : E → ℕ → ℕ → ℝ}
    (h : ∀ i j, Continuous fun x => c x i j) (A : Finset ℕ) (m : ℕ) :
    Continuous fun x => opt (barCost A m (c x)) m := by
  refine opt_continuous (c := fun x => barCost A m (c x)) (fun i j => ?_) m
  unfold barCost
  exact (h i j).add (by split_ifs <;> [exact continuous_const; exact h 0 m])

/-- Least scaled loss on block J over the chains through A. -/
def barBlock (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N m J : ℕ) (A : Finset ℕ) : ℝ :=
  opt (barCost A m (blockCost f X N m J)) m

/-! ### The Gaussian model -/

/-- Mean least cost in the Gaussian model over the chains through A. -/
def barRisk (A : Finset ℕ) (a b δ : ℝ) (m : ℕ) : ℝ :=
  ∫ g, opt (barCost A m (modelCost a b δ g)) m ∂gaussLaw

theorem barModel_int (hm : 0 < m) (hA : m ∈ A) (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    Integrable (fun g => opt (barCost A m (modelCost a b δ g)) m) gaussLaw := by
  refine (modelCost_integrable a b δ 0 m).mono'
    (bar_continuous (fun i j => by unfold modelCost; fun_prop) A m).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (bar_nonneg hm (fun _ _ h => modelCost_nonneg hb hδ g h) m)]
  exact bar_le_one hm hA

theorem barRisk_nonneg (hm : 0 < m) (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    0 ≤ barRisk A a b δ m :=
  integral_nonneg fun g => bar_nonneg hm (fun _ _ h => modelCost_nonneg hb hδ g h) m

theorem barRisk_scale {a b t : ℝ} (hb : 0 ≤ b) (h : b*t^3 = a^2) (A : Finset ℕ) (δ : ℝ) (m : ℕ) :
    barRisk A a b δ m = b * barRisk A 1 1 (t*δ) m := by
  rw [barRisk, barRisk, ← integral_const_mul]
  congr 1
  ext g
  rw [← bar_smul _ hb]
  congr 2
  ext i j
  simp only [modelCost]
  rw [← h]; ring

/-- Allowed points only make the least cost larger. -/
theorem modelRisk_le_bar (hm : 0 < m) (hA : m ∈ A) (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    modelRisk a b δ m ≤ barRisk A a b δ m := by
  refine integral_mono (modelOpt_integrable a b δ m) (barModel_int hm hA a hb hδ) fun g => ?_
  refine opt_mono fun i j _ _ => ?_
  have := modelCost_nonneg (a := a) hb hδ g hm
  unfold barCost; split_ifs <;> linarith

end OracleCount.MenuLower

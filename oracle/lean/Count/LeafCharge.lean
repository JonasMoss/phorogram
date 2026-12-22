module

public import Count.JointTube

/-! Count selected jumps on a single normalized leaf. Jumps in the tube
are charged directly. For other jumps stop at the first exit and charge
the elapsed time and the variation of the fitted curve. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {ε Q : ℝ} {τ : Finset ℝ} {u : ℝ → ℝ} {s : Finset ℝ} {l : ℝ → ℝ}

private theorem leaf_exit {a t : ℝ} (he : 0 < ε) (hu : HasEnergyOn u 0 1 1)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1)
    (hz : preState ε τ a = u a) (hgap : ∀ x ∈ τ, x < t → x < a)
    (hf : ε < |preState ε τ t - u t|) :
    ∃ y ∈ Ioc a t, ε ≤
      (∫ x in a..y, if |preState ε τ x - u x| ≤ ε then (1:ℝ) else 0) / ε +
      |u y - u a| := by
  have hline (x : ℝ) (hx : x ∈ Icc a t) : preState ε τ x = u a - (x-a)/ε := by
    rw [← hz, preState, preState]
    have eq (z : ℝ) (hz : z ∈ τ) : z < x ↔ z < a :=
      ⟨fun h => hgap z hz (h.trans_le hx.2), fun h => h.trans_le hx.1⟩
    rw [Finset.sum_congr rfl (fun z hz => if_congr (eq z hz) rfl rfl)]
    ring
  let E := {x | x ∈ Icc a t ∧ ε ≤ |preState ε τ x - u x|}
  have hc : ContinuousOn (preState ε τ) (Icc a t) :=
    (show Continuous (fun x => u a - (x-a)/ε) by fun_prop).continuousOn.congr
      (fun x hx => hline x hx)
  have hcE : IsClosed E := isClosed_Icc.isClosed_le continuousOn_const
    (hc.sub (hu.continuousOn.mono (Icc_subset_Icc ha ht))).abs
  obtain ⟨y,hy⟩ := (isCompact_Icc.of_isClosed_subset hcE
    (show E ⊆ Icc a t from fun _ h => h.1)).exists_isLeast ⟨t, ⟨hat,le_rfl⟩, hf.le⟩
  have hy' : a < y := hy.1.1.1.lt_of_ne fun h => by
    have h0 := hy.1.2
    rw [← h, hz, sub_self, abs_zero] at h0
    exact he.not_ge h0
  refine ⟨y, ⟨hy',hy.1.1.2⟩, ?_⟩
  have hi : EqOn (fun x => if |preState ε τ x - u x| ≤ ε then (1:ℝ) else 0)
      (fun _ => 1) (uIoo a y) := by
    rw [uIoo_of_le hy'.le]
    intro x hx
    apply ite_eq_left
    exact le_of_not_gt fun h => hx.2.not_ge (hy.2
      (show x ∈ E from ⟨⟨hx.1.le, hx.2.le.trans hy.1.1.2⟩, h.le⟩))
  rw [intervalIntegral.integral_congr_uIoo hi, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  refine hy.1.2.trans ((abs_sub_le _ (u a) _).trans ?_)
  rw [hline y hy.1.1, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hy'.le) he.le), abs_sub_comm (u a)]

/-- On one normalized leaf, every selected jump has a preceding gap
which starts with the fitted curve equal to the state. Distinct gaps
can touch but have disjoint interiors. -/
theorem leaf_charge (he : 0 < ε) (hu : HasEnergyOn u 0 1 1)
    (hq : tubeMass ε τ u ε ≤ Q*ε) (hs : s ⊆ τ) (hr : ∀ t ∈ s, t ≤ 1)
    (hl : ∀ t ∈ s, 0 ≤ l t ∧ l t ≤ t)
    (hd : ∀ t ∈ s, ∀ t' ∈ s, t < t' → t ≤ l t')
    (hz : ∀ t ∈ s, preState ε τ (l t) = u (l t))
    (hgap : ∀ t ∈ s, ∀ x ∈ τ, x < t → x < l t) :
    (s.card:ℝ) * ε ≤ Q + 1 := by
  let p := fun t => |preState ε τ t - u t| ≤ ε
  let far := s.filter fun t => ¬ p t
  let H := fun x => if |preState ε τ x - u x| ≤ ε then (1:ℝ) else 0
  have mem (t : ↥far) : t.val ∈ s := (Finset.mem_filter.mp t.property).1
  have exits (t : ↥far) : ∃ y ∈ Ioc (l t.val) t.val,
      ε ≤ (∫ x in l t.val..y, H x) / ε + |u y - u (l t.val)| :=
    leaf_exit he hu (hl _ (mem t)).1 (hl _ (mem t)).2 (hr _ (mem t))
      (hz _ (mem t)) (hgap _ (mem t)) (lt_of_not_ge (Finset.mem_filter.mp t.property).2)
  choose y hy hc using exits
  have dis : DisjointIntervals 0 1 (fun t : ↥far => l t.val) y := by
    refine ⟨fun t => (hl _ (mem t)).1, fun t => (hy t).1,
      fun t => (hy t).2.trans (hr _ (mem t)), ?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Subtype.ext h)) with h | h
    · exact Or.inl ((hy i).2.trans (hd _ (mem i) _ (mem j) h))
    · exact Or.inr ((hy j).2.trans (hd _ (mem j) _ (mem i) h))
  have htime := dis.sum_integral_le zero_le_one (g := H) (tubeTime_integral hu ε ε τ).1
    (fun x => by unfold H; split <;> positivity)
  have hvar := hu.variation dis
  rw [Real.sqrt_one] at hvar
  have hfar : (far.card:ℝ)*ε ≤ (∫ x in (0:ℝ)..1, H x) / ε + 1 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.sum_div] at h
    exact h.trans (add_le_add (div_le_div_of_nonneg_right htime he.le) hvar)
  have hnear : ((s.filter p).card:ℝ) ≤ (τ.filter p).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter p hs)
  have hcard : (s.card:ℝ) = (s.filter p).card + (far.card:ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) p).symm
  rw [tubeMass_formula hu] at hq
  change (∫ x in (0:ℝ)..1, H x) + ε^2 * ((τ.filter p).card:ℝ) ≤ Q * ε at hq
  rw [hcard, add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hnear he.le) hfar).trans ?_
  rw [← add_assoc, add_le_add_iff_right]
  field_simp
  linarith only [hq]

end OracleCount

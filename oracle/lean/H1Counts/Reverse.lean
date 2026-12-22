module

public import Count.Margins

/-! Time reversal of the Poisson jumps. Off a null set the reversed count in
cell k is the original count in cell n-1-k, so the mesh laws are preserved. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} {ε : ℝ} {τ : Ω → Finset ℝ}

theorem cellData_card (τ : Ω → Finset ℝ) (n k : ℕ) (w : Ω) :
    cellData τ n k w = ((τ w).filter fun t => (k:ℝ)/n < t ∧ t ≤ ((k:ℝ)+1)/n).card := by
  let F (t : ℝ) := if (k:ℝ)/n < t ∧ t ≤ ((k:ℝ)+1)/n then (1:ℕ) else 0
  have hs : cellData τ n k w = ∑ t ∈ τ w, F t := by
    refine Eq.trans ?_ (((τ w).equivFin.symm.sum_comp (fun t : ↥(τ w) => F t)).trans
      (Finset.sum_finset_coe F (τ w)))
    simp only [F, Finset.sum_boole, cellData, meshCounts, jumpTimes, Nat.cast_id]
    rfl
  rw [hs]
  simp only [F, Finset.sum_boole, Nat.cast_id]

def reflect (s : Finset ℝ) : Finset ℝ := s.image fun t => 1 - t

theorem mem_reflect {s : Finset ℝ} {t : ℝ} : t ∈ reflect s ↔ 1 - t ∈ s := by
  unfold reflect
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩; simpa using hr
  · exact fun h => ⟨_, h, by ring⟩

theorem reflect_sum (s : Finset ℝ) (f : ℝ → ℝ) : ∑ t ∈ reflect s, f t = ∑ t ∈ s, f (1 - t) :=
  Finset.sum_image fun _ _ _ _ h => by linarith [show (1:ℝ) - _ = 1 - _ from h]

theorem reflect_cell {n k : ℕ} (hk : k < n) {w : Ω} (hm : ∀ i : ℕ, (i:ℝ)/n ∉ τ w) :
    cellData (fun w => reflect (τ w)) n k w = cellData τ n (n-1-k) w := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hc : ((n-1-k : ℕ):ℝ) = n - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [cellData_card, cellData_card]
  refine Finset.card_bij (fun t _ => 1 - t) ?_ (fun _ _ _ _ h => by linarith) ?_
  · intro t ht
    obtain ⟨h, h1, h2⟩ := Finset.mem_filter.mp ht
    rw [mem_reflect] at h
    refine Finset.mem_filter.mpr ⟨h, ?_, ?_⟩
    · rw [hc]
      refine lt_of_le_of_ne ?_ (fun e => hm (n-1-k) (by rw [hc, e]; exact h))
      rw [div_le_iff₀ hn]; rw [le_div_iff₀ hn] at h2; linarith
    · rw [hc, le_div_iff₀ hn]; rw [div_lt_iff₀ hn] at h1; linarith
  · intro t ht
    obtain ⟨h, h1, h2⟩ := Finset.mem_filter.mp ht
    rw [hc] at h1 h2
    refine ⟨1 - t, Finset.mem_filter.mpr ⟨mem_reflect.mpr (by simpa using h), ?_, ?_⟩, by ring⟩
    · rw [div_lt_iff₀ hn]
      have h3 : t < ((n:ℝ) - 1 - k + 1)/n := by
        refine lt_of_le_of_ne h2 (fun e => hm (n-k) ?_)
        rw [Nat.cast_sub hk.le, show (n:ℝ) - k = n - 1 - k + 1 by ring, ← e]; exact h
      rw [lt_div_iff₀ hn] at h3; linarith
    · rw [le_div_iff₀ hn]; rw [div_lt_iff₀ hn] at h1; linarith

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The reversed jumps, up to a null set, again satisfy the mesh laws. -/
theorem MeshLaws.reverse (h : MeshLaws P ε τ) :
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ = 0 ∧ ∃ σ : Ω → Finset ℝ, MeshLaws P ε σ ∧
      ∀ w ∈ G, σ w = reflect (τ w) := by
  classical
  let bad := {w | ¬ ((∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1) ∧ ∀ n i : ℕ, (i:ℝ)/n ∉ τ w)}
  have hm : ∀ᵐ w ∂P, ∀ n i : ℕ, (i:ℝ)/n ∉ τ w :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ =>
      cellData_no_fixed_jump h.measurable h.law h.times _
  have hn : P bad = 0 := ae_iff.mp (h.interior.and hm)
  let G := (toMeasurable P bad)ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG0 : P Gᶜ = 0 := by simp [G, measure_toMeasurable, hn]
  have hgood (w : Ω) (hw : w ∈ G) :
      (∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1) ∧ ∀ n i : ℕ, (i:ℝ)/n ∉ τ w :=
    Classical.byContradiction fun hb => hw (subset_toMeasurable P bad hb)
  let σ (w : Ω) := if w ∈ G then reflect (τ w) else ∅
  have hσ (w : Ω) (hw : w ∈ G) : σ w = reflect (τ w) := ite_eq_left hw
  have hcell {n k : ℕ} (hk : k < n) (w : Ω) :
      cellData σ n k w = if w ∈ G then cellData τ n (n-1-k) w else 0 := by
    split_ifs with hw
    · rw [← reflect_cell hk (fun i => (hgood w hw).2 n i), cellData_card, cellData_card, hσ w hw]
    · rw [cellData_card]; simp [σ, hw]
  have hae {n k : ℕ} (hk : k < n) : cellData σ n k =ᵐ[P] cellData τ n (n-1-k) := by
    have : ∀ᵐ w ∂P, w ∈ G := by rw [ae_iff]; exact hG0
    filter_upwards [this] with w hw
    rw [hcell hk, ite_eq_left hw]
  refine ⟨G, hG, hG0, σ, ⟨h.positive, h.small, ?_, ?_, ?_, ?_⟩, hσ⟩
  · intro n k hk
    rw [funext (hcell hk)]
    exact Measurable.ite hG (h.measurable _ _ (by omega)) measurable_const
  · intro n k hk
    rw [Measure.map_congr (hae hk), h.law _ _ (by omega)]
    rfl
  · intro n
    have hi := (h.independent n).precomp (g := fun k : Fin n => (⟨n-1-k.val, by omega⟩ : Fin n))
      (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; simp only at this; omega))
    exact hi.congr fun k => (hae k.isLt).symm
  · refine ae_of_all _ fun w t ht => ?_
    by_cases hw : w ∈ G
    · rw [hσ w hw, mem_reflect] at ht
      have h1 := (hgood w hw).1 _ ht
      have h2 := (hgood w hw).2 1 0
      have h3 : 1 - t ≠ 0 := fun e => h2 (by rw [e] at ht; simpa using ht)
      have h4 : 0 < 1 - t := lt_of_le_of_ne h1.1 h3.symm
      exact ⟨by linarith [h1.2], by linarith⟩
    · simp [σ, hw] at ht

/-- Reversed states: the jumps after t, compensated. -/
theorem preState_reflect {s : Finset ℝ} (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (t : ℝ) :
    preState ε (reflect s) (1-t) = preState ε s 1 - postState ε s t := by
  unfold preState postState
  rw [reflect_sum]
  have h1 : (∑ r ∈ s, if r < 1 then (1:ℝ) else 0) = ∑ r ∈ s, ((if 1 - r < 1 - t then (1:ℝ) else 0)
      + if r ≤ t then 1 else 0) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [ite_eq_left (hs r hr).2]
    rcases le_or_gt r t with h | h
    · rw [ite_eq_right (by linarith), ite_eq_left h]; ring
    · rw [ite_eq_left (by linarith), ite_eq_right (not_le.mpr h)]; ring
  rw [h1, Finset.sum_add_distrib]
  ring

end OracleCount

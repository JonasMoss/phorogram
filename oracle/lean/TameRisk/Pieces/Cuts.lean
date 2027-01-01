module

public import TameRisk.Interface

/-! # Cuts and families

* `ends E`: the cuts in [0,1], with 0 and 1.
* `cover`: an interval with no cut inside lies between two ends with no cut between them.
* `cross_card`: at most one interval of a family crosses each cut.
* `sum_lint`: the integrals over a family add up to at most the integral over its union. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Pieces
open GeneralPilot hiding bias
open RoughRisk

variable {E : Finset ℝ} {l r : ℝ} {S : Finset (ℝ × ℝ)}

/-- The cuts in [0,1], with 0 and 1. -/
def ends (E : Finset ℝ) : Finset ℝ := insert 0 (insert 1 (E.filter fun x => 0 ≤ x ∧ x ≤ 1))

theorem ends_mem {x : ℝ} (h : x ∈ ends E) : 0 ≤ x ∧ x ≤ 1 := by
  simp only [ends, Finset.mem_insert, Finset.mem_filter] at h
  rcases h with rfl | rfl | h <;> [norm_num; norm_num; exact h.2]

/-- There is no cut inside (l,r). -/
def Free (E : Finset ℝ) (l r : ℝ) : Prop := Disjoint (Ioo l r) (E : Set ℝ)

theorem cover (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (h : Free E l r) :
    ∃ a ∈ ends E, ∃ b ∈ ends E, a ≤ l ∧ r ≤ b ∧ Free E a b := by
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image ((ends E).filter (· ≤ l)) id
    ⟨0, by simp [ends, hl]⟩
  obtain ⟨b, hb, hb'⟩ := Finset.exists_min_image ((ends E).filter (r ≤ ·)) id
    ⟨1, by simp [ends, hr]⟩
  simp only [Finset.mem_filter, id, and_imp] at ha ha' hb hb'
  refine ⟨a, ha.1, b, hb.1, ha.2, hb.2, Set.disjoint_left.mpr fun e he heE => ?_⟩
  have h1 := ends_mem ha.1
  have h2 := ends_mem hb.1
  have h3 : e ∈ ends E := by
    simp only [ends, Finset.mem_insert, Finset.mem_filter]
    exact Or.inr (Or.inr ⟨heE, h1.1.trans he.1.le, he.2.le.trans h2.2⟩)
  rcases le_or_gt e l with h4 | h4
  · exact (ha' e h3 h4).not_gt he.1
  rcases le_or_gt r e with h5 | h5
  · exact (hb' e h3 h5).not_gt he.2
  exact Set.disjoint_left.mp h ⟨h4, h5⟩ heE

/-- Almost every point lies strictly between two ends with no cut between them. -/
theorem cover_ae (E : Finset ℝ) : ∀ᵐ x ∂unitVol,
    ∃ a ∈ ends E, ∃ b ∈ ends E, x ∈ Ioo a b ∧ Free E a b := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (ends E : Set ℝ) :=
    (ends E).finite_toSet.countable.ae_notMem _
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioc] with x hx hx1
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := cover (E := E) hx1.1.le le_rfl hx1.2 (by simp [Free])
  exact ⟨a, ha, b, hb, ⟨h1.lt_of_ne fun e => hx (e ▸ ha), h2.lt_of_ne fun e => hx (e ▸ hb)⟩, h3⟩

open Classical in
/-- At most one interval of a family crosses each cut. -/
theorem cross_card (hS : Family S) (E : Finset ℝ) :
    (S.filter fun I => ¬ Free E I.1 I.2).card ≤ E.card := by
  have h (I : ℝ × ℝ) (hI : ¬ Free E I.1 I.2) : ∃ e ∈ E, e ∈ Ioo I.1 I.2 := by
    obtain ⟨e, h1, h2⟩ := Set.not_disjoint_iff.mp hI
    exact ⟨e, h2, h1⟩
  choose! e he he' using h
  refine Finset.card_le_card_of_injOn e (fun I hI => he I (Finset.mem_filter.mp hI).2) ?_
  intro I hI J hJ hIJ
  have hI := Finset.mem_filter.mp hI
  have hJ := Finset.mem_filter.mp hJ
  by_contra hne
  exact Set.disjoint_left.mp (hS.disj hI.1 hJ.1 hne) (Ioo_subset_Ioc_self (he' I hI.2))
    (hIJ ▸ Ioo_subset_Ioc_self (he' J hJ.2))

theorem union_sub (hS : Family S) : (⋃ I ∈ S, Ioc I.1 I.2) ⊆ Ioc (0:ℝ) 1 :=
  iUnion₂_subset fun I hI => Ioc_subset_Ioc (hS.sub I hI).1 (hS.sub I hI).2.2

/-- The integrals over a family. -/
theorem sum_lint (hS : Family S) (φ : ℝ → ℝ≥0∞) : ∑ I ∈ S, ∫⁻ x in Ioc I.1 I.2, φ x =
    ∫⁻ x in ⋃ I ∈ S, Ioc I.1 I.2, φ x ∂unitVol := by
  rw [unitVol, Measure.restrict_restrict_of_subset (union_sub hS),
    lintegral_biUnion_finset hS.disj fun _ _ => measurableSet_Ioc]

theorem union_vol (hS : Family S) :
    unitVol (⋃ I ∈ S, Ioc I.1 I.2) = ENNReal.ofReal (len S) := by
  rw [← setLIntegral_one, ← sum_lint hS, len,
    ENNReal.ofReal_sum_of_nonneg fun I hI => (sub_pos.mpr (hS.sub I hI).2.1).le]
  simp

theorem fam_sub {T : Finset (ℝ × ℝ)} (hS : Family S) (h : T ⊆ S) : Family T :=
  ⟨fun I hI => hS.sub I (h hI), hS.disj.subset h⟩

theorem len_mono {T : Finset (ℝ × ℝ)} (hS : Family S) (h : T ⊆ S) : len T ≤ len S :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun I hI _ => (sub_pos.mpr (hS.sub I hI).2.1).le

end OracleCount.TameRisk.Pieces

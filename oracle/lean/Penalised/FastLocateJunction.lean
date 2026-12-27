module
public import Penalised.FastLocateBudget
import Mathlib.Tactic

/-! Right endpoints of long bins and left endpoints of short bins have at most one tie apiece at a given location. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateJunction
open Real MeasureTheory Set Filter Topology MarkedBase EventRaw ScanPooled LocateCount
open scoped Classical

variable {D B : Bins} {m : Bool} {d p q M : ℝ} {v : ℝ → ℝ}

theorem unique (hd : FreePartition D) {e a : ℝ × ℝ} (he : e ∈ D) (ha : a ∈ D)
    (h : point m e = point m a) : e = a := by
  have hx := (hd.proper _ he).2.1
  have hy := (hd.proper _ ha).2.1
  rcases hd.sep _ he _ ha with h'|h'|h'
  · exact h'
  all_goals cases m <;> simp only [point,↓reduceIte,Bool.false_eq_true] at h <;> linarith

theorem support (hd : FreePartition D) {e : ℝ × ℝ} (he : e ∈ D)
    (hk : keep m d e) : point m e ∈ Ico (0:ℝ) 1 := by
  obtain ⟨hl,ht,hr⟩ := hd.proper _ he
  cases m
  · exact ⟨hl.trans ht.le,(show d < e.2-e.1 ∧ e.2 < 1 from hk).2⟩
  exact ⟨hl,ht.trans_le hr⟩

theorem decompose (hb : FreePartition B) (hd : FreePartition D)
    (m : Bool) (d : ℝ) (v : ℝ → ℝ) :
    RawWeight.total m d v D =
      ∑ a ∈ B, RawWeight.total m d ((Ico a.1 a.2).indicator v) D := by
  unfold RawWeight.total
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hk : keep m d e
  · obtain ⟨a,ha,hx⟩ := hb.covers _ (support hd he hk)
    rw [Finset.sum_eq_single a]
    · simp only [RawWeight.weight,ite_eq_left hk,indicator_of_mem hx]
    · intro t ht hn
      have h : point m e ∉ Ico t.1 t.2 := fun h => disjoint_left.mp (hb.disjoint ht ha hn) h hx
      simp only [RawWeight.weight,ite_eq_left hk,indicator_of_notMem h]
    exact fun h => (h ha).elim
  simp [RawWeight.weight,hk]

theorem single {F : ℝ × ℝ → ℝ} (hd : FreePartition D)
    (hM : 0 ≤ M) (hf : ∀ e ∈ D, |F e| ≤ M)
    (hz : ∀ e ∈ D, point m e ≠ q → F e = 0) : |∑ e ∈ D, F e| ≤ M := by
  by_cases h : ∃ e ∈ D, point m e = q
  · obtain ⟨e,he,hq⟩ := h
    rw [Finset.sum_eq_single e]
    · exact hf _ he
    · exact fun a ha hn => hz a ha (fun ht => hn (unique hd ha he (ht.trans hq.symm)))
    exact fun h => (h he).elim
  push Not at h
  rw [Finset.sum_eq_zero (fun e he => hz _ he (h _ he)),abs_zero]
  exact hM

theorem edge (hd : FreePartition D) (hM : 0 ≤ M)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M) (m : Bool) (d p q : ℝ) :
    |RawWeight.total m d ((Icc p q).indicator v) D -
      RawWeight.total m d ((Ico p q).indicator v) D| ≤ M := by
  unfold RawWeight.total
  rw [← Finset.sum_sub_distrib]
  have eq (e) (_ : e ∈ D) (hn : point m e ≠ q) :
      RawWeight.weight m d ((Icc p q).indicator v) e -
        RawWeight.weight m d ((Ico p q).indicator v) e = 0 := by
    have h : point m e ∈ Icc p q ↔ point m e ∈ Ico p q :=
      and_congr_right' (le_iff_lt_or_eq.trans (or_iff_left hn))
    by_cases ht : point m e ∈ Ico p q
    · simp only [RawWeight.weight,indicator_of_mem ht,indicator_of_mem (h.mpr ht),sub_self]
    simp only [RawWeight.weight,indicator_of_notMem ht,indicator_of_notMem (mt h.mp ht),sub_self]
  refine single hd hM ?_ eq
  intro e he
  by_cases hn : point m e = q
  · have hx := hv _ (RawWeight.point_mem hd he m)
    rw [hn] at hx
    by_cases hk : keep m d e
    · simp only [RawWeight.weight,ite_eq_left hk,hn,indicator,mem_Ico,lt_self_iff_false,
        and_false,↓reduceIte,sub_zero]
      split
      · exact hx
      · simpa
    simpa [RawWeight.weight,hk]
  rw [eq e he hn,abs_zero]
  exact hM

theorem bound (hd : FreePartition D) (hM : 0 ≤ M)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M) (m : Bool) (d p q : ℝ) :
    |RawWeight.total m d ((Icc p q).indicator v) D| ≤ M*number D p q := by
  let G := RawWeight.weight m d ((Icc p q).indicator v)
  have eq : ∑ e ∈ touching D p q, G e = RawWeight.total m d ((Icc p q).indicator v) D := by
    refine Finset.sum_subset (Finset.filter_subset ..) ?_
    intro e he hn
    have ht := (hd.proper _ he).2.1.le
    have hx : point m e ∉ Icc p q := by
      intro h
      apply hn
      refine Finset.mem_filter.mpr ⟨he,?_⟩
      cases m
      · exact ⟨ht.trans h.2,h.1⟩
      · exact ⟨h.2,h.1.trans ht⟩
    simp [G,RawWeight.weight,indicator_of_notMem hx]
  rw [← eq]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans (Finset.sum_le_sum
    (g := fun _ => M) (fun e he => ?_)) ?_)
  · exact RawWeight.bound hd (Finset.mem_filter.mp he).1 (fun x hx => by
      by_cases hi : x ∈ Icc p q
      · rw [indicator_of_mem hi]; exact hv _ hx
      rw [indicator_of_notMem hi,abs_zero]; exact hM) m d
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl

end OracleCount.Penalised.Extreme.Fast.LocateJunction

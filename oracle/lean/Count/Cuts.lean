module

public import Count.Bridge

/-! The common refinement of a finite jump set and the rounded approximation.
A segment owns its left endpoint. Count the jump there before drifting,
then change the approximation at the right endpoint. -/

open Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

structure Cuts (τ : Finset ℝ) (v : ℝ → ℝ) (n : ℕ) (t : ℕ → ℝ) : Prop where
  start : t 0 = 0
  finish : t n = 1
  strict : StrictMonoOn t (Iic n)
  jumps : ∀ s ∈ τ, ∃ i < n, t i = s
  flat : ∀ i < n, ∀ x ∈ Ico (t i) (t (i+1)), v x = v (t i)

variable {τ : Finset ℝ} {u v : ℝ → ℝ} {n i j : ℕ} {t : ℕ → ℝ} {x : ℝ}

theorem Cuts.inc (h : Cuts τ v n t) (hi : i < n) : t i < t (i+1) :=
  h.strict (mem_Iic.mpr hi.le) (mem_Iic.mpr hi) (Nat.lt_succ_self i)

theorem Cuts.mem (h : Cuts τ v n t) (hi : i ≤ n) : t i ∈ Icc (0:ℝ) 1 := by
  have hm := h.strict.monotoneOn
  exact ⟨h.start.symm.le.trans (hm (mem_Iic.mpr (Nat.zero_le _)) hi (Nat.zero_le i)),
    (hm hi (mem_Iic.mpr le_rfl) hi).trans h.finish.le⟩

theorem Cuts.pre (h : Cuts τ v n t) (ε : ℝ) (hi : i < n) (hx : x ∈ Ioc (t i) (t (i+1))) :
    preState ε τ x = preState ε τ (t i) + (if t i ∈ τ then ε else 0) - (x - t i)/ε := by
  have he : (∑ s ∈ τ, if s < x then (1:ℝ) else 0) =
      (∑ s ∈ τ, if s < t i then (1:ℝ) else 0) + (if t i ∈ τ then (1:ℝ) else 0) := by
    rw [← Finset.sum_ite_eq' τ (t i) (fun _ => (1:ℝ)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases lt_trichotomy s (t i) with hl | rfl | hg
    · simp [hl, hl.ne, hl.trans hx.1]
    · simp [hx.1]
    · obtain ⟨k,hk,rfl⟩ := h.jumps s hs
      have hik : i < k := lt_of_not_ge fun hki =>
        hg.not_ge (h.strict.monotoneOn hk.le hi.le hki)
      have hle := hx.2.trans (h.strict.monotoneOn (mem_Iic.mpr hi) hk.le hik)
      simp [hle.not_gt, hg.ne', hg.le]
  unfold preState
  rw [he]
  split <;> ring

theorem Cuts.jump_sum (h : Cuts τ v n t) (f : ℝ → ℝ) :
    (∑ i ∈ Finset.range n, if t i ∈ τ then f (t i) else 0) = ∑ s ∈ τ, f s := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => t i)
  · exact fun _ ha => (Finset.mem_filter.mp ha).2
  · intro a ha b hb he
    exact h.strict.injOn (mem_Iic.mpr (Finset.mem_range.mp (Finset.mem_filter.mp ha).1).le)
      (mem_Iic.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hb).1).le) he
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := h.jumps s hs
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hs⟩, rfl⟩
  · exact fun _ _ => rfl

theorem Cuts.intervals (h : Cuts τ v n t) :
    DisjointIntervals 0 1 (fun i : Fin n => t i) (fun i => t (i.val+1)) := by
  refine ⟨fun i => (h.mem i.isLt.le).1, fun i => h.inc i.isLt,
    fun i => (h.mem (Nat.succ_le_of_lt i.isLt)).2, ?_⟩
  intro i k hik
  rcases lt_or_gt_of_ne hik with h' | h'
  · exact Or.inl (h.strict.monotoneOn (mem_Iic.mpr i.isLt) (mem_Iic.mpr k.isLt.le) h')
  · exact Or.inr (h.strict.monotoneOn (mem_Iic.mpr k.isLt) (mem_Iic.mpr i.isLt.le) h')

theorem Cuts.variation (h : Cuts τ v n t) (hv : Rounded u j v) :
    ∑ i ∈ Finset.range n, |v (t i) - v (t (i+1))| ≤ 2 := by
  rw [Finset.sum_range]
  exact le_trans (Finset.sum_le_sum fun i _ => (abs_sub_comm _ _).le)
    (hv.variation h.intervals)

/-- Sort the finite set of left endpoints, with a final endpoint at 1. -/
private theorem increasing_cuts (S : Finset ℝ) (h0 : 0 ∈ S)
    (hS : ∀ s ∈ S, s ∈ Ico (0:ℝ) 1) :
    ∃ n t, t 0 = (0:ℝ) ∧ t n = 1 ∧ StrictMonoOn t (Iic (n:ℕ)) ∧
      ∀ s ∈ S, ∃ i < n, t i = s := by
  let n := S.card
  let e : Fin n ↪o ℝ := S.orderEmbOfFin rfl
  let t (i : ℕ) := if h : i < n then e ⟨i,h⟩ else 1
  have ht (i : ℕ) (hi : i < n) : t i = e ⟨i, hi⟩ := by simp [t, hi]
  have hm (i : ℕ) (hi : i < n) : t i ∈ S := by
    rw [ht i hi]
    exact S.orderEmbOfFin_mem rfl _
  have hs (s) (hs : s ∈ S) : ∃ i < n, t i = s := by
    have h : s ∈ range e := by
      change s ∈ range (S.orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact hs
    obtain ⟨i,rfl⟩ := h
    exact ⟨i,i.isLt,ht i i.isLt⟩
  have hend : t n = 1 := by simp [t]
  have hstrict : StrictMonoOn t (Iic n) := by
    intro i hi k hk hik
    have hin : i < n := hik.trans_le hk
    rcases (mem_Iic.mp hk).eq_or_lt with rfl | hkn
    · exact (hS _ (hm i hin)).2.trans_eq hend.symm
    · rw [ht i hin, ht k hkn]
      exact e.strictMono (show (⟨i, hin⟩ : Fin n) < ⟨k,hkn⟩ from hik)
  obtain ⟨i,hi,hzero⟩ := hs 0 h0
  have hn := Nat.zero_lt_of_lt hi
  exact ⟨n,t,le_antisymm ((hstrict.monotoneOn (mem_Iic.mpr hn.le)
    (mem_Iic.mpr hi.le) (Nat.zero_le i)).trans hzero.le) (hS _ (hm 0 hn)).1,
    hend,hstrict,hs⟩

/-- A common finite partition works even for a jump exactly at a dyadic cut. -/
theorem exists_cuts (hτ : ∀ s ∈ τ, s ∈ Ico (0:ℝ) 1)
    (hu : HasEnergyOn u 0 1 1) (hv : Rounded u j v) :
    ∃ n t, Cuts τ v n t := by
  let A := (partition u j).image (fun c => left c.1 c.2)
  let S := insert 0 (τ ∪ A)
  have hS (s : ℝ) (hs : s ∈ S) : s ∈ Ico (0:ℝ) 1 := by
    rcases Finset.mem_insert.mp hs with rfl | ha
    · exact ⟨le_rfl, zero_lt_one⟩
    rcases Finset.mem_union.mp ha with h | h
    · exact hτ s h
    obtain ⟨⟨d,k⟩,hc,rfl⟩ := Finset.mem_image.mp h
    exact ⟨left_nonneg _ _, (left_lt_right d k).trans_le
      (right_le ((mem_partition hu).mp hc).valid)⟩
  obtain ⟨n,t,h0,h1,hmono,hs⟩ := increasing_cuts S (Finset.mem_insert_self _ _) hS
  have hj (s : ℝ) (h : s ∈ τ) : ∃ i < n, t i = s :=
    hs _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  refine ⟨n,t,h0,h1,hmono,hj,?_⟩
  intro i hi x hx
  have hlo : 0 ≤ t i := h0.symm.le.trans
    (hmono.monotoneOn (mem_Iic.mpr (Nat.zero_le _)) hi.le (Nat.zero_le i))
  have hhi : t (i+1) ≤ 1 := le_trans
    (hmono.monotoneOn (mem_Iic.mpr hi) (mem_Iic.mpr le_rfl) hi) h1.le
  obtain ⟨d,k,hk,hx'⟩ := exists_leaf hu j
    (show x ∈ Ico (0:ℝ) 1 from ⟨hlo.trans hx.1, hx.2.trans_le hhi⟩)
  have hc : left d k ∈ A := Finset.mem_image.mpr ⟨(d,k),(mem_partition hu).mpr hk,rfl⟩
  obtain ⟨l,hl,he⟩ := hs _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hc))
  have hli : l ≤ i := le_of_not_gt fun hik =>
    (hx'.1.trans_lt hx.2).not_ge ((hmono.monotoneOn (mem_Iic.mpr hi) (mem_Iic.mpr hl.le) hik).trans he.le)
  obtain ⟨z,hz⟩ := hv.code hk
  have hlx : left d k ≤ t i := he.symm.le.trans (hmono.monotoneOn hl.le hi.le hli)
  exact (hz x hx').trans (hz _ ⟨hlx,hx.1.trans_lt hx'.2⟩).symm

end OracleCount

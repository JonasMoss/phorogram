import Greedy.NominalCoverage

/-!
# Nominal midpoint coverage directly in terms of the cell counts

x is a site with coordinate x/N. The test
D*((m*x+N/2)%N) < N says that the fractional part of m*x/N + 1/2
lies in [0,1/D), i.e. the location lies on or just after a cell midpoint.
-/
namespace GreedyNominal

/-- Miss every midpoint arc, using only the count list, width and denominator. -/
def uncovered (D N : Nat) (ms : List Nat) : Nat :=
  ((List.range N).filter (fun x => ms.all (fun m => decide (N ≤ D*((m*x + N/2)%N))))).length

private theorem period_props {D N m : Nat} (hn : 0 < N)
    (hgrid : m*(2*D) ∣ N) :
    0 < N/m ∧ N/m ∣ N ∧ m*(N/m) = N ∧ 2 ∣ N/m ∧ D ∣ N/m := by
  have hm : m ∣ N := Nat.dvd_trans (Nat.dvd_mul_right _ _) hgrid
  have hmp : 0 < m := Nat.pos_of_dvd_of_pos hm hn
  have hs : 2*D ∣ N/m := by
    obtain ⟨r,hr⟩ := hgrid
    rw [hr,Nat.mul_assoc, Nat.mul_div_cancel_left _ hmp]
    exact Nat.dvd_mul_right _ _
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn hm) hmp, ⟨m,(by rw [Nat.mul_comm,Nat.mul_div_cancel' hm])⟩,
    Nat.mul_div_cancel' hm, Nat.dvd_trans (Nat.dvd_mul_right _ _) hs,
    Nat.dvd_trans (Nat.dvd_mul_left _ _) hs⟩

theorem period_band {N D B : Nat} {ms : List Nat} (hn : 0 < N) (hd : 0 < D)
    (hgrid : ∀ m ∈ ms, m*(2*D) ∣ N)
    (hband : ∀ m ∈ ms, m ≤ B ∧ B < 2*m) (hnd : ms.Nodup) :
    Periods D N (ms.map (fun m => N/m)) := by
  have spec (m : Nat) (h : m ∈ ms) := period_props hn (hgrid m h)
  refine ⟨hn,hd,?_,?_,?_,?_,?_⟩
  · unfold List.Nodup at *
    apply List.pairwise_map.mpr
    refine hnd.imp_of_mem ?_
    intro m k hm hk hne he
    apply hne
    apply Nat.eq_of_mul_eq_mul_right (spec k hk).1
    rw [(spec k hk).2.2.1, ← he, (spec m hm).2.2.1]
  · intro p hp
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
    exact (spec m hm).1
  · intro p hp
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
    exact (spec m hm).2.2.2.2
  · intro p hp
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
    exact (spec m hm).2.1
  · intro p hp s hs
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
    have hm' := hband m hm
    have hk' := hband k hk
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    rw [(spec m hm).2.2.1]
    calc
      N = k * (N/k) := (spec k hk).2.2.1.symm
      _ ≤ (2*m)*(N/k) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl

theorem missed_iff {D N m : Nat} (hn : 0 < N) (hd : 0 < D)
    (hgrid : m*(2*D) ∣ N) (x : Nat) :
    N/m/D ≤ (x+N/m/2)%(N/m) ↔ N ≤ D*((m*x + N/2)%N) := by
  obtain ⟨_,_,he,ht,hdiv⟩ := period_props hn hgrid
  have hm : 0 < m := Nat.pos_of_dvd_of_pos
    (show m ∣ N from ⟨_,he.symm⟩) hn
  have h2 : N/2 = m*(N/m/2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.mul_left_comm 2 m, Nat.mul_div_cancel' ht, he]
    exact Nat.mul_div_cancel' (Nat.dvd_trans ht (period_props hn hgrid).2.1)
  have hr : (m*x + N/2)%N = m*((x+N/m/2)% (N/m)) := by
    rw [h2, ← Nat.mul_add, ← Nat.mul_mod_mul_left, he]
  rw [hr, Nat.mul_left_comm D m]
  have he' : m * (D * (N/m/D)) = N := by rw [Nat.mul_div_cancel' hdiv, he]
  constructor
  · intro h
    have ht' := Nat.mul_le_mul_left m (Nat.mul_le_mul_left D h)
    rw [he'] at ht'
    exact ht'
  · intro h
    apply Nat.le_of_mul_le_mul_left _ hd
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [he']
    exact h

/-- One-sided arc estimate on an exact test grid. Every arc endpoint lies
on this grid because m*(2D) divides N. The powers are only used to give
a bound tending to zero, not to recover the logarithmic rate in the note. -/
theorem coverage_counts {D N B Q : Nat} {ms : List Nat} (hn : 0 < N) (hd : 2 ≤ D)
    (hgrid : ∀ m ∈ ms, m*(2*D) ∣ N)
    (hband : ∀ m ∈ ms, m ≤ B ∧ B < 2*m) (hnd : ms.Nodup)
    (hp : 0 < Q) (hq : Q^3 ≤ ms.length) :
    Q * uncovered D N ms ≤ 3 * D * N := by
  have hdp : 0 < D := by omega
  have h := coverage_periods (period_band hn hdp hgrid hband hnd) hp (by simpa using hq)
  have he : uncovered D N ms = missed D N (ms.map (fun m => N/m)) := by
    unfold uncovered missed
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq, hits_zero_iff]
    constructor
    · intro hg p hmem
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hmem
      exact (missed_iff hn hdp (hgrid m hm) x).mpr (hg m hm)
    · intro hg m hm
      exact (missed_iff hn hdp (hgrid m hm) x).mp (hg (N/m) (List.mem_map.mpr ⟨m,hm,rfl⟩))
  rw [he]
  exact h

end GreedyNominal

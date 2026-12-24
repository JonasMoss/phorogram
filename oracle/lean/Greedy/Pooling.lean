import Std

/-!
# Pooling two uniform grids, with exact (population) masses

After dividing both cell counts by their gcd, write a < c for the two
coprime counts. Use integer coordinates on one common period of length a*c.
There are c fine cells of width a and a coarse cells of width c.
For an affine density the integrated approximation error on each cell is
proportional to its cubed width. The proofs below concern those cubed
widths. The integral calculation is on paper in greedy-starts.md.
-/

namespace GreedyPooling

/-- The i-th coarse boundary lies in fine cell (c*i)/a at offset (c*i)%a. -/
theorem cell_index_strict {a c i j : Nat} (ha : 0 < a) (hc : a ≤ c) (h : i < j) :
    c*i/a < c*j/a := by
  apply (Nat.le_div_iff_mul_le ha).mpr
  rw [Nat.succ_mul]
  have hm := Nat.mul_le_mul_left c (show i + 1 ≤ j from h)
  rw [Nat.mul_add, Nat.mul_one] at hm
  have := Nat.div_mul_le_self (c*i) a
  omega

theorem cell_index_lt {a c i : Nat} (ha : 0 < a) (hc : a ≤ c) (hi : i < a) :
    c*i/a < c := by
  simpa only [Nat.mul_div_cancel _ ha] using cell_index_strict ha hc hi

/-- Saving in cubed widths when a cell of width a is split at offset r.
An offset of zero is a shared boundary and saves nothing. -/
def cutSaving (a r : Nat) : Nat := 3 * a * (r * (a-r))

theorem split_identity {a r : Nat} (hr : r ≤ a) :
    r^3 + (a-r)^3 + cutSaving a r = a^3 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [cutSaving, Nat.add_sub_cancel_left]
  grind

private theorem residue_separates {a c i j : Nat} (h : a.Coprime c)
    (hi : i < a) (hji : j ≤ i) (he : c*i % a = c*j % a) : i = j := by
  obtain ⟨p,q,hpq⟩ := Nat.mod_eq_mod_iff.mp he
  have he' : c*(i-j) + p*a = q*a := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left c hji
    omega
  have hd : a ∣ c*(i-j) := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left a p)).mpr
    rw [he']
    exact Nat.dvd_mul_left a q
  have hdiv := h.dvd_of_dvd_mul_left hd
  by_cases heq : i = j
  · exact heq
  · have := Nat.le_of_dvd (show 0 < i-j by omega) hdiv
    omega

/-- Over one period the coarse cuts visit every offset once. -/
theorem offsets_perm {a c : Nat} (ha : 0 < a) (h : a.Coprime c) :
    ((List.range a).map (fun i => c*i % a)).Perm (List.range a) := by
  let l := (List.range a).map (fun i => c*i % a)
  have hn : l.Nodup := by
    unfold l List.Nodup
    apply List.pairwise_map.mpr
    refine List.nodup_range.imp_of_mem ?_
    intro i j hi hj hne he
    apply hne
    rcases Nat.le_total j i with hji | hij
    · exact residue_separates h (List.mem_range.mp hi) hji he
    · exact (residue_separates h (List.mem_range.mp hj) hij he.symm).symm
  have hs : l ⊆ List.range a := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ ha)
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro x
  refine ⟨fun hx => hs hx, ?_⟩
  intro hx
  apply Classical.byContradiction
  intro hm
  have hnod := List.nodup_cons.mpr (show x ∉ l ∧ l.Nodup from ⟨hm,hn⟩)
  have hs' : x :: l ⊆ List.range a := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact hx
    · exact hs h'
  have := hnod.length_le_of_subset hs'
  simp [l] at this
  omega

private theorem sum_step (n : Nat) (xs : List Nat) (hx : ∀ r ∈ xs, r ≤ n) :
    (xs.map (fun r => r * (n+1-r))).sum = (xs.map (fun r => r * (n-r))).sum + xs.sum := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    have hr := hx r (.head _)
    have eq : n+1-r = n-r+1 := by omega
    simp only [List.map_cons, List.sum_cons, ih (fun y hy => hx y (.tail _ hy)), eq,
      Nat.mul_add, Nat.mul_one]
    omega

private theorem sums (n : Nat) :
    2 * (List.range n).sum + n = n^2 ∧
    6 * ((List.range n).map (fun r => r * (n-r))).sum + n = n^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.sum_append,
      sum_step n _ (fun _ h => Nat.le_of_lt (List.mem_range.mp h))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.add_sub_cancel_left, Nat.mul_one]
    constructor <;> grind

private theorem sum_mul (xs : List Nat) (k : Nat) :
    (xs.map (fun x => k*x)).sum = k * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

/-- Sum of the individual savings from all coarse boundaries in one period.
They are in different fine cells by cell_index_strict. -/
def saving (a c : Nat) : Nat :=
  ((List.range a).map (fun i => cutSaving a (c*i % a))).sum

theorem saving_exact {a c : Nat} (ha : 0 < a) (h : a.Coprime c) :
    2 * saving a c + a^2 = a^4 := by
  have he := ((offsets_perm ha h).map (cutSaving a)).sum_nat
  simp only [List.map_map, Function.comp_def] at he
  unfold saving
  rw [he]
  have hs := sum_mul ((List.range a).map (fun r => r * (a-r))) (3*a)
  simp only [List.map_map, Function.comp_def] at hs
  unfold cutSaving
  rw [hs]
  have hh := (sums a).2
  calc
    _ = a * (6 * ((List.range a).map (fun r => r * (a-r))).sum + a) := by grind
    _ = _ := by rw [hh]; grind

/-- At least one quarter of the finer grid's cubed-width sum is saved.
At equality there are two coarse cells and three fine cells per period. -/
theorem quarter {a c : Nat} (h : a.Coprime c) (hlt : a < c) (hband : c < 2*a) :
    c * a^3 ≤ 4 * saving a c ∧ (c * a^3 = 4 * saving a c ↔ a = 2 ∧ c = 3) := by
  have ha : 0 < a := by omega
  have hex := saving_exact ha h
  have hupper : c*a^3 + a^3 ≤ 2*a^4 := by
    calc
      _ = (c+1)*a^3 := by grind
      _ ≤ (2*a)*a^3 := Nat.mul_le_mul_right _ hband
      _ = _ := by grind
  by_cases h2 : a = 2
  · have h3 : c = 3 := by omega
    subst a c
    decide
  · have hstrict : 2*a^2 < a^3 := by
      rw [Nat.pow_succ a 2, Nat.mul_comm (a^2)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos ha)
    omega

/-- Original counts m and k can be reduced by their gcd without losing
the band condition. Multiply both costs in 'quarter' by the gcd. -/
theorem quarter_of_counts {m k : Nat} (hlt : m < k) (hband : k < 2*m) :
    let d := m.gcd k
    let a := m / d
    let c := k / d
    d * (c * a^3) ≤ 4 * (d * saving a c) ∧
    (d * (c * a^3) = 4 * (d * saving a c) ↔ 2*k = 3*m) := by
  let d := m.gcd k
  let a := m / d
  let c := k / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k (by omega)
  have hm : d * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hk : d * c = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have hlo : a < c := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [hm, hk]
    exact hlt
  have hhi : c < 2*a := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [hk, Nat.mul_left_comm, hm]
    exact hband
  have hcop : a.Coprime c := Nat.coprime_div_gcd_div_gcd hd
  obtain ⟨h1,h2⟩ := quarter hcop hlo hhi
  change d * (c * a^3) ≤ 4 * (d * saving a c) ∧
    (d * (c * a^3) = 4 * (d * saving a c) ↔ 2*k = 3*m)
  rw [Nat.mul_left_comm 4 d]
  refine ⟨Nat.mul_le_mul_left d h1, ?_⟩
  constructor
  · intro he
    have ht := h2.mp (Nat.mul_left_cancel hd he)
    rw [ht.1] at hm
    rw [ht.2] at hk
    omega
  · intro he
    have hd' : m ∣ d*2 := by
      have hdvd : m ∣ 2*k := by rw [he]; exact Nat.dvd_mul_left _ _
      have hd2 : m ∣ (2*m).gcd (2*k) :=
        Nat.dvd_gcd (Nat.dvd_mul_left _ _) hdvd
      rw [Nat.gcd_mul_left] at hd2
      rw [Nat.mul_comm]
      exact hd2
    have ha2 : a ≤ 2 := by
      have := Nat.le_of_dvd (by omega : 0 < d*2) hd'
      rw [← hm] at this
      exact Nat.le_of_mul_le_mul_left this hd
    exact congrArg (d * ·) (h2.mpr (by omega))

end GreedyPooling

import Std

/-!
Finite sums and cyclic permutations for nominal grid coverage.
This file and the nominal coverage proofs use natural numbers throughout.
-/
namespace GreedyNominal

def total (l : List Nat) (f : Nat → Nat) : Nat := (l.map f).sum

@[simp] theorem total_nil (f : Nat → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons (a : Nat) (l : List Nat) (f : Nat → Nat) :
    total (a :: l) f = f a + total l f := by simp [total]

theorem total_eq {l : List Nat} {f g : Nat → Nat} (h : ∀ i ∈ l, f i = g i) :
    total l f = total l g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_le {l : List Nat} {f g : Nat → Nat} (h : ∀ i ∈ l, f i ≤ g i) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [total_cons]
    exact Nat.add_le_add (h _ (.head _)) (ih fun i hi => h _ (.tail _ hi))

theorem total_add (l : List Nat) (f g : Nat → Nat) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons, ih]; omega

theorem total_mul (l : List Nat) (c : Nat) (f : Nat → Nat) :
    total l (fun i => c * f i) = c * total l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_add]

theorem total_mul' (l : List Nat) (f : Nat → Nat) (c : Nat) :
    total l (fun i => f i * c) = total l f * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul]

theorem total_const (l : List Nat) (c : Nat) :
    total l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem total_comm (l r : List Nat) (f : Nat → Nat → Nat) :
    total l (fun i => total r (f i)) = total r (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => simp [total_const]
  | cons a l ih => simp only [total_cons, ih, total_add]

theorem total_perm {N : Nat} {g : Nat → Nat} (f : Nat → Nat)
    (h : ((List.range N).map g).Perm (List.range N)) :
    total (List.range N) (fun i => f (g i)) = total (List.range N) f := by
  simpa only [total, List.map_map, Function.comp_def] using (h.map f).sum_nat

theorem total_test (l : List Nat) (u : Nat → Bool) :
    total l (fun x => if u x then 1 else 0) = (l.filter u).length := by
  induction l with
  | nil => simp
  | cons x l ih => cases hx : u x <;> simp [hx, ih, Nat.add_comm]

theorem inj_budget {l : List Nat} {f : Nat → Nat} {N : Nat} (hn : l.Nodup)
    (hr : ∀ x ∈ l, f x < N)
    (hin : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    l.length ≤ N := by
  have hn' : (l.map f).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    unfold List.Nodup at hn
    refine hn.imp_of_mem ?_
    intro x y hx hy hne he
    exact hne (hin x hx y hy he)
  have hs : l.map f ⊆ List.range N := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hr i hi)
  simpa using hn'.length_le_of_subset hs
private theorem aff_sep {a c i j z : Nat} (h : a.Coprime c)
    (hi : i < a) (hji : j ≤ i) (he : (z+c*i) % a = (z+c*j) % a) : i = j := by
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

/-- Multiplication by a unit followed by translation permutes a period. -/
theorem aff_perm {a c : Nat} (ha : 0 < a) (h : a.Coprime c) (z : Nat) :
    ((List.range a).map (fun i => (z+c*i) % a)).Perm (List.range a) := by
  let l := (List.range a).map (fun i => (z+c*i) % a)
  have hn : l.Nodup := by
    unfold l List.Nodup
    apply List.pairwise_map.mpr
    refine List.nodup_range.imp_of_mem ?_
    intro i j hi hj hne he
    apply hne
    rcases Nat.le_total j i with hji | hij
    · exact aff_sep h (List.mem_range.mp hi) hji he
    · exact (aff_sep h (List.mem_range.mp hj) hij he.symm).symm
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

theorem shift (N z : Nat) (hN : 0 < N) (f : Nat → Nat) :
    total (List.range N) (fun x => f ((x+z)%N)) = total (List.range N) f := by
  simpa only [Nat.one_mul, Nat.add_comm z] using
    total_perm f (aff_perm hN (Nat.coprime_one_right N) z)

end GreedyNominal

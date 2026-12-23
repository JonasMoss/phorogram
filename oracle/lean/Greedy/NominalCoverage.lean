import Greedy.NominalRows

/-!
# Coverage by pooled nominal midpoints

Natural-number bounds on a cyclic test grid, without real arithmetic.
A period p, in units of 1/N, corresponds to m=N/p cells on [0,1].
When 2D divides p, the marked sites are exactly those in the right-hand
arc of relative length 1/D starting at each midpoint (for D ≥ 2).
Since every arc endpoint is on the test grid, each site also tests one
entire half-open cell [x/N,(x+1)/N). The identification with Lebesgue
measure is on paper. No simulation or approximation of the arcs is needed.
-/

namespace GreedyNominal

def hits (D : Nat) (xs : List Nat) (x : Nat) : Nat :=
  total xs (fun p => hit D p x)

/-- Number of sites hitting none of the arcs from the listed periods. -/
def missed (D N : Nat) (xs : List Nat) : Nat :=
  ((List.range N).filter (fun x => decide (hits D xs x = 0))).length

theorem hits_zero_iff {D x : Nat} {xs : List Nat} :
    hits D xs x = 0 ↔ ∀ p ∈ xs, p/D ≤ (x+p/2)%p := by
  induction xs with
  | nil => simp [hits]
  | cons a l ih =>
    unfold hits at *
    rw [total_cons, Nat.add_eq_zero_iff, ih]
    simp [hit,arc]

theorem first_moment {D N : Nat} {xs : List Nat} (ha : Periods D N xs) :
    D * total (List.range N) (hits D xs) = xs.length * N := by
  unfold hits
  rw [total_comm (List.range N) xs (fun x p => hit D p x), ← total_mul]
  suffices he : total xs (fun p => D * total (List.range N) (hit D p)) =
          total xs (fun _ => N) by
    rw [total_const] at he
    exact he
  apply total_eq
  intro p hp
  exact hit_mean (ha.pos p hp) ha.size (ha.width p hp) (ha.divides p hp)

theorem second_moment (D N : Nat) (xs : List Nat) :
    total (List.range N) (fun x => hits D xs x ^ 2) =
    total xs (fun p => total xs (overlap N D p)) := by
  have he (x : Nat) :
      hits D xs x ^ 2 = total xs (fun p => total xs (fun s => hit D p x * hit D s x)) := by
    simp only [total_mul, total_mul', hits, Nat.pow_two]
  simp only [he]
  rw [total_comm (List.range N) xs
      (fun x p => total xs (fun s => hit D p x * hit D s x))]
  apply total_eq
  intro p _
  exact total_comm (List.range N) xs (fun x s => hit D p x * hit D s x)

private theorem variance_site (h D y : Nat) :
    h^2 * (if y = 0 then 1 else 0) + (2*h*D)*y ≤ h^2 + (D*D)*(y^2) := by
  split
  · subst y
    simp
  · rcases Nat.le_total h (D*y) with h1 | h2
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h1
      have he : h^2 + D*D*y^2 = 2*h*D*y+a^2 := by
        calc
          _ = h^2 + (D*y)^2 := by grind
          _ = _ := by rw [ha, Nat.mul_assoc (2*h) D y, ha]; grind
      rw [he]
      simp
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h2
      rw [ha]
      grind

theorem variance_bound {D N : Nat} {xs : List Nat} (ha : Periods D N xs) :
    xs.length^2 * missed D N xs + xs.length^2 * N ≤
    D * D * total xs (fun p => total xs (overlap N D p)) := by
  have ht := total_le (l:=List.range N)
    (fun x _ => variance_site xs.length D (hits D xs x))
  rw [total_add,total_mul,total_mul,total_add,total_const,total_mul,
    second_moment,List.length_range] at ht
  have hm : total (List.range N) (fun x => if hits D xs x = 0 then 1 else 0) =
      missed D N xs := by
    simpa only [missed, decide_eq_true_eq] using
      total_test (List.range N) (fun x => decide (hits D xs x = 0))
  rw [hm,Nat.mul_assoc (2*xs.length) D,first_moment ha] at ht
  have he : 2*xs.length*(xs.length*N) = xs.length^2*N + xs.length^2*N := by grind
  rw [he, Nat.mul_comm N (xs.length^2)] at ht
  omega

/-- For h distinct periods in a factor-two band, h ≥ Q³, the missed
fraction is at most 3D/Q. This includes the midpoint arcs by taking
periods divisible by 2D. -/
theorem coverage_periods {D N Q : Nat} {xs : List Nat} (ha : Periods D N xs)
    (hp : 0 < Q) (hq : Q^3 ≤ xs.length) :
    Q * missed D N xs ≤ 3 * D * N := by
  have hv := Nat.mul_le_mul_left Q (variance_bound ha)
  have hb := Nat.le_trans hv (second_moment_bound ha hq)
  have hh : 0 < xs.length := Nat.lt_of_lt_of_le (Nat.pow_pos hp) hq
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) hh)
  apply Nat.le_of_add_le_add_right (b:=xs.length^2*(Q*N))
  calc
    _ = Q * (xs.length^2 * missed D N xs + xs.length^2 * N) := by grind
    _ ≤ _ := hb
    _ = _ := by grind

end GreedyNominal

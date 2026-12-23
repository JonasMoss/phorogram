import Greedy.NominalOrbit

/-!
Counting the partners of a given cell period with small reduced denominator.
No restriction on gcd's beyond distinctness and the common scale band.
-/
namespace GreedyNominal

private theorem dbl_budget {Q p s : Nat} (hp : 0 < p)
    (hband : p ≤ 2*s) (hsmall : s / s.gcd p < Q) : p / s.gcd p < 2*Q := by
  have hg := Nat.gcd_pos_of_pos_right s hp
  apply Nat.lt_of_mul_lt_mul_left (a:=s.gcd p)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right s p), Nat.mul_left_comm]
  have hq := Nat.mul_lt_mul_of_pos_left hsmall hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left s p)] at hq
  omega

private def code (Q p s : Nat) := s / s.gcd p + Q * (p / s.gcd p)

private theorem code_lt {Q p s : Nat} (hp : 0 < p) (hband : p ≤ 2*s)
    (hsmall : s / s.gcd p < Q) : code Q p s < Q*(2*Q) := by
  have h : p / s.gcd p + 1 ≤ 2*Q := dbl_budget hp hband hsmall
  have := Nat.mul_le_mul_left Q h
  rw [Nat.mul_add, Nat.mul_one] at this
  unfold code
  omega

private theorem code_inj {Q p s t : Nat} (hp : 0 < p)
    (hs : s / s.gcd p < Q) (ht : t / t.gcd p < Q)
    (he : code Q p s = code Q p t) : s = t := by
  unfold code at he
  have hpQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have ha := congrArg (· / Q) he
  simp only [Nat.add_mul_div_left _ _ hpQ, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt ht,
    Nat.zero_add] at ha
  have hb : s / s.gcd p = t / t.gcd p := by rw [ha] at he; omega
  have hd : s.gcd p = t.gcd p := by
    have hp' : 0 < p / t.gcd p := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_right t p))
      (Nat.gcd_pos_of_pos_right t hp)
    apply Nat.eq_of_mul_eq_mul_right hp'
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right t p), ← ha,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right s p)]
  rw [hd] at hb
  calc
    s = s.gcd p * (s / s.gcd p) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s p)).symm
    _ = t := by rw [hd, hb, Nat.mul_div_cancel' (Nat.gcd_dvd_left t p)]

/-- Among distinct periods s ≥ p/2, at most 2Q² have s / gcd(s,p) < Q. -/
theorem row_budget {xs : List Nat} {p : Nat} (Q : Nat) (hp : 0 < p)
    (hn : xs.Nodup) (hb : ∀ s ∈ xs, p ≤ 2*s) :
    total xs (fun s => if s / s.gcd p < Q then 1 else 0) ≤ Q*(2*Q) := by
  let test := fun s => decide (s / s.gcd p < Q)
  have hn' : (xs.filter test).Nodup := List.Pairwise.filter _ hn
  have spec (s) (h : s ∈ xs.filter test) : s ∈ xs ∧ s / s.gcd p < Q := by
    simpa [test] using h
  have he := total_test xs test
  simp only [test, decide_eq_true_eq] at he
  rw [he]
  apply inj_budget (f:=code Q p) hn'
  · exact fun s hs => code_lt hp (hb _ (spec s hs).1) (spec s hs).2
  · exact fun s hs t ht => code_inj hp (spec s hs).2 (spec t ht).2

/-- Assumptions on the list of **periods**, each in units of 1/N.
An even period p means its midpoint is an integer site.
The overlap estimate itself also allows odd p (a rounded-up midpoint). -/
structure Periods (D N : Nat) (xs : List Nat) : Prop where
  size : 0 < N
  denom : 0 < D
  distinct : xs.Nodup
  pos : ∀ p ∈ xs, 0 < p
  width : ∀ p ∈ xs, D ∣ p
  divides : ∀ p ∈ xs, p ∣ N
  band : ∀ p ∈ xs, ∀ s ∈ xs, p ≤ 2*s

theorem row_bound {xs : List Nat} {p D N : Nat} (Q : Nat)
    (ha : Periods D N xs) (hp : p ∈ xs) :
    Q * (D * D * total xs (overlap N D p)) ≤
    xs.length * ((Q+D)*N) + Q*D*N * (Q*(2*Q)) := by
  have h := total_le (l:=xs) (fun s hs => pair_bound (Q:=Q) (ha.pos p hp)
    (ha.pos s hs) ha.size ha.denom (ha.width p hp) (ha.divides p hp) (ha.divides s hs))
  rw [total_mul,total_mul,total_add,total_const,total_mul] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _
     (row_budget Q (ha.pos p hp) ha.distinct (ha.band p hp))) _)

/-- Sum of the ordered-pair contributions. -/
theorem second_moment_bound {xs : List Nat} {D N Q : Nat}
    (ha : Periods D N xs) (hQ : Q^3 ≤ xs.length) :
    Q * (D * D * total xs (fun p => total xs (overlap N D p))) ≤
    xs.length^2 * ((Q + 3*D) * N) := by
  have ht := total_le (l:=xs) (fun p hp => row_bound Q ha hp)
  rw [total_mul,total_mul,total_const] at ht
  refine Nat.le_trans ht ?_
  have hq' := Nat.mul_le_mul_right (2*D*N) hQ
  calc
    _ = xs.length*(xs.length*((Q+D)*N)+Q^3*(2*D*N)) := by grind
    _ ≤ xs.length*(xs.length*((Q+D)*N)+xs.length*(2*D*N)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hq' _)
    _ = _ := by grind

end GreedyNominal

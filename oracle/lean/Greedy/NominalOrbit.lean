import Greedy.NominalSums

/-!
An interval hit: in every period p, mark floor(p/D) consecutive sites
beginning at p/2 when p is even. On the test grid p divides N.
-/
namespace GreedyNominal

def arc (a i : Nat) : Nat := if i < a then 1 else 0

def hit (D p x : Nat) : Nat := arc (p/D) ((x + p/2) % p)

theorem arc_total (n a : Nat) :
    total (List.range n) (arc a) = min n a := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    unfold total at *
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_singleton,List.sum_singleton, arc]
    split <;> omega

theorem hit_mod {p N : Nat} (h : p ∣ N) (D x : Nat) :
    hit D p (x%N) = hit D p x := by
  unfold hit
  rw [← Nat.mod_add_mod (x%N) p (p/2), Nat.mod_mod_of_dvd _ h, Nat.mod_add_mod]

theorem hit_full {p : Nat} (hp : 0 < p) (D x : Nat) :
    total (List.range p) (fun t => hit D p (x+t)) = p/D := by
  simp only [hit, Nat.add_right_comm x _ (p/2)]
  have h := total_perm (arc (p/D)) (aff_perm hp (Nat.coprime_one_right p) (x+p/2))
  rw [arc_total, Nat.min_eq_right (Nat.div_le_self p D)] at h
  simpa only [Nat.one_mul] using h

/-- Exactly N/D hits when D divides p and p divides N. -/
theorem hit_mean {p D N : Nat} (hp : 0 < p) (hN : 0 < N) (hd : D ∣ p)
    (hn : p ∣ N) :
    D * total (List.range N) (hit D p) = N := by
  have eq : p * total (List.range N) (hit D p) = N * (p/D) := by
    have hdbl := total_comm (List.range N) (List.range p) (fun x t => hit D p (x+t))
    have ht (t : Nat) : total (List.range N) (fun x => hit D p (x+t)) =
        total (List.range N) (hit D p) := by
      simpa only [hit_mod hn] using shift N t hN (hit D p)
    simp only [hit_full hp, ht, total_const, List.length_range] at hdbl
    exact hdbl.symm
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [Nat.mul_left_comm, eq, Nat.mul_left_comm, Nat.mul_div_cancel' hd, Nat.mul_comm]

/-- Shift by a multiple of a period, leaving that period's indicator fixed. -/
theorem hit_add (D p x t : Nat) : hit D p (x+p*t) = hit D p x := by
  unfold hit
  rw [Nat.add_right_comm, Nat.add_mul_mod_self_left]

/-- In q consecutive shifts by p=g*c, the reduced residues modulo g*q
visit every one of the q blocks of width g. -/
theorem orbit {p s g q c : Nat} (hg : 0 < g) (hq : 0 < q) (hp : p = g*c)
    (hs : s = g*q) (hc : q.Coprime c) (D x : Nat) (hd : 0 < D) :
    D * total (List.range q) (fun t => hit D s (x+p*t)) ≤ q+D := by
  let z := x+s/2
  have hshift (t : Nat) : ((x+p*t+s/2)%s)/g = (z/g+c*t)%q := by
    rw [Nat.add_right_comm x, show x + s/2 = z from rfl, hs, hp,
      Nat.mod_mul_right_div_self, Nat.mul_assoc, Nat.add_mul_div_left _ _ hg]
  have point (t : Nat) : hit D s (x+p*t) ≤ arc (q/D+1) ((z/g+c*t)%q) := by
    rw [← hshift]
    unfold hit arc
    split
    next ht =>
      have hl : ((x+p*t+s/2)%s)/g < q/D+1 := by
        apply (Nat.div_lt_iff_lt_mul hg).mpr
        have hua : q < (q/D+1)*D := by
          apply (Nat.div_lt_iff_lt_mul hd).mp
          omega
        have hbig : s < (q/D+1)*g*D := by
          rw [hs, Nat.mul_comm _ g, Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_left hua hg
        have := (Nat.div_lt_iff_lt_mul hd).mpr hbig
        omega
      simp [hl]
    next => exact Nat.zero_le _
  have hsum := total_le (l:=List.range q) (fun t _ => point t)
  rw [total_perm _ (aff_perm hq hc (z/g)), arc_total] at hsum
  have hm := Nat.mul_le_mul_left D (Nat.le_trans hsum (Nat.min_le_right _ _))
  rw [Nat.mul_add, Nat.mul_one] at hm
  have := Nat.mul_div_le q D
  omega

def overlap (N D p s : Nat) :=
  total (List.range N) (fun x => hit D p x * hit D s x)

/-- A pair with reduced second period q has covariance at most 1/(D*q).
This is an upper bound, with no independence assumption. -/
theorem overlap_bound {N D p s : Nat} (hp : 0 < p) (hs : 0 < s)
    (hN : 0 < N) (hD : 0 < D) (hd : D ∣ p) (hn : p ∣ N) (hsn : s ∣ N) :
    let q := s / s.gcd p
    q * (D * D * overlap N D p s) ≤ (q+D)*N := by
  let g := s.gcd p
  let q := s / g
  let c := p / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have hp' : p = g*c := (Nat.mul_div_cancel' (Nat.gcd_dvd_right s p)).symm
  have hs' : s = g*q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s p)).symm
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_left s p)) hg
  have hc : q.Coprime c := Nat.coprime_div_gcd_div_gcd hg
  let F := fun (x t : Nat) => hit D p x * hit D s (x+p*t)
  have per (t : Nat) : total (List.range N) (fun x => F x t) = overlap N D p s := by
    simpa only [hit_mod hn, hit_mod hsn, hit_add, F, overlap] using
      shift N (p*t) hN (fun x => hit D p x * hit D s x)
  have hpair := total_comm (List.range N) (List.range q) F
  simp only [per, total_const, List.length_range] at hpair
  have inner (x : Nat) : D * total (List.range q) (F x) ≤ (q+D) * hit D p x := by
    unfold F
    rw [total_mul, Nat.mul_left_comm, Nat.mul_comm (q+D)]
    exact Nat.mul_le_mul_left _ (orbit hg hq hp' hs' hc D x hD)
  have hb := total_le (l:=List.range N) (fun x _ => inner x)
  rw [total_mul, total_mul, hpair] at hb
  calc
    _ = D*(D*(q*overlap N D p s)) := by dsimp [q,g]; ac_rfl
    _ ≤ D*((q+D)*total (List.range N) (hit D p)) := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [Nat.mul_left_comm, hit_mean hp hN hd hn]

theorem small_overlap {N D p s : Nat} (hp : 0 < p) (hN : 0 < N)
    (hd : D ∣ p) (hn : p ∣ N) :
    D * D * overlap N D p s ≤ D*N := by
  have inner (x : Nat) : hit D p x * hit D s x ≤ hit D p x := by
    simp only [hit, arc]
    split <;> split <;> simp
  have ht := total_le (l:=List.range N) (fun x _ => inner x)
  unfold overlap
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _
    (Nat.le_trans (Nat.mul_le_mul_left D ht) (Nat.le_of_eq (hit_mean hp hN hd hn)))

theorem pair_bound {Q N D p s : Nat} (hp : 0 < p) (hs : 0 < s)
    (hN : 0 < N) (hD : 0 < D) (hd : D ∣ p) (hn : p ∣ N) (hsn : s ∣ N) :
    Q * (D * D * overlap N D p s) ≤
    (Q+D)*N + (Q*D*N)*(if s / s.gcd p < Q then 1 else 0) := by
  split
  next =>
    have h := Nat.mul_le_mul_left Q (small_overlap (s:=s) hp hN hd hn)
    rw [← Nat.mul_assoc Q D N] at h
    omega
  next h =>
    rw [Nat.mul_zero,Nat.add_zero]
    let q := s / s.gcd p
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_left s p))
      (Nat.gcd_pos_of_pos_left _ hs)
    have he := overlap_bound hp hs hN hD hd hn hsn
    apply Nat.le_of_mul_le_mul_left _ hq
    calc
      _ = Q * (q * (D * D * overlap N D p s)) := by ac_rfl
      _ ≤ Q * ((q+D)*N) := Nat.mul_le_mul_left Q he
      _ ≤ q * ((Q+D)*N) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc q, Nat.mul_add, Nat.mul_add,
          Nat.mul_comm Q q]
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right D
            (show Q ≤ q from Nat.le_of_not_gt h)) _)

end GreedyNominal

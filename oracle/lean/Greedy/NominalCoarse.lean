import Greedy.NominalCounts

/-!
# Coverage on an arbitrary comparison grid

For x in 0,...,G-1, define the residue of m*x/G + 1/2 as an integer
in [0,2G). Being far from the midpoints means this residue is between
2G/D and 2G*(1-1/D), inclusive. Misses at these G points are controlled
by counting the first 1/H of each corresponding interval on a finer grid.
-/
namespace GreedyNominal

def residue (G m x : Nat) : Nat := (2*m*x+G)%(2*G)

/-- The circular fractional-part distance of m*x/G to 1/2 is ≥ 1/D. -/
def far (D G m x : Nat) : Prop :=
  2*G ≤ D * residue G m x ∧ D * residue G m x + 2*G ≤ D*(2*G)

instance (D G m x : Nat) : Decidable (far D G m x) := by unfold far; infer_instance

def farSites (D G : Nat) (ms : List Nat) :=
  (List.range G).filter (fun x => ms.all (fun m => decide (far D G m x)))

private def spread (stride R : Nat) (xs : List Nat) :=
    xs.flatMap (fun x => (List.range R).map (fun t => x*stride+t))

private theorem mem_spread {stride R y : Nat} {xs : List Nat} :
    y ∈ spread stride R xs ↔ ∃ x ∈ xs, ∃ t < R, x*stride+t = y := by
  simp [spread]

private theorem spread_length (stride R : Nat) (xs : List Nat) :
    (spread stride R xs).length = xs.length*R := by
  simp only [spread, List.length_flatMap, List.length_map, List.length_range]
  exact total_const xs R

private theorem spread_nodup {stride R : Nat} {xs : List Nat}
    (hs : R ≤ stride) (hx : xs.Nodup) :
    (spread stride R xs).Nodup := by
  induction xs with
  | nil => simp [spread]
  | cons x xs ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hx
    change (_ ++ spread stride R xs).Nodup
    apply List.nodup_append.mpr
    refine ⟨?_,ih hl,?_⟩
    · unfold List.Nodup
      apply List.pairwise_map.mpr
      exact List.nodup_range.imp (fun h he => h (Nat.add_left_cancel he))
    · intro y hy z hz he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      obtain ⟨w,hw,j,hj,rfl⟩ := mem_spread.mp hz
      have hi' := Nat.lt_of_lt_of_le (List.mem_range.mp hi) hs
      have hj' := Nat.lt_of_lt_of_le hj hs
      have heq := congrArg (· / stride) he
      have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) hi'
      rw [Nat.add_comm _ i, Nat.add_comm _ j, Nat.mul_comm x, Nat.mul_comm w,
          Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
          Nat.div_eq_of_lt hi',Nat.div_eq_of_lt hj',Nat.zero_add,Nat.zero_add] at heq
      exact hn (heq.symm ▸ hw)

/-- A missed comparison point gives a whole interval of finer missed sites. -/
theorem far_extension {D G m x C t : Nat} (hd : 0 < D)
    (ht : D*m*t < C*(2*G)) (hf : far D G m x) :
    C*(2*G) ≤ D*((m*(x*(2*C)+t) + (C*(2*G))/2)%(C*(2*G))) := by
  obtain ⟨h1,h2⟩ := hf
  have hbot : C*(2*G) ≤ D*(C*residue G m x) := by
    rw [Nat.mul_left_comm D]
    exact Nat.mul_le_mul_left _ h1
  have htop : D*(C*residue G m x) + C*(2*G) ≤ D*(C*(2*G)) := by
    rw [Nat.mul_left_comm D, Nat.mul_left_comm D C (2*G), ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ h2
  have hlt : C*residue G m x + m*t < C*(2*G) := by
    apply (Nat.mul_lt_mul_left hd).mp
    rw [Nat.mul_add, ← Nat.mul_assoc D m t]
    omega
  have hs : m*(x*(2*C)+t) + (C*(2*G))/2 = C*(2*m*x+G)+m*t := by
    rw [Nat.mul_left_comm C 2 G, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    grind
  rw [hs, ← Nat.mod_add_mod (C*(2*m*x+G)), Nat.mul_mod_mul_left]
  change C*(2*G) ≤ D*((C*residue G m x + m*t)%(C*(2*G)))
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_add]
  omega

theorem coarse_transfer {D G B H R : Nat} {ms : List Nat}
    (hd : 0 < D) (hh : 0 < H)
    (hs : D*B ≤ H*G) (hband : ∀ m ∈ ms, m ≤ B ∧ B < 2*m) :
    (farSites D G ms).length * (2*R) ≤ uncovered D ((H*R)*(2*G)) ms := by
  let C := H*R
  have hc : R ≤ C := Nat.le_mul_of_pos_left R hh
  have hn : (farSites D G ms).Nodup := List.Pairwise.filter _ List.nodup_range
  have hu := spread_nodup (stride:=2*C) (R:=2*R) (by omega) hn
  rw [← spread_length (2*C)]
  apply hu.length_le_of_subset
  intro y hy
  obtain ⟨x,hx,t,ht,rfl⟩ := mem_spread.mp hy
  have hm := List.mem_filter.mp hx
  have hx' := List.mem_range.mp hm.1
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_range.mpr
    change x*(2*C)+t < C*(2*G)
    have hxg := Nat.mul_le_mul_right (2*C) (show x+1 ≤ G from hx')
    rw [Nat.add_mul,Nat.one_mul, show G*(2*C)=C*(2*G) by ac_rfl] at hxg
    omega
  · apply List.all_eq_true.mpr
    intro m hmem
    have hf := of_decide_eq_true (List.all_eq_true.mp hm.2 m hmem)
    obtain ⟨hb,hb'⟩ := hband m hmem
    have hm' : 0 < m := by omega
    have ht' : D*m*t < C*(2*G) := by
      calc
        _ < D*m*(2*R) := Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos hd hm')
        _ ≤ H*G*(2*R) :=
          Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left _ hb) hs)
        _ = _ := by unfold C; ac_rfl
    exact decide_eq_true (far_extension hd ht' hf)

private theorem common_mesh {D B : Nat} {ms : List Nat} (hd : 0 < D)
    (hb : ∀ m ∈ ms, m ≤ B ∧ B < 2*m) :
    ∃ R : Nat, 0 < R ∧ ∀ m ∈ ms, m*(2*D) ∣ R := by
  induction ms with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a l ih =>
    obtain ⟨R,hr,hR⟩ := ih (fun m hm => hb m (.tail _ hm))
    have hba := hb a (.head _)
    have ha : 0 < a := by omega
    refine ⟨a*(2*D)*R, Nat.mul_pos (Nat.mul_pos ha (by omega)) hr, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (hR _ hm) (Nat.dvd_mul_left _ _)

/-- No divisibility assumptions on the comparison grid G.
For Q³ distinct counts in (B/2,B], at most 3*D*H/Q of its sites
lie at relative distance ≥ 1/D from all sets of cell midpoints.
Here H may be any positive integer with H*G ≥ D*B. -/
theorem coverage_coarse {D G B Q H : Nat} {ms : List Nat} (hg : 0 < G)
    (hd : 2 ≤ D) (hh : 0 < H) (hs : D*B ≤ H*G)
    (hband : ∀ m ∈ ms, m ≤ B ∧ B < 2*m) (hnd : ms.Nodup)
    (hp : 0 < Q) (hq : Q^3 ≤ ms.length) :
    Q * (farSites D G ms).length ≤ 3 * D * H * G := by
  obtain ⟨R,hr,hR⟩ := common_mesh (by omega : 0 < D) hband
  have hN : 0 < H*R*(2*G) := Nat.mul_pos (Nat.mul_pos hh hr) (by omega)
  have hgrid (m : Nat) (hm : m ∈ ms) : m*(2*D) ∣ H*R*(2*G) := by
    exact Nat.dvd_trans (hR m hm) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
  have hf := coverage_counts hN hd hgrid hband hnd hp hq
  have ht := coarse_transfer (R:=R) (by omega : 0 < D) hh hs hband
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*R by omega)
  calc
    _ = Q*((farSites D G ms).length*(2*R)) := by rw [Nat.mul_assoc]
    _ ≤ Q*uncovered D (H*R*(2*G)) ms := Nat.mul_le_mul_left _ ht
    _ ≤ _ := hf
    _ = _ := by ac_rfl

end GreedyNominal

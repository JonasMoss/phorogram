module

public import LinearZero.RampPathBits
public import LinearZero.RampExpectedBits

/-!
# From proposed runs to a certified loss solver

A builder proposes grid arcs. The executable filter checks feasibility,
and the integer shortest path computes a loss and its occupied counts.
The remaining accuracy obligation is coverage by the proposals.
-/

@[expose] public section
namespace LinearZero.GridPath
open FreeCuts LossBits Adaptive
open Scan.Q.Bits (common common_pos)

variable {n D b : ℕ} {Y : Fin n → ℚ}

abbrev Builder (n : ℕ) := ℕ → (Fin n → ℚ) → List Arc

def scale (b : ℕ) (Y : Fin n → ℚ) := 2 ^ (11 + Nat.log 2 n + b) * common Y

theorem scale_pos (b : ℕ) (Y : Fin n → ℚ) : 0 < scale b Y :=
  Nat.mul_pos (by positivity) (common_pos Y)

def legal (Y : Fin n → ℚ) (D : ℕ) (a : Arc) : Prop :=
  a.src.2 < a.dst.2 ∧ a.mid.length + 1 ≤ 2*(a.dst.2-a.src.2) ∧
  a.knots.IsChain (fun t u => t.1 < u.1 ∧ t.2 ≤ u.2) ∧
  ∀ t ∈ a.knots, t.1 ≤ D ∧ t.2 ≤ n ∧
    Scan.Q.below Y ((t.1:ℚ)/D) ≤ t.2 ∧ t.2 ≤ Scan.Q.upto Y ((t.1:ℚ)/D)

instance (Y : Fin n → ℚ) (D : ℕ) (a : Arc) : Decidable (legal Y D a) := by
  unfold legal
  infer_instance

def arcs (G : Builder n) (b : ℕ) (Y : Fin n → ℚ) :=
  (G b Y).filter fun a => decide (legal Y (scale b Y) a)

def counts : List ℕ → List ℕ
  | j :: k :: t => if j < k then (k-j) :: counts (k :: t) else counts (k :: t)
  | _ => []

theorem counts_eq (l : List ℕ) : counts l = GapIntegral.increments l := by
  induction l using counts.induct <;> simp_all [counts,GapIntegral.increments]

def answer (n D : ℕ) (r : Row) : ℚ × List ℕ :=
  ((cost n D r).rat,counts (r.knots.map Prod.snd))

def solver (G : Builder n) : Solver n := fun b Y =>
  if spaced Y 0 then
    let D := scale b Y
    match solve n D (arcs G b Y) with
    | some r => answer n D r
    | none => (0,[])
  else (0,[])

theorem spaced_zero :
    spaced Y 0 ↔ (∀ i, Scan.Q.real Y i ∈ Set.Ioo (0:ℝ) 1) ∧
      Function.Injective (Scan.Q.real Y) := by
  have one (q : ℚ) : (q:ℝ) < 1 ↔ q < 1 := by norm_cast
  simp only [spaced,sub_zero,abs_pos,sub_ne_zero,Scan.Q.real,Set.mem_Ioo,
    Rat.cast_pos,one,Function.Injective,Rat.cast_inj]
  grind

variable {G : Builder n}

theorem good (hn : 0 < n) (hy : spaced Y 0) (G : Builder n) (b : ℕ) :
    Good (Scan.Q.real Y) (scale b Y) (arcs G b Y) := by
  have h (a) (ha : a ∈ arcs G b Y) : legal Y (scale b Y) a :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  refine ⟨hn, scale_pos _ _, ?_,?_,?_,fun a ha => (h a ha).1,fun a ha => (h a ha).2.1⟩
  · exact Cone.Graph.Table.origin (spaced_zero.mp hy).1
  · intro a ha
    obtain ⟨hc,ht⟩ := (h a ha).2.2
    exact ⟨fun t hm => ⟨(ht t hm).1,(ht t hm).2.1⟩,hc⟩
  intro a ha t ht
  have q := ((h a ha).2.2.2 t ht).2.2
  have eq : (decode (scale b Y) t).1 = (↑((t.1:ℚ)/scale b Y) : ℝ) := by
    simp [decode]
  change below _ _ ≤ _ ∧ _ ≤ upto _ _
  rw [eq,Scan.Q.below_real,Scan.Q.upto_real]
  exact q

/-- One nearly optimal path through the checked arcs suffices.
The builder does not have to identify the path. -/
def Covers (G : Builder n) : Prop :=
  ∀ b Y, spaced Y 0 → ∃ r, Walk (arcs G b Y) r ∧ r.last = (scale b Y,n) ∧
    value n (scale b Y) r ≤ GapIntegral.value (Scan.Q.real Y) + (tol b:ℝ)

theorem sound (hn : 0 < n) (hc : Covers G) : Sound (solver G) := by
  intro b Y hi hj
  have hy := spaced_zero.mpr ⟨hi,hj⟩
  obtain ⟨r,hr,he,le⟩ := hc b Y hy
  obtain ⟨s,hs,hp,ls⟩ := shortest (good hn hy G b) hr he
  obtain ⟨eq,_,_⟩ := rational_loss hn (scale_pos b Y) hp
  have hm : solver G b Y = answer n (scale b Y) s := by simp [solver,hy,hs]
  rw [hm]
  refine ⟨_,hp,?_,eq.symm,?_⟩
  · simp [GapIntegral.composition,answer,counts_eq,List.map_map,decode,Function.comp_def]
  obtain ⟨P,hP⟩ := exists_optimal ramp_density hn (fun i => Set.Ioo_subset_Icc_self (hi i))
  change ((eval n (scale b Y) s.knots).rat:ℝ) ∈ _
  rw [eq]
  exact ⟨by rw [GapIntegral.value_eq hj hP]; exact hP.2 _ hp,ls.trans le⟩

theorem common_le (hd : 0 < D) (h : Aligned (Scan.Q.real Y) D) : common Y ≤ D := by
  apply Nat.le_of_dvd hd
  refine Finset.lcm_dvd fun i _ => ?_
  obtain ⟨z,hz⟩ := h i
  have e : Y i = Rat.divInt z D := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity)]
    unfold Scan.Q.real at hz
    exact_mod_cast hz
  rw [e]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z D)

/-- The size guarantee holds even when the proposals miss the optimum. -/
theorem sized (hn : 0 < n) (G : Builder n) : Sized (solver G) := by
  intro b Y B D hd he ha
  have zero : Bounded (Cost.ofRat 0) (2 ^ outputBits n b B) :=
    ⟨by decide,one_le_pow₀ (by decide),Nat.zero_le _⟩
  unfold solver
  split
  · rename_i hy
    dsimp only
    split
    · rename_i r hr
      have hp := partition (good hn hy G b) hr
      have h := budget_le n b ((common_le hd ha).trans he)
      obtain ⟨_,hu,hv⟩ := rational_loss hn (scale_pos b Y) hp
      exact ofRat_bounded (hu.trans h) (hv.trans h)
    exact zero
  exact zero

end LinearZero.GridPath

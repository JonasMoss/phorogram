module

public import LinearZero.RampBoxSpec

/-!
# The coordinates of an occupied run

A coordinate is indexed by a cumulative count, including the possible
movable start at zero. The endpoint conditions cut the count intervals
down to singletons at the fixed marks. Compactness and monotonicity of
the count constraints identify the entire closed interval, even when
its endpoints coincide.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Cone.Graph.Run
open FreeCuts Rigid Set

variable {n : ℕ} {X : Fin n → ℝ} {a b t : Knot} {m : List Knot} {cs : List ℕ}

def locus (X : Fin n → ℝ) (a b : Knot) (k : ℕ) : Set ℝ :=
  {z | z ∈ Icc (0:ℝ) 1 ∧ (z,k) ∈ allowed X ∧
    (k = b.2 → z = b.1) ∧ (k = a.2 → k ≠ 0 → z = a.1)}

private theorem closed_imp (P : Prop) (z : ℝ) : IsClosed {x | P → x = z} := by
  by_cases hp : P
  · simp [hp]
  · simp [hp]

theorem locus_compact (X : Fin n → ℝ) (a b : Knot) (k : ℕ) :
    IsCompact (locus X a b k) := by
  change IsCompact (Icc (0:ℝ) 1 ∩ ({z | below X z ≤ k} ∩ {z | k ≤ upto X z} ∩
    ({z | k = b.2 → z = b.1} ∩ {z | k = a.2 → k ≠ 0 → z = a.1})))
  apply isCompact_Icc.inter_right
  exact ((closed_below X k).inter (closed_upto X k)).inter
    ((closed_imp (k = b.2) b.1).inter (by
      by_cases h : k = a.2
      · simpa [h] using closed_imp (a.2 ≠ 0) a.1
      · simp [h]))

theorem locus_interval {k : ℕ} (h : (locus X a b k).Nonempty) :
    locus X a b k = Icc (sInf (locus X a b k)) (sSup (locus X a b k)) := by
  have hc := locus_compact X a b k
  ext z
  constructor
  · intro hz
    exact ⟨csInf_le hc.bddBelow hz, le_csSup hc.bddAbove hz⟩
  · rintro ⟨hl,hu⟩
    obtain ⟨h₀,hm,hb,ha⟩ := hc.sInf_mem h
    obtain ⟨h₁,hn,hb',ha'⟩ := hc.sSup_mem h
    refine ⟨⟨h₀.1.trans hl, hu.trans h₁.2⟩,⟨(below_mono X hu).trans hn.1,
      hm.2.trans ?_⟩,fun he => le_antisymm (hu.trans_eq (hb' he)) ((hb he).symm.trans_le hl),
      fun he nz => le_antisymm (hu.trans_eq (ha' he nz)) ((ha he nz).symm.trans_le hl)⟩
    exact Finset.card_le_card fun i hi => by simp at hi ⊢; exact hi.trans hl

/-- Coordinates are used only at counts at most `n`. -/
def slot (n k : ℕ) := Fin.ofNat (n+1) k

theorem slot_val {k : ℕ} (h : k ≤ n) : (slot n k).val = k := by
  rw [slot, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)]

def point (X : Fin n → ℝ) (a b : Knot) (x : Fin (n+1) → ℝ) (k : ℕ) : Knot :=
  let S := locus X a b k
  (sInf S + (sSup S - sInf S) * x (slot n k),k)

theorem point_mem {x : Fin (n+1) → ℝ} (hx : x ∈ box _) {k : ℕ}
    (h : (locus X a b k).Nonempty) :
    (point X a b x k).1 ∈ locus X a b k := by
  have hl : 0 ≤ x (slot n k) := hx.1 _
  have hu : x (slot n k) ≤ 1 := hx.2 _
  obtain ⟨z,hz⟩ := h
  have he := locus_interval ⟨z,hz⟩
  rw [he] at hz ⊢
  have hh := sub_nonneg.mpr (hz.1.trans hz.2)
  dsimp only [point]
  constructor <;> nlinarith

private theorem coord_exists {l u z : ℝ} (h : z ∈ Icc l u) :
    ∃ x ∈ Icc (0:ℝ) 1, l + (u-l)*x = z := by
  rcases (h.1.trans h.2).eq_or_lt with he|hlt
  · exact ⟨0,⟨le_rfl, zero_le_one⟩,by linarith [h.1,h.2]⟩
  have hd := sub_pos.mpr hlt
  refine ⟨(z-l)/(u-l), ⟨div_nonneg (sub_nonneg.mpr h.1) hd.le,
    (div_le_one hd).mpr (by linarith [h.2])⟩,?_⟩
  rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem Realizes.count (h : Realizes X a b cs t m) : t.2 = a.2 := by
  rw [← h.1]
  split <;> simp_all

theorem Realizes.bound (h : Realizes X a b cs t m) (p : Knot) (hp : p ∈ t :: (m ++ [b])) :
    p.2 ≤ n := (h.2.2.2.knots p hp).1.2.trans (upto_le X _)

private theorem unique {s : List Knot} (h : s.IsChain (fun p q => p.2 < q.2))
    {p q : Knot} (hp : p ∈ s) (hq : q ∈ s) (he : p.2 = q.2) : p = q := by
  let R := fun p q : Knot => p.2 < q.2
  let : Trans R R R := ⟨fun h k => Nat.lt_trans h k⟩
  have hh : s.Pairwise R := List.IsChain.pairwise (R := R) h
  clear h
  induction hh with
  | nil => simp at hp
  | @cons r l hr _ ih =>
    rcases List.mem_cons.mp hp with rfl|hp' <;> rcases List.mem_cons.mp hq with rfl|hq'
    · rfl
    · exact ((hr q hq').ne he).elim
    · exact ((hr p hp').ne he.symm).elim
    · exact ih hp' hq'

theorem Realizes.locus (h : Realizes X a b cs t m) (p : Knot)
    (hp : p ∈ t :: (m ++ [b])) : p.1 ∈ Run.locus X a b p.2 := by
  have hmem := h.2.2.2.knots p hp
  refine ⟨hmem.2,hmem.1,fun he => congrArg Prod.fst (unique h.2.2.1 hp (by simp) he),
    fun he hz => ?_⟩
  have ht : t.2 ≠ 0 := h.count.trans he.symm ▸ hz
  have ht' := unique h.2.2.1 hp (List.mem_cons_self ..) (he.trans h.count.symm)
  rw [ht', ← h.1, ite_eq_right ht]

theorem Realizes.coords (h : Realizes X a b cs t m) :
    ∃ x ∈ box (Fin (n+1)), ∀ p ∈ t :: (m ++ [b]), point X a b x p.2 = p := by
  have aux (i : Fin (n+1)) : ∃ r ∈ Icc (0:ℝ) 1, ∀ p ∈ t :: (m ++ [b]), p.2 = i.val →
      sInf (Run.locus X a b p.2) + (sSup (Run.locus X a b p.2) -
        sInf (Run.locus X a b p.2)) * r = p.1 := by
    by_cases hi : ∃ p ∈ t :: (m ++ [b]), p.2 = i.val
    · obtain ⟨p,hp,eq⟩ := hi
      have hl := h.locus p hp
      rw [locus_interval ⟨_,hl⟩] at hl
      obtain ⟨r,hr,er⟩ := coord_exists hl
      refine ⟨r,hr,fun q hq e => ?_⟩
      rw [unique h.2.2.1 hq hp (e.trans eq.symm)]
      exact er
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,fun p hp e => (hi ⟨p,hp,e⟩).elim⟩
  choose x hx he using aux
  refine ⟨x, ⟨fun i => (hx i).1,fun i => (hx i).2⟩,fun p hp => ?_⟩
  exact Prod.ext (he _ p hp (slot_val (h.bound p hp)).symm) rfl

end LinearZero.Cone.Graph.Run

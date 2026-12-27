module

public import LinearZero.RampScan
public import FreeCuts.Exists

/-!
# Cover every optimum by records

A record fixes the right endpoint and the sequence of cumulative counts.
For this theorem all feasible placements of its inner knots are allowed.
At a boundary between records the position and count must both match.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Scan
open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {a b : Knot} {s : List Knot}

/-- A path read backwards through a specified finite set of records. The
part left of cumulative count zero is ignored. In a partition it is empty
of observations. -/
inductive Path (T : Finset (Knot × List ℕ)) : List Knot → Prop where
  | start {a : Knot} {u : List Knot} (h : a.2 = 0) : Path T (a :: u)
  | link {a b : Knot} {m u : List Knot}
      (entry : (b, (m ++ [a]).map Prod.snd) ∈ T)
      (inc : (b :: (m ++ [a])).IsChain (fun y x => x.2 < y.2))
      (rest : Path T (a :: u)) : Path T (b :: (m ++ a :: u))

private theorem peel (hn : 0 < n) (hX : Function.Injective X)
    (u m v : List Knot) (ho : IsOptimal ramp X (u.reverse ++ a :: (m.reverse ++ b :: v)))
    (hb : b = (1,n) ∨ ∃ i, X i = b.1)
    (hc : (b :: (m ++ [a])).IsChain (fun y x => x.2 < y.2))
    (hf : ∀ z ∈ m, ∀ i, X i ≠ z.1) :
    Path (records X) (b :: (m ++ a :: u)) := by
  induction u generalizing a b m v with
  | nil =>
    have ha : a = (0,0) := by simpa using ho.1.first
    have hr : Run X b (m ++ [a]) :=
      ⟨⟨[],v,by simpa using ho⟩, hc, by simpa using hf⟩
    exact .link (coverage hn hX (by simp) hr hb) hc (.start (by simp [ha]))
  | cons c u ih =>
    have hr : Run X b (m ++ [a]) :=
      ⟨⟨(c :: u).reverse,v,by simpa using ho⟩, hc, by simpa using hf⟩
    have entry := coverage hn hX (by simp) hr hb
    by_cases ha : a.2 = 0
    · exact .link entry hc (.start ha)
    have ho' : IsOptimal ramp X (u.reverse ++ c :: a :: (m.reverse ++ b :: v)) := by
      simpa using ho
    have ca := occupied hn _ c a _ ho' (Nat.pos_of_ne_zero ha)
    by_cases hit : ∃ i, X i = a.1
    · apply Path.link entry hc
      exact ih (a := c) (b := a) [] (m.reverse ++ b :: v) (by simpa using ho')
        (.inr hit) (by simp [ca]) (by simp)
    have hc' : (b :: (m ++ [a]) ++ [c]).IsChain (fun y x => x.2 < y.2) := by
      refine List.isChain_append.mpr ⟨hc, by simp, ?_⟩
      change ∀ x ∈ ((b :: m) ++ [a]).getLast?, ∀ y ∈ [c].head?, y.2 < x.2
      rw [List.getLast?_concat]
      simpa using ca
    have nex := ih (a := c) (b := b) (m ++ [a]) v (by simpa using ho') hb
      (by simpa using hc') (by
        intro z hz i
        rcases List.mem_append.mp hz with h|h
        · exact hf z h i
        · obtain rfl : z = a := by simpa using h
          exact fun h => hit ⟨i,h⟩)
    simpa using nex

/-- The polynomial table covers the entire occupied part of every optimum. -/
theorem optimal_path (hn : 0 < n) (hX : Function.Injective X)
    (ho : IsOptimal ramp X s) : Path (records X) s.reverse := by
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp ho.1.last
  cases hu : u.reverse with
  | nil =>
    have h : u = [] := by simpa using congrArg List.reverse hu
    subst u
    have h1 : n = 0 := by simpa using ho.1.first
    omega
  | cons a v =>
    have h : u = v.reverse ++ [a] := by simpa using congrArg List.reverse hu
    have ho' : IsOptimal ramp X (v.reverse ++ a :: [(1,n)]) := by simpa [h] using ho
    have ha := occupied hn _ a (1,n) [] ho' hn
    simpa [hu] using peel (a := a) (b := (1,n)) hn hX v [] [] (by simpa using ho')
      (.inl rfl) (by simp [ha]) (by simp)

/-- The admissible partitions described by the table. No optimality
assumption, stationarity test, or algebraic root occurs in this predicate. -/
def Feasible (X : Fin n → ℝ) (s : List Knot) : Prop :=
  IsPartition X s ∧ Path (records X) s.reverse

/-- Optimizing over the table preserves the complete set of optima. -/
theorem optimal_iff (hn : 0 < n) (hX : Function.Injective X)
    (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) :
    IsOptimal ramp X s ↔ Feasible X s ∧
      ∀ t, Feasible X t → loss ramp n s ≤ loss ramp n t := by
  constructor
  · intro h
    exact ⟨⟨h.1,optimal_path hn hX h⟩,fun t ht => h.2 t ht.1⟩
  · rintro ⟨hs,le⟩
    obtain ⟨t,ht⟩ := exists_optimal ramp_density hn inside
    exact ⟨hs.1,fun w hw => (le t ⟨ht.1,optimal_path hn hX ht⟩).trans (ht.2 w hw)⟩

end LinearZero.Scan

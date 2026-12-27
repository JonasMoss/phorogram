module

public import LinearZero.RampInitialCoverage

/-! # Coverage of the executable ramp proposals by following a trimmed optimum -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath
open FreeCuts Rigid Adaptive Cone.Graph
open Scan.Q (real knot edges)

variable {n : ℕ} {Y : Fin n → ℚ} {a b : Knot} {u m v : List Knot}

private theorem extract (hn : 0 < n) (hy : spaced Y 0)
    (ho : IsOptimal ramp (real Y) (u ++ a :: (m.reverse ++ b :: v)))
    (hb : b = (1,n) ∨ ∃ i, real Y i = b.1)
    (hc : (b :: (m ++ [a])).IsChain (fun y x => x.2 < y.2))
    (hf : ∀ z ∈ m, ∀ i, real Y i ≠ z.1)
    (ha : a.2 = 0 ∨ ∃ i, real Y i = a.1) :
    ∃ e : ↥(edges Y), knot e.val.2.1 = b ∧ SegmentData Y e a m.reverse := by
  have inj := (spaced_zero.mp hy).2
  have hr : Scan.Run (real Y) b (m ++ [a]) :=
    ⟨⟨u,v,by simpa using ho⟩,hc,by simpa using hf⟩
  have entry := Scan.coverage hn inj (by simp) hr hb
  have bd : a.2 = 0 ∨ a ∈ Scan.ends (real Y) := by
    rcases ha with ha|⟨i,hi⟩
    · exact .inl ha
    right
    obtain ⟨l,r⟩ := ho.1.count a (by simp)
    have hd := upto_le_succ inj a.1
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    rcases (show below (real Y) a.1 = a.2 ∨ upto (real Y) a.1 = a.2 by omega) with e|e
    · exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext hi (by simpa [hi])⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext hi (by simpa [hi])⟩)
  have seg : Segment (real Y) (a :: (m.reverse ++ [b])) := by
    have hp : IsPartition (real Y) (u ++ (a :: (m.reverse ++ [b])) ++ v) := by
      simpa using ho.1
    refine ⟨(List.isChain_append.mp (List.isChain_append.mp hp.chain).1).2.1,?_⟩
    intro x hx
    have mem := List.mem_append_left v (List.mem_append_right u hx)
    exact ⟨hp.count _ mem,hp.mem_Icc _ mem⟩
  obtain ⟨he,_,hv⟩ := Table.from_record bd entry hc seg
  rw [Scan.Q.edges_real] at he
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp he
  simp only [Scan.Q.key,Prod.mk.injEq] at eq
  refine ⟨⟨k,hk⟩,eq.2.1,?_,⟨u,v,?_⟩,by simpa using hf⟩
  · simp only [eq.1,eq.2.1,eq.2.2]
    exact hv
  · simpa only [eq.2.1] using ho

private theorem peel (hn : 0 < n) (hy : spaced Y 0) (d : ℕ)
    (u m v : List Knot) (ho : IsOptimal ramp (real Y) (u.reverse ++ a :: (m.reverse ++ b :: v)))
    (ht : Approx.Trimmed (u.reverse ++ a :: (m.reverse ++ b :: v)))
    (hb : b = (1,n) ∨ ∃ i, real Y i = b.1)
    (hc : (b :: (m ++ [a])).IsChain (fun y x => x.2 < y.2))
    (hf : ∀ z ∈ m, ∀ i, real Y i ≠ z.1) :
    Reaches hn d Y (u.reverse ++ a :: (m.reverse ++ [b])) b := by
  induction u generalizing a b m v with
  | nil =>
    have ha : a = (0,0) := by simpa using ho.1.first
    obtain ⟨e,he,h⟩ := extract hn hy ho hb hc hf (.inl (by simp [ha]))
    have h0 : a.2 = 0 := by simp [ha]
    have ha' : a = knot e.val.1 := by rw [h.origin_eq h0,Scan.Q.knot_zero,ha]
    have hroot : Reaches hn d Y [a] a := by rw [ha]; exact root_reaches hn hy d
    simpa only [he,List.reverse_nil,List.nil_append,List.singleton_append] using h.fixed hy ha' hroot
  | cons c u ih =>
    have ho' : IsOptimal ramp (real Y) (u.reverse ++ c :: a :: (m.reverse ++ b :: v)) := by
      simpa using ho
    have ht' : Approx.Trimmed (u.reverse ++ c :: a :: (m.reverse ++ b :: v)) := by
      simpa using ht
    by_cases ha : a.2 = 0
    · obtain ⟨e,he,h⟩ := extract hn hy ho hb hc hf (.inl ha)
      have le := (step ho'.1).2.2.2
      have hc0 : c.2 = 0 := by omega
      have hx := ht' _ _ _ _ rfl (hc0.trans ha.symm)
      have hcz : c = (0,0) := Prod.ext hx hc0
      have hu : u = [] := by
        cases u with
        | nil => rfl
        | cons p u =>
          have ho'' : IsOptimal ramp (real Y)
              (u.reverse ++ p :: c :: a :: (m.reverse ++ b :: v)) := by simpa using ho'
          obtain ⟨h0,hlt,_⟩ := step ho''.1
          linarith
      subst u
      subst c
      subst b
      exact h.initial hn hy d ha (v := v) (by simpa using ho')
    have ca := occupied hn _ c a _ ho' (Nat.pos_of_ne_zero ha)
    by_cases hit : ∃ i, real Y i = a.1
    · obtain ⟨e,he,h⟩ := extract hn hy ho hb hc hf (.inr hit)
      have ha' : a = knot e.val.1 := by simpa [ha] using h.valid.1
      have prev := ih (a := c) (b := a) [] (m.reverse ++ b :: v) (by simpa using ho')
        (by simpa using ht') (.inr hit) (by simp [ca]) (by simp)
      simpa [he] using h.fixed hy ha' prev
    have hc' : (b :: (m ++ [a]) ++ [c]).IsChain (fun y x => x.2 < y.2) := by
      refine List.isChain_append.mpr ⟨hc,by simp,?_⟩
      change ∀ x ∈ ((b :: m) ++ [a]).getLast?, ∀ y ∈ [c].head?, y.2 < x.2
      rw [List.getLast?_concat]
      simpa using ca
    have nex := ih (a := c) (b := b) (m ++ [a]) v (by simpa using ho')
      (by simpa using ht') hb (by simpa using hc') (by
        intro z hz i
        rcases List.mem_append.mp hz with h|h
        · exact hf z h i
        · obtain rfl : z = a := by simpa using h
          exact fun h => hit ⟨i,h⟩)
    simpa using nex

/-- Every trimmed optimum can be followed through the generated proposals. -/
theorem reaches_optimal (hn : 0 < n) (hy : spaced Y 0) (d : ℕ)
    {P : List Knot} (ho : IsOptimal ramp (real Y) P) (ht : Approx.Trimmed P) :
    Reaches hn d Y P (1,n) := by
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp ho.1.last
  cases hu : u.reverse with
  | nil =>
    have h : u = [] := by simpa using congrArg List.reverse hu
    subst u
    have h1 : n = 0 := by simpa using ho.1.first
    omega
  | cons a v =>
    have h : u = v.reverse ++ [a] := by simpa using congrArg List.reverse hu
    have ho' : IsOptimal ramp (real Y) (v.reverse ++ a :: [(1,n)]) := by simpa [h] using ho
    have ha := occupied hn _ a (1,n) [] ho' hn
    simpa [h] using peel (a := a) (b := (1,n)) hn hy d v [] [] (by simpa using ho')
      (by simpa [h] using ht) (.inl rfl) (by simp [ha]) (by simp)

theorem follows (hn : 0 < n) : Follows hn := by
  intro d Y hy
  obtain ⟨P,hp⟩ := exists_optimal ramp_density hn
    (fun i => Set.Ioo_subset_Icc_self ((spaced_zero.mp hy).1 i))
  obtain ⟨Q,hq,_,_,ht⟩ := Approx.trim hn hp
  obtain ⟨r,hr,he,hm⟩ := reaches_optimal hn hy d hq ht
  refine ⟨r,Q,hr,decode_inj (scale_pos d Y) ?_,hq,ht,hm⟩
  have hd : (0:ℝ) < scale d Y := by exact_mod_cast scale_pos d Y
  rw [he]
  simp [LossBits.decode,hd.ne']

/-- Coverage for the actual rational generator, for all precisions and
all distinct rational samples in the open unit interval, including ties. -/
theorem covers (hn : 0 < n) : Covers (generate hn) :=
  covers_of_follows hn (follows hn)

theorem solver_sound (hn : 0 < n) : Sound (solver (generate hn)) :=
  sound hn (covers hn)

open MeasureTheory GapIntegral

/-- A successful integer round certifies the entire optimal composition
on the true input. This implication has no probabilistic hypothesis. -/
theorem round_exact (hn : 0 < n) {X : Fin n → ℝ} (hi : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    {j : ℕ} {c : List ℕ} (h : round hn j (digits X (bits n j)) = some c) :
    (∀ Q, IsOptimal ramp X Q → composition Q = c) ∧
    mMin ramp X = c.length ∧ mMax ramp X = c.length := by
  unfold round at h
  rw [LossBits.checkInt_eq hn] at h
  exact exact_result hn (solver_sound hn) hi h

/-- Expected digits, query allowance, and specified arithmetic charges
for the executable solver. There is no remaining solver hypothesis. -/
theorem expected (hn : 0 < n)
    {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    let S := solver (generate hn)
    (∫⁻ X, spent S (readCost n) X ∂sampleLaw p n) ≤ ↑(n * (bits n 0 + J + 2)) ∧
    (∫⁻ X, spent S (fun _ => ↑(2*n+1)) X ∂sampleLaw p n) ≤ ↑((2*n+1) * (J+3)) ∧
    (∫⁻ X, accounted S (charge hn) X ∂sampleLaw p n) ≤ bound n J coefficient 16 ∧
    ∀ᵐ X ∂sampleLaw p n, ∃ j c, X ∈ reached S j ∧
      round hn j (digits X (bits n j)) = some c ∧
      (∀ Q, IsOptimal ramp X Q → composition Q = c) ∧
      mMin ramp X = c.length ∧ mMax ramp X = c.length :=
  ⟨expected_input_bits hn (solver_sound hn) hp hM hden hJ,
   expected_queries hn (solver_sound hn) hp hM hden hJ,
   expected_oracle hn (covers hn) hp hM hden hJ⟩

end LinearZero.GridPath

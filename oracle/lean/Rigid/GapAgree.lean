module

public import Rigid.GapInterface
public import Rigid.BridgeOptimal
public import Rigid.SharedInput
public import Rigid.Unique
import Mathlib.Tactic

/-!
# The gap is at most the count of the hard intervals

Let `K` be a list of cuts. All its places are knots of all best histograms, with left counts. On an
easy interval all best histograms agree, and on a hard one each has at most `winHi` bins. So the
greatest and the least number of bins differ by at most `hardCount` (`gap_le_hardCount`).
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts FreeCuts.Notch
open OracleCount (draw densLaw H1Density)
open OracleCount.CLT (CritAt winHi winCounts_bdd mem_winCounts lipOn_of h1_of_lip)

variable {n : ℕ} {f f' f'' g : ℝ → ℝ} {X : Fin n → ℝ} {a b δ : ℝ} {p q : Knot}
  {s s' u u' v v' m : List Knot}

/-! ### A continuous target -/

/-- A continuous function on the line with the values of `f` on [0,1]. The law is the same. -/
theorem Smooth2.exists_ext (hf : Smooth2 f f' f'') : ∃ g, Continuous g ∧
    (∀ x ∈ Icc (0 : ℝ) 1, g x = f x) ∧ densLaw g = densLaw f ∧ H1Density g := by
  obtain ⟨K, hK⟩ := lipOn_of hf.lip
  obtain ⟨g, hg, he⟩ := hK.extend_real
  have hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x := fun x hx => (he hx).symm
  refine ⟨g, hg.continuous, hgf, OracleCount.densLaw_congr hgf,
    h1_of_lip (fun x hx => by rw [hgf x hx]; exact hf.pos x hx)
      (hg.lipschitzOnWith (s := Icc 0 1)) (Eq.trans ?_ hf.density.total)⟩
  refine intervalIntegral.integral_congr fun x hx => hgf x ?_
  rwa [uIcc_of_le zero_le_one] at hx

theorem monotone_congr (hgf : ∀ x ∈ Icc a b, g x = f x)
    (h : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) :
    StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b) :=
  h.imp (fun h => h.congr fun x hx => (hgf x hx).symm)
    fun h => h.congr fun x hx => (hgf x hx).symm

/-- `Arcs` depends on the values on [0,1] only. -/
theorem Arcs.congr (h : Arcs f) (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x) : Arcs g where
  pos x hx := by rw [hgf x hx]; exact h.pos x hx
  smooth := by
    obtain ⟨f', h1, h2⟩ := h.smooth
    exact ⟨f', h1, fun x hx => (h2 x hx).congr hgf (hgf x hx)⟩
  mass := by
    refine (intervalIntegral.integral_congr fun x hx => hgf x ?_).trans h.mass
    rwa [uIcc_of_le zero_le_one] at hx
  crit := by
    obtain ⟨Z, h1, h2⟩ := h.crit
    refine ⟨Z, fun z hz => (h1 z hz).imp fun α h => h.congr hgf, fun a b ha hab hb hZ => ?_⟩
    exact monotone_congr (fun x hx => hgf x ⟨ha.trans hx.1, hx.2.trans hb⟩) (h2 a b ha hab hb hZ)

/-! ### One interval -/

/-- On each interval between two knots with left counts a best histogram has at most `winHi`
bins. -/
theorem bins_le_winHi (hg : Continuous g) (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x) (hn : 0 < n)
    (hX : Function.Injective X) (h : IsOptimal f X (u ++ p :: (m ++ q :: v)))
    (hp : p.2 = below X p.1) (hq : q.2 = below X q.1) :
    (bins (p :: (m ++ [q])) : ℝ) ≤ winHi g n p.1 q.1 (draw n X) := by
  have hpq := (places h.1).1
  obtain ⟨h1, h2⟩ := winMin_part hg hgf hX h hp hq
  exact Nat.cast_le.2 (le_csSup (winCounts_bdd hg hn hpq _)
    ((mem_winCounts hg hn hpq).2 ⟨_, _, h1, h2⟩))

/-- The observations between two left counts. -/
theorem below_add_cnt (X : Fin n → ℝ) (hab : a < b) :
    below X a + OracleCount.AlmostSure.cnt (draw n X) a b = below X b := by
  have h := markCnt_draw X (fun _ => false) hab
  rw [OracleCount.CLT.markCnt, OracleCount.CLT.markSet_false rfl rfl] at h
  simpa [markNum, OracleCount.AlmostSure.cnt] using h

/-- The places of a knot in the rest of a partition. -/
theorem split_tail (h : IsPartition X (u ++ p :: v)) (hq : q ∈ u ++ p :: v) (hpq : p.1 < q.1) :
    ∃ m w, v = m ++ q :: w := by
  have h1 := List.pairwise_append.1 (pairwise h)
  rcases List.mem_append.1 hq with hq | hq
  · exact absurd (h1.2.2 q hq p (by simp)).1 hpq.not_gt
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact absurd hpq (lt_irrefl _)
    · exact List.append_of_mem hq

/-- Two parts with the same knots are equal. -/
theorem part_eq {m' : List Knot} (h : IsPartition X (u ++ p :: (m ++ q :: v)))
    (h' : IsPartition X (u' ++ p :: (m' ++ q :: v')))
    (hz : ∀ z : Knot, p.1 ≤ z.1 → z.1 ≤ q.1 →
      (z ∈ u ++ p :: (m ++ q :: v) ↔ z ∈ u' ++ p :: (m' ++ q :: v'))) : m = m' := by
  have key {u u' v v' m m' : List Knot} (h : IsPartition X (u ++ p :: (m ++ q :: v)))
      (h' : IsPartition X (u' ++ p :: (m' ++ q :: v')))
      (hz : ∀ z : Knot, p.1 ≤ z.1 → z.1 ≤ q.1 →
        (z ∈ u ++ p :: (m ++ q :: v) → z ∈ u' ++ p :: (m' ++ q :: v'))) (z : Knot)
      (hm : z ∈ m) : z ∈ m' := by
    obtain ⟨-, -, h1, -⟩ := places h
    obtain ⟨-, k1, -, k2⟩ := places h'
    obtain ⟨h2, h3⟩ := h1 z hm
    have h4 := hz z h2.le h3.le (by simp [hm])
    simp only [List.mem_append, List.mem_cons] at h4
    rcases h4 with h4 | rfl | h4 | rfl | h4
    · exact absurd (k1 z h4) h2.not_gt
    · exact absurd h2 (lt_irrefl _)
    · exact h4
    · exact absurd h3 (lt_irrefl _)
    · exact absurd (k2 z h4) h3.not_gt
  have : Std.Irrefl fun p q : Knot => p.1 < q.1 := ⟨fun p => lt_irrefl p.1⟩
  have pw {u v m : List Knot} (h : IsPartition X (u ++ p :: (m ++ q :: v))) :
      m.Pairwise fun p q : Knot => p.1 < q.1 := by
    refine ((pairwise h).imp fun h => h.1).sublist ?_
    exact ((List.sublist_append_left m _).cons p).trans (List.sublist_append_right _ _)
  exact (pw h).eq_of_mem_iff (pw h') fun {z} => ⟨key h h' (fun z a b => (hz z a b).1) z,
    key h' h (fun z a b => (hz z a b).2) z⟩

/-! ### All intervals -/

/-- What `Agreement` says about one sample. -/
def AgreeAt (f : ℝ → ℝ) (X : Fin n → ℝ) (δ : ℝ) : Prop := ∀ p q : Knot, p.1 < q.1 → q.1 ≤ p.1 + δ →
  (StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1)) →
  3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2 →
  (∀ s, IsOptimal f X s → p ∈ s ∧ q ∈ s) →
  ∀ s s', IsOptimal f X s → IsOptimal f X s' →
    ∀ z : Knot, p.1 ≤ z.1 → z.1 ≤ q.1 → (z ∈ s ↔ z ∈ s')

/-- Two best histograms to the right of a cut. -/
theorem tail_le_hardCount (hg : Continuous g) (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x) (hn : 0 < n)
    (hX : Function.Injective X) (hD : AgreeAt f X δ) :
    ∀ (K : List ℝ) (a : ℝ) (u u' v v' : List Knot),
    (a :: K).IsChain (· < ·) → (a :: K).getLast? = some 1 →
    (∀ τ ∈ a :: K, ∀ s, IsOptimal f X s → (τ, below X τ) ∈ s) →
    IsOptimal f X (u ++ (a, below X a) :: v) → IsOptimal f X (u' ++ (a, below X a) :: v') →
    (bins ((a, below X a) :: v) : ℝ) - bins ((a, below X a) :: v') ≤
      hardCount g n δ (draw n X) (a :: K)
  | [], a, u, u', v, v', _, hl, _, h, _ => by
    simp only [List.getLast?_singleton, Option.some_inj] at hl
    subst hl
    have hv : v = [] := by
      cases v with
      | nil => rfl
      | cons z v =>
        have h1 := (List.pairwise_append.1 (pairwise h.1)).2.1
        have h2 := ((List.pairwise_cons.1 h1).1 z (by simp)).1
        exact absurd (place_unit h.1 (z := z) (by simp)).2 (not_le.2 h2)
    subst hv
    simp [bins, hardCount]
  | b :: K, a, u, u', v, v', hc, hl, hK, h, h' => by
    rw [List.isChain_cons_cons] at hc
    have hb : ∀ s, IsOptimal f X s → (b, below X b) ∈ s := hK b (by simp)
    obtain ⟨m, w, rfl⟩ := split_tail h.1 (hb _ h) hc.1
    obtain ⟨m', w', rfl⟩ := split_tail h'.1 (hb _ h') hc.1
    have e (u m w : List Knot) : u ++ (a, below X a) :: (m ++ (b, below X b) :: w) =
        (u ++ (a, below X a) :: m) ++ (b, below X b) :: w := by simp
    have h1 := tail_le_hardCount hg hgf hn hX hD K b (u ++ (a, below X a) :: m)
      (u' ++ (a, below X a) :: m') w w' hc.2 (by simpa [List.getLast?_cons] using hl)
      (fun τ hτ => hK τ (List.mem_cons_of_mem _ hτ)) (by rw [← e]; exact h) (by rw [← e]; exact h')
    have h2 (m w : List Knot) : bins ((a, below X a) :: (m ++ (b, below X b) :: w)) =
        bins ((a, below X a) :: (m ++ [(b, below X b)])) + bins ((b, below X b) :: w) := by
      rw [← List.cons_append, bins_append, List.cons_append]
    have h3 : (bins ((a, below X a) :: (m ++ [(b, below X b)])) : ℝ) -
        bins ((a, below X a) :: (m' ++ [(b, below X b)])) ≤
          open scoped Classical in if Easy g n δ (draw n X) a b then 0
            else winHi g n a b (draw n X) := by
      split_ifs with hE
      · -- the parts agree
        have ha0 := place_unit h.1 (z := (a, below X a)) (by simp)
        have hb0 := place_unit h.1 (z := (b, below X b)) (by simp)
        have hab : ∀ x ∈ Icc a b, f x = g x := fun x hx =>
          (hgf x ⟨ha0.1.trans hx.1, hx.2.trans hb0.2⟩).symm
        obtain ⟨e1, e2, e3⟩ := hE
        have h4 := hD (a, below X a) (b, below X b) hc.1 e1 (monotone_congr hab e2) (by
          have h5 : ∫ x in a..b, f x = ∫ x in a..b, g x :=
            intervalIntegral.integral_congr fun x hx => hab x (by rwa [uIcc_of_le hc.1.le] at hx)
          simp only
          rw [h5, ← below_add_cnt X hc.1]
          push_cast; linarith) (fun s hs => ⟨hK a (by simp) s hs, hb s hs⟩) _ _ h h'
        rw [part_eq h.1 h'.1 h4, sub_self]
      · have h4 := bins_le_winHi hg hgf hn hX h rfl rfl
        have : (0 : ℝ) ≤ bins ((a, below X a) :: (m' ++ [(b, below X b)])) := Nat.cast_nonneg _
        simp only at h4
        linarith
    rw [h2 m w, h2 m' w', hardCount]
    push_cast
    linarith

/-- **The gap is at most the count of the hard intervals.** -/
theorem gap_le_hardCount (hf : IsDensity f) (hg : Continuous g)
    (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x) (hn : 0 < n) (hX : Function.Injective X)
    (hX' : ∀ i, X i ∈ Ioo (0 : ℝ) 1) (hD : AgreeAt f X δ) {K : List ℝ}
    (hK : CutList g n (draw n X) K) :
    (mMax f X : ℝ) - mMin f X ≤ hardCount g n δ (draw n X) K := by
  obtain ⟨s₀, h₀⟩ := exists_optimal hf hn fun i => Ioo_subset_Icc_self (hX' i)
  obtain ⟨s, h, e⟩ := h₀.exists_mMax
  obtain ⟨s', h', e'⟩ := h₀.exists_mMin
  obtain ⟨K, rfl⟩ := List.head?_eq_some_iff.1 hK.first
  -- all places of K are shared
  have hmem : ∀ τ ∈ (0 : ℝ) :: K, ∀ s, IsOptimal f X s → (τ, below X τ) ∈ s := by
    intro τ hτ s hs
    have pw := List.isChain_iff_pairwise.1 hK.chain
    have h0 : τ = 0 ∨ 0 < τ :=
      (List.mem_cons.1 hτ).imp id fun h => (List.pairwise_cons.1 pw).1 τ h
    have h1 : τ = 1 ∨ τ < 1 := by
      obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 hK.last
      rw [ht] at hτ pw
      rcases List.mem_append.1 hτ with h | h
      · exact .inr ((List.pairwise_append.1 pw).2.2 τ h 1 (by simp))
      · exact .inl (List.mem_singleton.1 h)
    obtain ⟨m0, m1⟩ := ends_mem hs.1
    rcases h0 with rfl | h0
    · rw [below_zero hX']; exact m0
    rcases h1 with rfl | h1
    · rw [below_one hX']; exact m1
    obtain ⟨c, d, hc, hd, hτ'⟩ := hK.cut τ hτ h0 h1
    exact mem_of_splits hg hgf hX hX' hs hc hd hτ'
  have start {s : List Knot} (hs : IsOptimal f X s) : ∃ v, s = [] ++ (0, below X 0) :: v := by
    rw [below_zero hX']; exact List.head?_eq_some_iff.1 hs.1.first
  obtain ⟨v, rfl⟩ := start h
  obtain ⟨v', rfl⟩ := start h'
  have := tail_le_hardCount hg hgf hn hX hD K 0 [] [] v v' hK.chain hK.last hmem h h'
  rw [← e, ← e']
  exact this

end Rigid

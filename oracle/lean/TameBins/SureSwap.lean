module

public import TameBins.ZoneCompCount
import Mathlib.Tactic

/-!
# Exchange in a block, for sums over the bins

`tot g c` is the sum of the weights `g k` over the contents `k`, and `cont I s` are the contents of the
bins of `s` in `I`. On a block with cuts near both ends (`Zone.Setting`) the middle part of a best
histogram and the middle part of a best part on the block may be exchanged (`block_swap`). The weight
`1` gives the number of bins, and the weight of one `k` gives the number of bins with `k` observations.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open FreeCuts (Knot below upto loss bins)
open FreeCuts.Notch (loss_middle)
open Rigid (IsSeg)
open Rest (inside steps_iff inside_univ inside_filter)
open Zone (Held Setting)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D I : Set ℝ} {s t u v m m' : List Knot} {p q x y : Knot}
  {a b p₀ q₀ a₁ b₁ a₃ b₃ Y Y₁ Y₂ : ℝ} {A : Set Knot} {g : ℕ → ℝ}

/-- The sum of the weights of the contents. -/
def tot (g : ℕ → ℝ) (c : List ℕ) : ℝ := (c.map g).sum

theorem tot_append (g : ℕ → ℝ) (c c' : List ℕ) : tot g (c ++ c') = tot g c + tot g c' := by
  simp [tot]

theorem tot_le (hg : ∀ k, |g k| ≤ 1) : ∀ c, |tot g c| ≤ c.length
  | [] => by simp [tot]
  | k :: c => by
    have h1 := abs_add_le (g k) (tot g c)
    have h2 := tot_le hg c
    have h3 := hg k
    simp only [tot, List.map_cons, List.sum_cons, List.length_cons] at h1 h2 ⊢
    push_cast; linarith

/-- The contents of the bins in `I`. -/
def cont (I : Set ℝ) (s : List Knot) : List ℕ := by
  classical exact contents (s.filter fun p => p.1 ∈ I)

theorem cont_all (h : ∀ z ∈ s, z.1 ∈ I) : cont I s = contents s := by
  classical
  rw [cont, List.filter_eq_self.2 fun z hz => decide_eq_true (h z hz)]

theorem cont_length (hI : I.OrdConnected) (h : Steps s) : (cont I s).length = inside I s := by
  classical
  rw [cont, inside_filter hI s h, inside_univ, contents_length]

theorem contents_split (u v : List Knot) (x : Knot) :
    contents (u ++ x :: v) = contents (u ++ [x]) ++ contents (x :: v) := by
  induction u with
  | nil => simp [contents]
  | cons p u ih => cases u with
    | nil => simp only [List.cons_append, List.nil_append, contents]; split_ifs <;> simp
    | cons q u =>
      simp only [List.cons_append, contents] at ih ⊢
      rw [ih]; split_ifs <;> simp

/-- Two lists with the same knots in `I` have the same bins in `I`. -/
theorem cont_congr (h : Steps s) (h' : Steps t) (e : ∀ z : Knot, z.1 ∈ I → (z ∈ s ↔ z ∈ t)) :
    cont I s = cont I t := by
  classical
  have k {s : List Knot} (h : Steps s) : (s.filter fun p => p.1 ∈ I).Pairwise
      fun a b => a.1 < b.1 ∧ a.2 ≤ b.2 := (steps_iff.1 h).filter _
  rw [cont, cont]
  congr 1
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1.1 h2.1.asymm) (k h) (k h')
    ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun z => ?_)
  · exact (k h).imp fun h1 e => (e ▸ h1.1).false
  · exact (k h').imp fun h1 e => (e ▸ h1.1).false
  · simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨(e z h.2).1 h.1, h.2⟩, fun h => ⟨(e z h.2).2 h.1, h.2⟩⟩

/-- **The bins between two knots and the others.** The first and last list do not depend on `m`. -/
theorem cont_middle (u v : List Knot) (h1 : a ≤ x.1) (h2 : y.1 ≤ b) : ∃ L R : List ℕ,
    ∀ m, Steps (u ++ x :: (m ++ y :: v)) →
      cont (Icc a b) (u ++ x :: (m ++ y :: v)) = L ++ (contents (x :: (m ++ [y])) ++ R) ∧
      L = cont (Icc a x.1) (u ++ x :: (m ++ y :: v)) ∧
      R = cont (Icc y.1 b) (u ++ x :: (m ++ y :: v)) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Set ℝ, I = Icc a b := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Set ℝ, J = Icc a x.1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Set ℝ, K = Icc y.1 b := ⟨_, rfl⟩
  rw [← hI, ← hJ, ← hK]
  refine ⟨contents (u.filter (fun p => p.1 ∈ I) ++ [x]),
    contents (y :: v.filter fun p => p.1 ∈ I), fun m h => ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := Gap.places h
  have hx : x.1 ∈ I := hI ▸ ⟨h1, h3.le.trans h2⟩
  have hy : y.1 ∈ I := hI ▸ ⟨h1.trans h3.le, h2⟩
  have none {l : List Knot} {S : Set ℝ} (h : ∀ z ∈ l, z.1 ∉ S) :
      l.filter (fun p => p.1 ∈ S) = [] := List.filter_eq_nil_iff.2 fun z hz => by simpa using h z hz
  refine ⟨?_, ?_, ?_⟩
  · have e : m.filter (fun p => p.1 ∈ I) = m := List.filter_eq_self.2 fun z hz =>
      decide_eq_true (hI ▸ ⟨h1.trans (h5 z hz).1.le, (h5 z hz).2.le.trans h2⟩)
    simp only [cont, List.filter_append, List.filter_cons, hx, hy, decide_true, ite_true, e]
    rw [contents_split, ← List.cons_append, contents_split (x :: m)]
    rfl
  · have e1 : u.filter (fun p => p.1 ∈ J) = u.filter fun p => p.1 ∈ I :=
      List.filter_congr fun z hz => decide_eq_decide.2 (by
        rw [hI, hJ]
        exact ⟨fun h => ⟨h.1, h.2.trans (h3.le.trans h2)⟩, fun h => ⟨h.1, (h4 z hz).le⟩⟩)
    have e2 := none (S := J) fun z hz => by rw [hJ]; exact fun h => h.2.not_gt (h5 z hz).1
    have e3 := none (S := J) fun z hz => by
      rw [hJ]; exact fun h => h.2.not_gt (h3.trans (h6 z hz))
    have hx' : x.1 ∈ J := hJ ▸ ⟨h1, le_rfl⟩
    have hy' : y.1 ∉ J := by rw [hJ]; exact fun h => h.2.not_gt h3
    simp only [cont, List.filter_append, List.filter_cons, hx', hy', decide_true, decide_false,
      ite_true, e1, e2, e3, List.nil_append]
    simp
  · have e1 := none (S := K) fun z hz => by
      rw [hK]; exact fun h => h.1.not_gt ((h4 z hz).trans h3)
    have e2 := none (S := K) fun z hz => by rw [hK]; exact fun h => h.1.not_gt (h5 z hz).2
    have e3 : v.filter (fun p => p.1 ∈ K) = v.filter fun p => p.1 ∈ I :=
      List.filter_congr fun z hz => decide_eq_decide.2 (by
        rw [hI, hK]
        exact ⟨fun h => ⟨(h1.trans h3.le).trans h.1, h.2⟩, fun h => ⟨(h6 z hz).le, h.2⟩⟩)
    have hx' : x.1 ∉ K := by rw [hK]; exact fun h => h.1.not_gt h3
    have hy' : y.1 ∈ K := hK ▸ ⟨le_rfl, h2⟩
    simp only [cont, List.filter_append, List.filter_cons, hx', hy', decide_true, decide_false,
      ite_true, e1, e2, e3, List.nil_append]
    simp

/-- **A best histogram with a cut**, close to a given one. -/
theorem exchange (hg : ∀ k, |g k| ≤ 1) (hf : Density f) (hD : IsClosed D) (hn : 0 < n)
    (hX : Function.Injective X) (hI : Icc a b ⊆ D) (H : Held f D X a b a₁ b₁ p₀ q₀ Y) :
    ∃ τ ∈ Ioo p₀ q₀, Gap.Cuts f D X a b p₀ q₀ τ ∧ ∀ s, Gap.IsBest f D X s →
      ∃ s', Gap.IsBest f D X s' ∧ (τ, below X τ) ∈ s' ∧
        (∀ z : Knot, z.1 ∉ Icc a₁ b₁ ∩ Ioo a b → (z ∈ s ↔ z ∈ s')) ∧
        |tot g (cont (Icc a b) s) - tot g (cont (Icc a b) s')| ≤ 2 * Y := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨τ, H1⟩, L1, R1, V⟩ := H
  refine ⟨τ, H1.1, H1, fun s hs => ?_⟩
  obtain ⟨p, hp, k1, k0, k2⟩ := L1 s hs
  obtain ⟨q, hq, k3, k4, k5⟩ := R1 s hs
  have hpq : p.1 < q.1 := by linarith [H1.1.1, H1.1.2]
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split hs.1.chain hp hq hpq
  obtain ⟨m', e1, e2⟩ := Gap.best_with_cut hf hD hn hX hI H1 hs k1.le k2 k3 k5
  obtain ⟨-, -, a1', -⟩ := Gap.places hs.1.chain
  obtain ⟨-, -, b1', -⟩ := Gap.places e2.1.chain
  refine ⟨_, e2, by simp [e1], fun z hz => ?_, ?_⟩
  · have c1 : z ∉ m := fun h => hz ⟨⟨k0.trans (a1' z h).1.le, (a1' z h).2.le.trans k4⟩,
      k1.trans (a1' z h).1, (a1' z h).2.trans k5⟩
    have c2 : z ∉ m' := fun h => hz ⟨⟨k0.trans (b1' z h).1.le, (b1' z h).2.le.trans k4⟩,
      k1.trans (b1' z h).1, (b1' z h).2.trans k5⟩
    simp only [List.mem_append, List.mem_cons, c1, c2]
  · obtain ⟨L, R, h⟩ := cont_middle (a := a) (b := b) u v k1.le k5.le
    rw [(h m hs.1.chain).1, (h m' e2.1.chain).1]
    simp only [tot_append]
    have hI' : Icc a₁ b₁ ⊆ D := (Icc_subset_Icc a1 a4).trans hI
    have d1 := (tot_le hg _).trans (V.part D hI' _ _ _ k0 k4 (Gap.isBest_part hs))
    have d2 := (tot_le hg _).trans (V.part D hI' _ _ _ k0 k4 (Gap.isBest_part e2))
    rw [abs_le] at d1 d2 ⊢
    constructor <;> linarith

/-- The part between two knots may be replaced. -/
theorem seg_subst (h : IsSeg A p q (u ++ x :: (m ++ y :: v))) (h' : IsSeg A x y (x :: (m' ++ [y]))) :
    IsSeg A p q (u ++ x :: (m' ++ y :: v)) := by
  have hc := List.isChain_split.1 h.chain
  have hc2 := hc.2
  rw [← List.cons_append] at hc2
  have hc3 := List.isChain_split.1 hc2
  refine ⟨List.isChain_split.2 ⟨hc.1, ?_⟩, ?_, ?_, fun z hz => ?_⟩
  · rw [← List.cons_append]; exact List.isChain_split.2 ⟨h'.chain, hc3.2⟩
  · have := h.first; cases u <;> simpa using this
  · have := h.last
    rw [List.getLast?_append_of_ne_nil _ (by simp), ← List.cons_append,
      List.getLast?_append_of_ne_nil _ (by simp)] at this ⊢
    exact this
  · by_cases hw : z ∈ m'
    · exact h'.mem z (by simp [hw])
    · refine h.mem z ?_
      simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto

theorem seg_middle (h : IsSeg A p q (u ++ x :: (m ++ y :: v))) : IsSeg A x y (x :: (m ++ [y])) :=
  ⟨Gap.middle_steps h.chain, rfl, by rw [← List.cons_append]; exact List.getLast?_concat ..,
    fun z hz => h.mem z (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto)⟩

/-- The part between two knots of a best part is best. -/
theorem best_middle (h : Rigid.IsBest f n A p q (u ++ x :: (m ++ y :: v))) :
    Rigid.IsBest f n A x y (x :: (m ++ [y])) := by
  refine ⟨seg_middle h.1, fun r hr => ?_⟩
  obtain ⟨w, rfl⟩ := hr.form (Gap.places h.1.chain).1
  have := h.2 _ (seg_subst h.1 hr)
  rw [loss_middle, loss_middle] at this
  linarith

/-- Another best part may replace it. -/
theorem seg_swap (h : Rigid.IsBest f n A p q (u ++ x :: (m ++ y :: v)))
    (h' : Rigid.IsBest f n A x y (x :: (m' ++ [y]))) :
    Rigid.IsBest f n A p q (u ++ x :: (m' ++ y :: v)) := by
  refine ⟨seg_subst h.1 h'.1, fun s' hs' => le_trans ?_ (h.2 s' hs')⟩
  rw [loss_middle, loss_middle]
  linarith [h'.2 _ (seg_middle h.1)]

/-- **Exchange in a block.** `s` is a best histogram and `t` is a best part on the block `[a,b]`. There
are a best part `t'` that looks like `s` in the block, and a best histogram `s'` that looks like `t` in
the block and like `s` outside. `Y` bounds the error of the sums. -/
def Swap (f : ℝ → ℝ) (D : Set ℝ) (g : ℕ → ℝ) (X : Fin n → ℝ) (a b Y : ℝ) : Prop :=
  ∀ s t, Gap.IsBest f D X s → Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) t →
    (∃ t', Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) t' ∧
      |tot g (cont (Icc a b) s) - tot g (contents t')| ≤ Y) ∧
    ∃ s', Gap.IsBest f D X s' ∧ (∀ z : Knot, z.1 ∉ Ioo a b → (z ∈ s ↔ z ∈ s')) ∧
      |tot g (cont (Icc a b) s') - tot g (contents t)| ≤ Y

theorem Swap.mono {Y' : ℝ} (h : Swap f D g X a b Y) (hY : Y ≤ Y') : Swap f D g X a b Y' :=
  fun s t hs ht => by
    obtain ⟨⟨t', h1, h2⟩, s', h3, h4, h5⟩ := h s t hs ht
    exact ⟨⟨t', h1, h2.trans hY⟩, s', h3, h4, h5.trans hY⟩

/-- **A block with a cut near each end.** -/
theorem block_swap (hg : ∀ k, |g k| ≤ 1) (h : Setting f D X a b a₃ b₃ Y₁ Y₂) :
    Swap f D g X a b (4 * (Y₁ + Y₂)) := by
  intro s t hs ht
  obtain ⟨hf, hD, hn, hX, hI, -, l, ⟨p₁, q₁, H1⟩, p₂, q₂, H2⟩ := h
  obtain ⟨-, a1, a2, a3⟩ := H1.place
  obtain ⟨b1, b2, b3, -⟩ := H2.place
  have V1 := H1.env
  have V2 := H2.env
  have hI1 : Icc a a₃ ⊆ D := (Icc_subset_Icc_right a3).trans hI
  have hI2 : Icc b₃ b ⊆ D := (Icc_subset_Icc_left b1).trans hI
  obtain ⟨τ₁, ⟨c1, c2⟩, C1, E1⟩ := exchange hg hf hD hn hX hI H1
  obtain ⟨τ₂, ⟨c3, c4⟩, C2, E2⟩ := exchange hg hf hD hn hX hI H2
  obtain ⟨s₁, hs₁, m1, o1, n1⟩ := E1 s hs
  obtain ⟨s₂, hs₂, m2, o2, n2⟩ := E2 s₁ hs₁
  have hτ : τ₁ < τ₂ := by linarith
  have d1' : a < τ₁ := by linarith
  have d2' : τ₂ < b := by linarith
  have d1 := d1'.le
  have d2 := d2'.le
  have m3 := (o2 (τ₁, below X τ₁) fun h => by have := h.1.1; simp only at this; linarith).1 m1
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split hs₂.1.chain m3 m2 hτ
  obtain ⟨u', m', v', rfl⟩ := Gap.exists_split ht.1.chain
    (C1.2 a b le_rfl a1 (a2.trans a3) le_rfl t ht) (C2.2 a b le_rfl (b1.trans b2) b3 le_rfl t ht) hτ
  have hm := Gap.isBest_part hs₂
  have hm' := best_middle ht
  have ht' := seg_swap ht hm
  obtain ⟨w, e, hs'⟩ := Rest.replace_part hs₂ hm'
  obtain rfl : m' = w := by simpa using e
  obtain ⟨L, R, k⟩ := cont_middle (a := a) (b := b) (x := (τ₁, below X τ₁))
    (y := (τ₂, below X τ₂)) u v d1 d2
  obtain ⟨L', R', k'⟩ := cont_middle (a := a) (b := b) (x := (τ₁, below X τ₁))
    (y := (τ₂, below X τ₂)) u' v' d1 d2
  -- a part is inside the block
  have all {r : List Knot} (hr : Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) r) :
      contents r = cont (Icc a b) r := by
    exact (cont_all fun z hz => Rest.seg_places hr.1 z hz).symm
  obtain ⟨k1, k2, k3⟩ := k m hs₂.1.chain
  obtain ⟨j1, j2, j3⟩ := k' m' ht.1.chain
  have i1 : |tot g L| ≤ Y₁ := by
    refine (tot_le hg _).trans ?_
    rw [k2, cont_length ordConnected_Icc hs₂.1.chain]
    exact (Nat.cast_le.2 (Rest.inside_mono (Icc_subset_Icc_right (by simp only; linarith)) _)).trans
      (V1.core D hI1 _ hs₂)
  have i2 : |tot g R| ≤ Y₂ := by
    refine (tot_le hg _).trans ?_
    rw [k3, cont_length ordConnected_Icc hs₂.1.chain]
    exact (Nat.cast_le.2 (Rest.inside_mono (Icc_subset_Icc_left (by simp only; linarith)) _)).trans
      (V2.core D hI2 _ hs₂)
  have m0 := List.mem_of_head? ht.1.first
  have m4 := List.mem_of_getLast? ht.1.last
  have i3 : |tot g L'| ≤ Y₁ := by
    refine (tot_le hg _).trans ?_
    rw [j2, cont_length ordConnected_Icc ht.1.chain]
    obtain ⟨⟨r, hr, e⟩, -⟩ := Zone.seg_part ht m0 (y := (τ₁, below X τ₁)) (by simp)
      (by simp only; linarith)
    simp only at e ⊢
    rw [e, ← contents_length]
    exact V1.part D hI1 _ _ _ le_rfl (by simp only; linarith) hr
  have i4 : |tot g R'| ≤ Y₂ := by
    refine (tot_le hg _).trans ?_
    rw [j3, cont_length ordConnected_Icc ht.1.chain]
    obtain ⟨⟨r, hr, e⟩, -⟩ := Zone.seg_part ht (x := (τ₂, below X τ₂)) (by simp) m4
      (by simp only; linarith)
    simp only at e ⊢
    rw [e, ← contents_length]
    exact V2.part D hI2 _ _ _ (by simp only; linarith) le_rfl hr
  refine ⟨⟨_, ht', ?_⟩, _, hs', fun z hz => ?_, ?_⟩
  · have h1 := abs_sub_le (tot g (cont (Icc a b) s)) (tot g (cont (Icc a b) s₁))
      (tot g (cont (Icc a b) (u ++ (τ₁, below X τ₁) :: (m ++ (τ₂, below X τ₂) :: v))))
    rw [all ht', (k' m ht'.1.chain).1]
    rw [k1] at n2 h1
    simp only [tot_append] at n2 h1 ⊢
    rw [abs_le] at *
    constructor <;> linarith
  · have z1 := o1 z fun h => hz h.2
    have z2 := o2 z fun h => hz h.2
    rw [z1, z2]
    have c1 : z ∉ m := fun h => hz ⟨d1'.trans ((Gap.places hs₂.1.chain).2.2.1 z h).1,
      ((Gap.places hs₂.1.chain).2.2.1 z h).2.trans d2'⟩
    have c2 : z ∉ m' := fun h => hz ⟨d1'.trans ((Gap.places ht.1.chain).2.2.1 z h).1,
      ((Gap.places ht.1.chain).2.2.1 z h).2.trans d2'⟩
    simp only [List.mem_append, List.mem_cons, c1, c2]
  · rw [all ht, j1, (k m' hs'.1.chain).1]
    simp only [tot_append]
    rw [abs_le] at *
    constructor <;> linarith

end TameBins.Sure

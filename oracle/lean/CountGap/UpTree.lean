module

public import CountGap.Split
import Mathlib.Tactic

/-! # A tree near a given partition

`net_tree`: the fractions s are such that every point of [0,1] is within δ of one of them. The knots
p 0 < … < p n are given, with gaps between ρ and H. Then some tree has knots t r near p r. The
error at a knot is at most δ times the length of the node that is cut there, and the sum of these
lengths, weighted by the lengths of the two bins at the knot, is of order H T log T. The points of
the tree come from a finite set `treePts` that depends only on the depth. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open HaarRisk

variable {S : Finset ℝ}

/-- The cost of a tree on [u,v] for the path B. -/
def treeCost (B : ℝ → ℝ) (T : Shape S) (u v : ℝ) : ℝ := listCost B v u (knots T u v)

theorem treeCost_leaf (B : ℝ → ℝ) (u v : ℝ) : treeCost B (.leaf : Shape S) u v = binCost B u v :=
  rfl

theorem treeCost_fork (B : ℝ → ℝ) (p : S) (L R : Shape S) (u v : ℝ) :
    treeCost B (.fork p L R) u v =
      treeCost B L u (u+p.val*(v-u)) + treeCost B R (u+p.val*(v-u)) v :=
  listCost_append _ _ _ _ _ _

open Classical in
/-- All points of trees of depth d on [u,v] with fractions in F. -/
def treePts (F : Finset ℝ) : ℕ → ℝ → ℝ → Finset ℝ
  | 0, u, v => {u, v}
  | d+1, u, v => {u, v} ∪ F.biUnion fun p =>
      treePts F d u (u+p*(v-u)) ∪ treePts F d (u+p*(v-u)) v

variable {F : Finset ℝ}

theorem treePts_left (d : ℕ) (u v : ℝ) : u ∈ treePts F d u v := by
  cases d <;> simp [treePts]

theorem treePts_right (d : ℕ) (u v : ℝ) : v ∈ treePts F d u v := by
  cases d <;> simp [treePts]

theorem treePts_sub {p : ℝ} (hp : p ∈ F) (d : ℕ) (u v : ℝ) :
    treePts F d u (u+p*(v-u)) ⊆ treePts F (d+1) u v ∧
      treePts F d (u+p*(v-u)) v ⊆ treePts F (d+1) u v := by
  classical
  constructor <;> intro x hx <;> rw [treePts] <;>
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, ?_⟩)
  · exact Finset.mem_union_left _ hx
  · exact Finset.mem_union_right _ hx

theorem treePts_mono (d : ℕ) (u v : ℝ) : treePts F d u v ⊆ treePts F (d+1) u v := by
  classical
  induction d generalizing u v with
  | zero =>
    intro x hx
    rw [treePts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [treePts_left _ _ _, treePts_right _ _ _]
  | succ d ih =>
    intro x hx
    rw [treePts, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨p, hp, hx⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [treePts_left _ _ _, treePts_right _ _ _]
    · rcases Finset.mem_union.1 hx with h | h
      · exact (treePts_sub hp _ _ _).1 (ih _ _ h)
      · exact (treePts_sub hp _ _ _).2 (ih _ _ h)

theorem treePts_card (d : ℕ) (u v : ℝ) : (treePts F d u v).card ≤ 2*(2*F.card+1)^d := by
  classical
  induction d generalizing u v with
  | zero => simpa [treePts] using Finset.card_le_two
  | succ d ih =>
    rw [treePts]
    refine (Finset.card_union_le _ _).trans ((add_le_add Finset.card_le_two
      (Finset.card_biUnion_le_card_mul _ _ (2*(2*(2*F.card+1)^d)) fun p _ =>
        (Finset.card_union_le _ _).trans ?_)).trans ?_)
    · linarith [ih u (u+p*(v-u)), ih (u+p*(v-u)) v]
    · have : 1 ≤ (2*F.card+1)^d := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]; nlinarith

theorem treePts_mem (hF : ∀ p ∈ F, p ∈ Icc (0:ℝ) 1) (d : ℕ) {u v : ℝ} (h : u ≤ v) :
    ∀ x ∈ treePts F d u v, x ∈ Icc u v := by
  classical
  induction d generalizing u v with
  | zero =>
    intro x hx
    rw [treePts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [⟨le_rfl, h⟩, ⟨h, le_rfl⟩]
  | succ d ih =>
    intro x hx
    rw [treePts, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨p, hp, hx⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [⟨le_rfl, h⟩, ⟨h, le_rfl⟩]
    · have hp := hF p hp
      have h1 := sub_nonneg.2 h
      have h2 : u ≤ u+p*(v-u) := le_add_of_nonneg_right (mul_nonneg hp.1 h1)
      have h3 : u+p*(v-u) ≤ v := by nlinarith [mul_le_of_le_one_left h1 hp.2]
      rcases Finset.mem_union.1 hx with h | h
      · exact ⟨(ih h2 x h).1, (ih h2 x h).2.trans h3⟩
      · exact ⟨h2.trans (ih h3 x h).1, (ih h3 x h).2⟩

theorem sum_Ioo_split (f : ℕ → ℝ) {i j k : ℕ} (h1 : i < k) (h2 : k < j) :
    ∑ r ∈ Finset.Ioo i j, f r = ∑ r ∈ Finset.Ioo i k, f r + f k + ∑ r ∈ Finset.Ioo k j, f r := by
  have h3 : Finset.Ioo i j = insert k (Finset.Ioo i k) ∪ Finset.Ioo k j := by
    ext r; simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_insert]; omega
  rw [h3, Finset.sum_union, Finset.sum_insert (by simp), add_comm (f k)]
  rw [Finset.disjoint_left]
  intro r; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega

/-- What the recursion returns for the node [u,v], which holds the knots strictly between i and j.
Here e r is the length charged to the knot r. -/
private structure Out (F : Finset ℝ) (S : Finset ℝ) (δ : ℝ) (p : ℕ → ℝ) (E : ℝ) (d : ℕ)
    (u v : ℝ) (i j : ℕ) (T : Shape S) (t e : ℕ → ℝ) (W : ℝ) : Prop where
  left : t i = u
  right : t j = v
  pts : ∀ r, i ≤ r → r ≤ j → t r ∈ treePts F d u v
  near : ∀ r, i < r → r < j → |t r - p r| ≤ δ * e r
  one : ∀ r, i < r → r < j → 1 ≤ e r ∧ e r ≤ E
  cost : ∀ B, treeCost B T u v = ∑ r ∈ Finset.Ico i j, binCost B (t r) (t (r+1))
  sum : ∑ r ∈ Finset.Ioo i j, (p (r+1) - p (r-1)) * e r ≤ W

/-- Two subtrees joined at the knot k. -/
private theorem Out.join {δ E : ℝ} {p : ℕ → ℝ} {d : ℕ} {u v : ℝ} {i j k : ℕ} {L R : Shape S}
    {tl el tr er : ℕ → ℝ} {W1 W2 D : ℝ} (hFS : F ⊆ S) {q : ℝ} (hq : q ∈ F) (h1 : i < k) (h2 : k < j)
    (hl : Out F S δ p E d u (u+q*(v-u)) i k L tl el W1)
    (hr : Out F S δ p E d (u+q*(v-u)) v k j R tr er W2)
    (hn : |u+q*(v-u) - p k| ≤ δ * D) (hD : 1 ≤ D) (hE : D ≤ E) :
    ∃ T : Shape S, ∃ t e : ℕ → ℝ,
      Out F S δ p E (d+1) u v i j T t e (W1 + W2 + (p (k+1) - p (k-1)) * D) := by
  classical
  let t (r : ℕ) := if r ≤ k then tl r else tr r
  let e (r : ℕ) := if r < k then el r else if r = k then D else er r
  have t1 (r : ℕ) (h : r ≤ k) : t r = tl r := ite_eq_left h
  have t2 (r : ℕ) (h : k ≤ r) : t r = tr r := by
    rcases h.eq_or_lt with rfl | h
    · rw [t1 _ le_rfl, hl.right, hr.left]
    · exact ite_eq_right (by omega)
  have e1 (r : ℕ) (h : r < k) : e r = el r := ite_eq_left h
  have e2 : e k = D := by simp [e]
  have e3 (r : ℕ) (h : k < r) : e r = er r := by simp [e, show ¬ r < k by omega, show r ≠ k by omega]
  refine ⟨.fork ⟨q, hFS hq⟩ L R, t, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t1 _ h1.le, hl.left]
  · rw [t2 _ h2.le, hr.right]
  · intro r hi hj
    rcases le_total r k with h | h
    · rw [t1 r h]; exact (treePts_sub hq _ _ _).1 (hl.pts r hi h)
    · rw [t2 r h]; exact (treePts_sub hq _ _ _).2 (hr.pts r h hj)
  · intro r hi hj
    rcases lt_trichotomy r k with h | rfl | h
    · rw [t1 r h.le, e1 r h]; exact hl.near r hi h
    · rw [t1 r le_rfl, hl.right, e2]; exact hn
    · rw [t2 r h.le, e3 r h]; exact hr.near r h hj
  · intro r hi hj
    rcases lt_trichotomy r k with h | rfl | h
    · rw [e1 r h]; exact hl.one r hi h
    · rw [e2]; exact ⟨hD, hE⟩
    · rw [e3 r h]; exact hr.one r h hj
  · intro B
    rw [treeCost_fork, hl.cost, hr.cost, ← Finset.sum_Ico_consecutive _ h1.le h2.le]
    congr 1 <;> refine Finset.sum_congr rfl fun r hr => ?_ <;> rw [Finset.mem_Ico] at hr
    · rw [t1 r hr.2.le, t1 (r+1) hr.2]
    · rw [t2 r hr.1, t2 (r+1) (by omega)]
  · rw [sum_Ioo_split _ h1 h2, e2]
    have a1 : ∑ r ∈ Finset.Ioo i k, (p (r+1) - p (r-1)) * e r ≤ W1 := by
      refine (Finset.sum_congr rfl fun r hr => ?_).trans_le hl.sum
      rw [e1 r (Finset.mem_Ioo.1 hr).2]
    have a2 : ∑ r ∈ Finset.Ioo k j, (p (r+1) - p (r-1)) * e r ≤ W2 := by
      refine (Finset.sum_congr rfl fun r hr => ?_).trans_le hr.sum
      rw [e3 r (Finset.mem_Ioo.1 hr).1]
    linarith

private theorem Out.leaf (δ E : ℝ) (p : ℕ → ℝ) (d : ℕ) (u v : ℝ) (i : ℕ) :
    Out F S δ p E d u v i (i+1) .leaf (fun r => if r = i then u else v) (fun _ => 1) 0 := by
  constructor
  · simp
  · simp
  · intro r _ _
    split_ifs
    exacts [treePts_left _ _ _, treePts_right _ _ _]
  · intro r h1 h2; omega
  · intro r h1 h2; omega
  · intro B; simp [treeCost_leaf]
  · rw [show Finset.Ioo i (i+1) = ∅ by ext; simp]; simp

private theorem Out.mono {δ E : ℝ} {p : ℕ → ℝ} {d : ℕ} {u v : ℝ} {i j : ℕ} {T : Shape S}
    {t e : ℕ → ℝ} {W W' : ℝ} (h : Out F S δ p E d u v i j T t e W) (hW : W ≤ W') :
    Out F S δ p E d u v i j T t e W' := { h with sum := h.sum.trans hW }

private theorem Out.deeper {δ E : ℝ} {p : ℕ → ℝ} {d : ℕ} {u v : ℝ} {i j : ℕ} {T : Shape S}
    {t e : ℕ → ℝ} {W : ℝ} (h : Out F S δ p E d u v i j T t e W) :
    Out F S δ p E (d+1) u v i j T t e W :=
  { h with pts := fun r h1 h2 => treePts_mono _ _ _ (h.pts r h1 h2) }

section
variable {δ ρ H E : ℝ} {p : ℕ → ℝ} {n : ℕ}
  (hFS : F ⊆ S) (hF : ∀ x ∈ Icc (0:ℝ) 1, ∃ s ∈ F, |x - s| ≤ δ)
  (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hH : 1 ≤ H) (hρH : ρ ≤ H)
  (hp : ∀ r < n, ρ ≤ p (r+1) - p r ∧ p (r+1) - p r ≤ H)
  (hE : 16*H ≤ E) (hs : δ*E ≤ ρ/4)
include hρ hp

private theorem gaps {i j : ℕ} (h : i < j) (hj : j ≤ n) : p i + ρ ≤ p j := by
  induction j, h using Nat.le_induction with
  | base => linarith [(hp i hj).1]
  | succ j h ih => linarith [(hp j hj).1, ih (by omega)]

include hF hs hδ in
/-- The cut nearest to the knot k. -/
private theorem cut_near {i j k : ℕ} (h1 : i < k) (h2 : k < j) (hj : j ≤ n) {u v : ℝ}
    (hu : |u - p i| ≤ ρ/4) (hv : |v - p j| ≤ ρ/4) {D : ℝ} (hD : v - u ≤ D) (hDE : D ≤ E) :
    ∃ q ∈ F, |u+q*(v-u) - p k| ≤ δ*D ∧ |u+q*(v-u) - p k| ≤ ρ/4 := by
  have g1 := gaps hρ hp h1 (by omega)
  have g2 := gaps hρ hp h2 hj
  rw [abs_le] at hu hv
  have h3 : 0 < v - u := by linarith
  obtain ⟨q, hq, h4⟩ := hF ((p k - u)/(v-u)) ⟨div_nonneg (by linarith) h3.le,
    (div_le_one h3).2 (by linarith)⟩
  have h5 : |u+q*(v-u) - p k| ≤ δ*D := by
    have e : u+q*(v-u) - p k = -(((p k - u)/(v-u) - q)*(v-u)) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos h3]
    exact mul_le_mul h4 hD h3.le hδ
  exact ⟨q, hq, h5, h5.trans ((mul_le_mul_of_nonneg_left hDE hδ).trans hs)⟩

include hFS hF hs hδ hH hE in
/-- A short node: always cut at the middle knot. -/
private theorem short_node (d : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ n) (hd : j - i ≤ 2^d)
    {u v : ℝ} (hu : |u - p i| ≤ ρ/4) (hv : |v - p j| ≤ ρ/4) (hD : v - u ≤ 16*H) :
    ∃ (T : Shape S) (t e : ℕ → ℝ), Out F S δ p E d u v i j T t e
      (∑ r ∈ Finset.Ioo i j, (p (r+1) - p (r-1)) * (16*H)) := by
  induction d generalizing i j u v with
  | zero =>
    obtain rfl : j = i+1 := by rw [pow_zero] at hd; omega
    refine ⟨.leaf, _, _, (Out.leaf δ E p 0 u v i).mono ?_⟩
    rw [show Finset.Ioo i (i+1) = ∅ by ext; simp]; simp
  | succ d ih =>
    rcases Nat.lt_or_ge (i+1) j with h | h
    · set k := (i+j)/2 with hk
      have h1 : i < k := by omega
      have h2 : k < j := by omega
      have h0 : 2^(d+1) = 2*2^d := by rw [pow_succ]; ring
      obtain ⟨q, hq, h3, h4⟩ := cut_near hF hδ hρ hp hs h1 h2 hj hu hv hD hE
      have g1 := gaps hρ hp h1 (by omega)
      have g2 := gaps hρ hp h2 hj
      have hu' := abs_le.1 hu
      have hv' := abs_le.1 hv
      have h4' := abs_le.1 h4
      obtain ⟨L, tl, el, hl⟩ := ih h1 (by omega) (by omega) hu h4 (by linarith)
      obtain ⟨R, tr, er, hr⟩ := ih h2 hj (by omega) h4 hv (by linarith)
      obtain ⟨T, t, e, ho⟩ := Out.join hFS hq h1 h2 hl hr h3 (by linarith) hE
      refine ⟨T, t, e, ho.mono (le_of_eq ?_)⟩
      rw [sum_Ioo_split _ h1 h2]; ring
    · obtain rfl : j = i+1 := by omega
      refine ⟨.leaf, _, _, (Out.leaf δ E p (d+1) u v i).mono ?_⟩
      rw [show Finset.Ioo i (i+1) = ∅ by ext; simp]; simp

include hH in
omit hρ in
/-- A knot near the middle of a long node. -/
private theorem mid_knot (hρH : ρ ≤ H) {i j : ℕ} (hij : i < j)
    (hj : j ≤ n) {u v : ℝ} (hu : |u - p i| ≤ ρ/4) (hv : |v - p j| ≤ ρ/4) (hD : 16*H ≤ v-u) :
    ∃ k, i < k ∧ k < j ∧ (u+v)/2 ≤ p k ∧ p k ≤ (u+v)/2 + H := by
  classical
  have hu' := abs_le.1 hu
  have hv' := abs_le.1 hv
  have hex : ∃ k, i ≤ k ∧ (u+v)/2 ≤ p k := ⟨j, hij.le, by linarith⟩
  let k := Nat.find hex
  obtain ⟨h1, h2⟩ : i ≤ k ∧ (u+v)/2 ≤ p k := Nat.find_spec hex
  have h3 : i < k := by
    rcases h1.eq_or_lt with h | h
    · rw [← h] at h2; linarith
    · exact h
  have h4 : k ≤ j := Nat.find_min' hex ⟨hij.le, by linarith⟩
  have h5 : p (k-1) < (u+v)/2 := by
    by_contra h
    exact Nat.find_min hex (show k-1 < k by omega) ⟨by omega, not_lt.1 h⟩
  have h6 := (hp (k-1) (by omega)).2
  rw [Nat.sub_add_cancel (by omega)] at h6
  refine ⟨k, h3, ?_, h2, by linarith⟩
  rcases h4.eq_or_lt with h | h
  · rw [h] at h6 h5
    linarith
  · exact h

include hFS hF hs hδ hH hE hρH in
/-- **A tree near the partition.** -/
private theorem long_node (d : ℕ) (hd : n ≤ 2^d) (k : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ n)
    {u v : ℝ} (hu : |u - p i| ≤ ρ/4) (hv : |v - p j| ≤ ρ/4) (hD : v - u ≤ 16*H*(4/3)^k)
    (hDE : v - u ≤ E) :
    ∃ (T : Shape S) (t e : ℕ → ℝ), Out F S δ p E (k+d) u v i j T t e
      (2*H*(v-u)*k + ∑ r ∈ Finset.Ioo i j, (p (r+1) - p (r-1)) * (16*H)) := by
  induction k generalizing i j u v with
  | zero =>
    rw [pow_zero, mul_one] at hD
    simpa using short_node hFS hF hδ hρ hH hp hE hs d hij hj (by omega) hu hv hD
  | succ k ih =>
    have hu' := abs_le.1 hu
    have hv' := abs_le.1 hv
    have g0 := gaps hρ hp hij hj
    rcases le_total (v-u) (16*H*(4/3)^k) with h | h
    · obtain ⟨T, t, e, ho⟩ := ih hij hj hu hv h hDE
      refine ⟨T, t, e, ?_⟩
      rw [show k+1+d = k+d+1 by omega]
      refine ho.deeper.mono ?_
      push_cast
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2*H) (by linarith : 0 ≤ v-u)]
    · have hk1 : (1:ℝ) ≤ (4/3)^k := one_le_pow₀ (by norm_num)
      have h16 : 16*H ≤ v-u := by nlinarith
      obtain ⟨m, h1, h2, h3, h4⟩ := mid_knot hH hp hρH hij hj hu hv h16
      obtain ⟨q, hq, h5, h6⟩ := cut_near hF hδ hρ hp hs h1 h2 hj hu hv le_rfl hDE
      have h6' := abs_le.1 h6
      have hp3 : 16*H*(4/3)^(k+1) = 4/3*(16*H*(4/3)^k) := by rw [pow_succ]; ring
      have g1 := gaps hρ hp h1 (by omega)
      have g2 := gaps hρ hp h2 hj
      obtain ⟨L, tl, el, hl⟩ := ih h1 (by omega) hu h6 (by linarith) (by linarith)
      obtain ⟨R, tr, er, hr⟩ := ih h2 hj h6 hv (by linarith) (by linarith)
      obtain ⟨T, t, e, ho⟩ := Out.join hFS hq h1 h2 hl hr h5 (by linarith) hDE
      refine ⟨T, t, e, ?_⟩
      rw [show k+1+d = k+d+1 by omega]
      refine ho.mono ?_
      rw [sum_Ioo_split _ h1 h2]
      have a1 := (hp (m-1) (by omega))
      have a2 := (hp m (by omega))
      rw [Nat.sub_add_cancel (by omega)] at a1
      have a3 : (p (m+1) - p (m-1))*(v-u) ≤ 2*H*(v-u) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have a4 : 0 ≤ (p (m+1) - p (m-1))*(16*H) :=
        mul_nonneg (by linarith) (by linarith)
      push_cast
      linarith

include hFS hF hs hδ hH hE hρH in
/-- **A tree near a partition.** The knots of the tree are t 0 < … < t n. -/
theorem net_tree (hn : 0 < n) {d k : ℕ} (hd : n ≤ 2^d) (hT : p n - p 0 ≤ 16*H*(4/3)^k)
    (hTE : p n - p 0 ≤ E) : ∃ (T : Shape S) (t e : ℕ → ℝ), t 0 = p 0 ∧ t n = p n ∧
      (∀ r ≤ n, t r ∈ treePts F (k+d) (p 0) (p n)) ∧
      (∀ r, 0 < r → r < n → |t r - p r| ≤ δ * e r ∧ 1 ≤ e r ∧ e r ≤ E) ∧
      (∀ B, treeCost B T (p 0) (p n) = ∑ r ∈ Finset.range n, binCost B (t r) (t (r+1))) ∧
      ∑ r ∈ Finset.Ioo 0 n, (p (r+1) - p (r-1)) * e r ≤ (2*k+32)*H*(p n - p 0) := by
  have h0 : |p 0 - p 0| ≤ ρ/4 := by simp; linarith
  have h1 : |p n - p n| ≤ ρ/4 := by simp; linarith
  obtain ⟨T, t, e, ho⟩ := long_node hFS hF hδ hρ hH hρH hp hE hs d hd k hn le_rfl h0 h1 hT hTE
  refine ⟨T, t, e, ho.left, ho.right, fun r hr => ho.pts r (Nat.zero_le _) hr,
    fun r h2 h3 => ⟨ho.near r h2 h3, ho.one r h2 h3⟩, fun B => ?_, ho.sum.trans ?_⟩
  · rw [ho.cost, Finset.range_eq_Ico]
  · have h2 (r : ℕ) (hr : r < n) : 0 ≤ p (r+1) - p r := by linarith [(hp r hr).1]
    have h3 : ∀ m, m ≤ n → 0 < m → ∑ r ∈ Finset.Ioo 0 m, (p (r+1) - p (r-1)) ≤
        (if m < n then p (m+1) - p m else 0) * 0 + (p m - p 0) + (p (m-1) - p 0) := by
      intro m hm h0
      induction m, h0 using Nat.le_induction with
      | base =>
        rw [show Finset.Ioo 0 (Nat.succ 0) = ∅ by rfl]; simp; linarith [h2 0 hn]
      | succ m h0 ih =>
        have h4 : Finset.Ioo 0 (m+1) = insert m (Finset.Ioo 0 m) := by ext; simp; omega
        rw [h4, Finset.sum_insert (by simp)]
        have := ih (by omega)
        simp only [mul_zero, zero_add, Nat.add_sub_cancel] at this ⊢
        linarith
    have h4 := h3 n le_rfl hn
    have h5 := h2 (n-1) (by omega)
    rw [Nat.sub_add_cancel hn] at h5
    rw [← Finset.sum_mul]
    have h6 : ∑ r ∈ Finset.Ioo 0 n, (p (r+1) - p (r-1)) ≤ 2*(p n - p 0) := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ 16*H)
    linarith

end

end OracleCount.CountGap

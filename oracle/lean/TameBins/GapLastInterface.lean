module

public import TameBins.GapEdgeMain
import Mathlib.Tactic

/-!
# Critical ends with an analytic density: definitions, statements, and what they give

See `oracle/notes/gap-critical-lean.md`. In the coordinate `t` of an end, `f` is analytic on the zone
`(R,∞)` (a tail) or `(0,R)` (a pole), and `t f(t)` varies slowly (`Near`). Almost surely all best
histograms are equal between two common knots at observations (`SureAgree`). With one such knot at
the base of the arm (`BaseKnot`) and one near the tip (`TipKnot`) this gives `Agree.GapAnalytic`.

| statement | content |
|---|---|
| `NearEnd` | the hypotheses of `GapAnalytic` give `Near` |
| `ChainLeast` | the least loss of lists with given contents is analytic in the two ends |
| `ChainDiffer` | different contents have different least losses |
| `SureAgree` | equality between two common knots at observations |
| `NoEmpty` | no empty bin before an occupied one |
| `TipKnot`, `BaseKnot` | common knots at observations near the two ends of the arm |

`gapAnalytic_of_parts` puts them together.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Last
open Gap hiding inside Rest
open FreeCuts (Knot below upto loss)
open Rest (inside End CurvedEnd steps_iff)
open Edge (Slow Kind kind)
open Zone (Critical deep pt)
open Zone.Parts (obs)
open Agree (SameIn SameArm)
open OracleCount.LineCount (LWHP LMostly)

variable {k : Kind} {f : ℝ → ℝ} {D : Set ℝ} {R R' δ : ℝ} {n : ℕ} {X : Fin n → ℝ} {s s' : List Knot}

/-! ## The end of an arm -/

/-- The part of the arm where `f` is analytic. -/
def zone (R : ℝ) : Kind → Set ℝ
  | .pole => Ioo 0 R
  | .tail => Ioi R

/-- The neighbourhoods of the end in the coordinate `t`. -/
def tipFilter : Kind → Filter ℝ
  | .pole => 𝓝[>] 0
  | .tail => atTop

/-- The part of the arm between the end and `x`. -/
def beyond (x : ℝ) : Kind → Set ℝ
  | .pole => Icc 0 x
  | .tail => Ici x

/-- `ψ(t) = t f(t)`. -/
def psi (f : ℝ → ℝ) (x : ℝ) : ℝ := x * f x

/-- The sign and the size of `ψ'` and `ψ''`: `ψ` falls and is convex in a tail, and it rises and is
concave at a pole. In a tail `x² ψ'' ≤ ψ / 20000`. -/
def Bend (f : ℝ → ℝ) (x : ℝ) : Kind → Prop
  | .pole => 0 ≤ deriv (psi f) x ∧ deriv (deriv (psi f)) x ≤ 0
  | .tail => deriv (psi f) x ≤ 0 ∧ 0 ≤ deriv (deriv (psi f)) x ∧
      x ^ 2 * deriv (deriv (psi f)) x ≤ psi f x / 20000

/-- **The end of a critical arm** in the coordinate `t`, with an analytic density. No
condition changes if `f` is multiplied by a positive constant. -/
structure Near (k : Kind) (f : ℝ → ℝ) (R : ℝ) : Prop where
  R_pos : 0 < R
  anal : AnalyticOnNhd ℝ f (zone R k)
  slow : Slow f (zone R k)
  falls : ∀ x ∈ zone R k, deriv f x < 0
  convex : ConvexOn ℝ (zone R k) f
  bend : ∀ x ∈ zone R k, Bend f x k
  flat : Tendsto (fun x => x * deriv (psi f) x / psi f x) (tipFilter k) (𝓝 0)
  small : Tendsto (psi f) (tipFilter k) (𝓝 0)

/-! ## Lists with given contents -/

/-- The contents of the bins, with the empty ones. -/
def jumps : List Knot → List ℕ
  | p :: q :: s => (q.2 - p.2) :: jumps (q :: s)
  | _ => []

/-- A list from `(a,m)` to `(b, m + ∑ c)` with the contents `c`. The places are any real numbers. -/
def IsList (c : List ℕ) (a b : ℝ) (m : ℕ) (s : List Knot) : Prop :=
  Rigid.IsSeg univ (a, m) (b, m + c.sum) s ∧ jumps s = c

/-- The least loss of the lists from `a` to `b` with the contents `c`. -/
def least (f : ℝ → ℝ) (n : ℕ) (c : List ℕ) (a b : ℝ) : ℝ :=
  sInf {l | ∃ s, IsList c a b 0 s ∧ loss f n s = l}

/-- The contents of occupied bins, at least one. -/
def Full (c : List ℕ) : Prop := c ≠ [] ∧ ∀ m ∈ c, 0 < m

/-! ## The statements -/

/-- The hypotheses of `GapAnalytic` in the coordinate `t`. -/
def NearEnd : Prop := ∀ f D, Shape f → IsDomain f D → ∀ e : End, CurvedEnd f e → Critical f e →
  (∀ᶠ x in e.filter, AnalyticAt ℝ f x) →
  ((∀ᶠ x in e.filter, 0 ≤ deriv (deriv fun y => Zone.dist e y * f y) x) ∨
    ∀ᶠ x in e.filter, deriv (deriv fun y => Zone.dist e y * f y) x ≤ 0) →
  Tendsto (fun x => Zone.dist e x ^ 2 * deriv (deriv fun y => Zone.dist e y * f y) x /
    (Zone.dist e x * f x)) e.filter (𝓝 0) → ∃ R, Near (kind e) (fun t => f (pt t e)) R

/-- **The least loss for given contents.** It is analytic in the two ends. Exactly one list attains
it, and this is the only list without a force. The bounds are those of one bin with the content
`∑ c`, up to the greatest value of `f`. -/
def ChainLeast : Prop := ∀ k f R n c, Near k f R → 0 < n → Full c →
  AnalyticOnNhd ℝ (fun z : ℝ × ℝ => least f n c z.1 z.2)
    {z | z.1 ∈ zone R k ∧ z.2 ∈ zone R k ∧ z.1 < z.2} ∧
  ∀ a ∈ zone R k, ∀ b ∈ zone R k, a < b →
    (∀ m s, IsList c a b m s → least f n c a b ≤ loss f n s) ∧
    (∀ m, ∃! s, IsList c a b m s ∧ loss f n s = least f n c a b) ∧
    (∀ m s, IsList c a b m s → Rigid.Stationary f n s → loss f n s = least f n c a b) ∧
    (c.sum : ℝ) ^ 2 / (n ^ 2 * (b - a)) - 2 * c.sum / n * f a ≤ least f n c a b ∧
    least f n c a b ≤ (c.sum : ℝ) ^ 2 / (n ^ 2 * (b - a))

/-- **Different contents, different losses.** -/
def ChainDiffer : Prop := ∀ k f R n c c', Near k f R → 0 < n → Full c → Full c' →
  (∀ a ∈ zone R k, ∀ b ∈ zone R k, a < b → least f n c a b = least f n c' a b) → c = c'

/-- All bins of the list between `a` and `b` are occupied. -/
def FullIn (a b : ℝ) (s : List Knot) : Prop :=
  ∀ u y z v, s = u ++ y :: z :: v → a ≤ y.1 → z.1 ≤ b → y.2 < z.2

/-- **Agreement.** Almost surely two best histograms are equal between two common knots at
observations, if the bins there are occupied. -/
def SureAgree : Prop := ∀ k f R D n, Near k f R → Density f → IsDomain f D →
  ∀ᵐ X ∂samples f n, ∀ s s', IsBest f D X s → IsBest f D X s' → ∀ p q : Knot,
    p.1 ∈ zone R k → q.1 ∈ zone R k → p.1 < q.1 → p.1 ∈ range X → q.1 ∈ range X →
    p ∈ s → q ∈ s → p ∈ s' → q ∈ s' → FullIn p.1 q.1 s → FullIn p.1 q.1 s' →
      ∀ z : Knot, z.1 ∈ Icc p.1 q.1 → (z ∈ s ↔ z ∈ s')

/-- **Empty bins** are only at the far end, for every sample. -/
def NoEmpty : Prop := ∀ k f R D n (X : Fin n → ℝ) u v (p q r : Knot), Near k f R → Density f →
  IsDomain f D → IsBest f D X (u ++ p :: q :: r :: v) → p.1 ∈ zone R k → r.1 ∈ zone R k →
    q.2 < r.2 → p.2 < q.2

/-- **Two common knots near the tip.** Beyond the first one there are at most `δ √n` observations.
The other one is beyond it. -/
def TipKnot : Prop := ∀ k f R D, Near k f R → Density f → IsDomain f D → ∀ δ : ℝ, 0 < δ →
  LMostly f δ fun n X => ∃ i j, X i ∈ zone R k ∧ X j ∈ zone R k ∧ X j ≠ X i ∧
    X j ∈ beyond (X i) k ∧ (obs X (beyond (X i) k) : ℝ) ≤ δ * √n ∧
    ∀ s, IsBest f D X s → (X i, upto X (X i)) ∈ s ∧ (X j, upto X (X j)) ∈ s

/-- **A common knot at an observation** in a given curved interval. -/
def BaseKnot : Prop := ∀ f D a b, Density f → IsDomain f D → a < b → Curved f a b →
  LWHP f fun _ X => ∃ i m, X i ∈ Ioo a b ∧ ∀ s, IsBest f D X s → (X i, m) ∈ s

/-! ## The statements together -/

theorem Near.zone_sub (h : R' ∈ zone R k) : zone R' k ⊆ zone R k := by
  cases k
  exacts [Ioo_subset_Ioo_right h.2.le, Ioi_subset_Ioi (le_of_lt h)]

theorem ordConnected_zone (R : ℝ) (k : Kind) : (zone R k).OrdConnected := by
  cases k
  exacts [ordConnected_Ioo, ordConnected_Ioi]

theorem Near.mono (h : Near k f R) (hR : R' ∈ zone R k) : Near k f R' := by
  have hs := Near.zone_sub hR
  have h0 : 0 < R' := by
    cases k
    exacts [hR.1, h.R_pos.trans hR]
  refine ⟨h0, h.anal.mono hs, ⟨fun x hx => h.slow.nonneg x (hs hx), ordConnected_zone _ _,
    fun x hx => h.slow.pos x (hs hx), fun x hx y hy => h.slow.fall x (hs hx) y (hs hy),
    fun x hx y hy => h.slow.rise x (hs hx) y (hs hy)⟩, fun x hx => h.falls x (hs hx),
    h.convex.subset hs (convex_iff_ordConnected.2 (ordConnected_zone _ _)),
    fun x hx => h.bend x (hs hx), h.flat, h.small⟩

theorem Near.pos_of_mem (h : Near k f R) {x : ℝ} (hx : x ∈ zone R k) : 0 < x := by
  cases k
  exacts [hx.1, h.R_pos.trans hx]

theorem Near.curved (h : Near k f R) {a b : ℝ} (hs : Ioo a b ⊆ zone R k) : Curved f a b :=
  ⟨fun x hx => h.slow.pos x (hs hx) (h.pos_of_mem (hs hx)),
    fun x hx => (h.anal x (hs hx)).contDiffAt.contDiffWithinAt,
    fun x hx => (h.falls x (hs hx)).ne, .inl (h.convex.subset hs (convex_Ioo a b))⟩

/-- Before an occupied bin all bins are occupied. -/
theorem fullIn_of_later (hE : NoEmpty) (hN : Near k f R) (hf : Density f) (hD : IsDomain f D)
    (hs : IsBest f D X s) {a : ℝ} {q r : Knot} (ha : a ∈ zone R k) (hq : q ∈ s) (hr : r ∈ s)
    (hrz : r.1 ∈ zone R k) (hqr : q.2 < r.2) : FullIn a q.1 s := by
  have hst : Steps s := (Zone.Cell.core_facts hs.1).1
  have pw := steps_iff.1 hst
  have key : ∀ (v : List Knot) (u : List Knot) (y z : Knot), s = u ++ y :: z :: v → a ≤ y.1 →
      y.2 = z.2 → ∀ w ∈ v, w.1 ≤ r.1 → w.2 = z.2 := by
    intro v
    induction v with
    | nil => simp
    | cons x v ih =>
      intro u y z e hay hyz w hw hwr
      have p1 := (List.pairwise_append.1 (e ▸ pw)).2.1
      have p2 := List.pairwise_cons.1 p1
      have p3 := List.pairwise_cons.1 p2.2
      have p4 := List.pairwise_cons.1 p3.2
      have hxr : x.1 ≤ r.1 := by
        rcases List.mem_cons.1 hw with rfl | hw
        exacts [hwr, (p4.1 w hw).1.le.trans hwr]
      have hx : x.2 = z.2 := by
        by_contra hne
        have h1 := (p3.1 x (by simp)).2
        have := hE k f R D _ X u v y z x hN hf hD (e ▸ hs)
          ((ordConnected_zone R k).out ha hrz ⟨hay, (p2.1 x (by simp)).1.le.trans hxr⟩)
          ((ordConnected_zone R k).out ha hrz
            ⟨hay.trans (p2.1 x (by simp)).1.le, hxr⟩) (by omega)
        omega
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hx
      · rw [← hx]
        exact ih (u ++ [y]) z x (by simp [e]) (hay.trans (p2.1 z (by simp)).1.le) hx.symm w hw hwr
  intro u y z v e hay hzq
  by_contra hlt
  have p1 := List.pairwise_append.1 (e ▸ pw)
  have p2 := List.pairwise_cons.1 p1.2.1
  have p3 := List.pairwise_cons.1 p2.2
  have hyz : y.2 = z.2 := by have := (p2.1 z (by simp)).2; omega
  -- `z ≤ q < r` in the list
  have hzq2 : z.2 ≤ q.2 := by
    have hq' : q ∈ u ++ y :: z :: v := e ▸ hq
    rcases List.mem_append.1 hq' with h | h
    · have h1 := (p1.2.2 q h z (by simp)).1; linarith
    · rcases List.mem_cons.1 h with rfl | h
      · have := (p2.1 z (by simp)).1; linarith
      · rcases List.mem_cons.1 h with rfl | h
        exacts [le_rfl, (p3.1 q h).2]
  have hr' : r ∈ u ++ y :: z :: v := e ▸ hr
  rcases List.mem_append.1 hr' with h | h
  · have := (p1.2.2 r h z (by simp)).2; omega
  · rcases List.mem_cons.1 h with rfl | h
    · omega
    · rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := key v u y z e hay hyz r h le_rfl; omega

/-- **Two common knots at observations**, and a common knot further on. -/
theorem same_of_knots (hE : NoEmpty) (hN : Near k f R) (hf : Density f) (hD : IsDomain f D)
    (hA : ∀ s s', IsBest f D X s → IsBest f D X s' → ∀ p q : Knot,
      p.1 ∈ zone R k → q.1 ∈ zone R k → p.1 < q.1 → p.1 ∈ range X → q.1 ∈ range X →
      p ∈ s → q ∈ s → p ∈ s' → q ∈ s' → FullIn p.1 q.1 s → FullIn p.1 q.1 s' →
        ∀ z : Knot, z.1 ∈ Icc p.1 q.1 → (z ∈ s ↔ z ∈ s'))
    (hs : IsBest f D X s) (hs' : IsBest f D X s') {p q r : Knot} (hp : p.1 ∈ zone R k)
    (hq : q.1 ∈ zone R k) (hr : r.1 ∈ zone R k) (hpq : p.1 < q.1) (hqr : q.2 < r.2)
    (op : p.1 ∈ range X) (oq : q.1 ∈ range X) (h : ∀ s, IsBest f D X s → p ∈ s ∧ q ∈ s ∧ r ∈ s)
    {I : Set ℝ} (hI : I.OrdConnected) (hIs : I ⊆ Icc p.1 q.1) : inside I s = inside I s' := by
  obtain ⟨a1, a2, a3⟩ := h s hs
  obtain ⟨b1, b2, b3⟩ := h s' hs'
  exact Rest.inside_congr hI (Zone.Cell.core_facts hs.1).1 (Zone.Cell.core_facts hs'.1).1
    fun z hz => hA s s' hs hs' p q hp hq hpq op oq a1 a2 b1 b2
      (fullIn_of_later hE hN hf hD hs hp a2 a3 hr hqr)
      (fullIn_of_later hE hN hf hD hs' hp b2 b3 hr hqr) z (hIs hz)

/-- A set in two parts: the bins of the whole and of the parts. -/
theorem inside_union (h : Steps s) {A S T : Set ℝ} {x : ℝ}
    (hS : ∀ y ∈ A, y ≤ x → y ∈ S) (hT : ∀ y ∈ A, x ≤ y → y ∈ T) :
    inside A s ≤ inside S s + inside T s + 1 := by
  classical
  induction s with
  | nil => simp [inside]
  | cons p s ih =>
    cases s with
    | nil => simp [inside]
    | cons q s =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
      have ih := ih h2
      have pw := List.pairwise_cons.1 (steps_iff.1 h2)
      simp only [inside]
      by_cases hc : p.2 < q.2 ∧ p.1 ∈ A ∧ q.1 ∈ A
      · obtain ⟨c1, c2, c3⟩ := hc
        by_cases k1 : q.1 ≤ x
        · simp only [c1, c2, c3, hS p.1 c2 (h1.1.le.trans k1), hS q.1 c3 k1, and_self, ite_true]
          omega
        · by_cases k2 : x ≤ p.1
          · simp only [c1, c2, c3, hT p.1 c2 k2, hT q.1 c3 (k2.trans h1.1.le), and_self, ite_true]
            omega
          · -- the cut lies in this bin, and the rest is in `T`
            have key : ∀ l : List Knot, (∀ z ∈ l, x ≤ z.1) → inside A l ≤ inside T l := fun l hl => by
              rw [Rest.inside_same (I := A) (I' := A ∩ Ici x) l fun z hz =>
                ⟨fun h => ⟨h, hl z hz⟩, fun h => h.1⟩]
              exact Rest.inside_mono (fun y (hy : y ∈ A ∩ Ici x) => hT y hy.1 hy.2) l
            have := key (q :: s) fun z hz => by
              rcases List.mem_cons.1 hz with rfl | hz
              · linarith
              · linarith [(pw.1 z hz).1]
            simp only [c1, c2, c3, and_self, ite_true]
            omega
      · simp only [hc, ite_false]; omega

/-- If two lists have the same bins in `S`, then in `A = S ∪ T` they differ by the bins in `T`. -/
theorem close_of_same {A S T : Set ℝ} {x E : ℝ} (hX : Function.Injective X) (hs : Gap.IsCore D X s)
    (hs' : Gap.IsCore D X s') (hSA : S ⊆ A) (hT : T.OrdConnected)
    (h : (∀ y ∈ A, y ≤ x → y ∈ S) ∧ (∀ y ∈ A, x ≤ y → y ∈ T) ∨
      (∀ y ∈ A, y ≤ x → y ∈ T) ∧ (∀ y ∈ A, x ≤ y → y ∈ S))
    (he : inside S s = inside S s') (hE : (obs X T : ℝ) ≤ E) :
    |(inside A s : ℝ) - inside A s'| ≤ E + 1 := by
  have key {s s' : List Knot} (hs : Gap.IsCore D X s) (he : inside S s = inside S s') :
      (inside A s : ℝ) ≤ inside A s' + E + 1 := by
    obtain ⟨h1, h2⟩ := Zone.Cell.core_facts hs
    have h3 : (inside T s : ℝ) ≤ obs X T := by
      exact_mod_cast Zone.Parts.inside_le_obs hX h1 h2 hT
    have h4 : (inside S s' : ℝ) ≤ inside A s' := by exact_mod_cast Rest.inside_mono hSA s'
    have h5 : (inside A s : ℝ) ≤ inside S s + inside T s + 1 := by
      rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact_mod_cast inside_union h1 a1 a2
      · have : inside A s ≤ inside T s + inside S s + 1 := inside_union h1 a1 a2
        have : (inside A s : ℝ) ≤ inside T s + inside S s + 1 := by exact_mod_cast this
        linarith
    rw [he] at h5
    linarith
  have h1 := key hs he
  have h2 := key hs' he.symm
  rw [abs_le]
  constructor <;> linarith

theorem upto_lt {x : ℝ} {j : Fin n} (h : x < X j) : upto X x < upto X (X j) := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun he => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.trans h.le
  · have : j ∈ Finset.univ.filter fun a => X a ≤ x := by
      rw [he]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.not_gt h

/-- `√n` is large. -/
theorem sqrt_large {δ : ℝ} (hδ : 0 < δ) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ δ * √n :=
  ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ).eventually_ge_atTop C

/-- **Three common knots at observations** in a curved interval. The first and the last one have
different counts. -/
theorem base_three (hB : BaseKnot) (hf : Density f) (hD : IsDomain f D) {a b : ℝ} (hab : a < b)
    (hc : Curved f a b) : LWHP f fun _ X => ∃ p q r : Knot, a < p.1 ∧ p.1 < q.1 ∧ q.1 < r.1 ∧
      r.1 < b ∧ p.2 < r.2 ∧ p.1 ∈ range X ∧ q.1 ∈ range X ∧ r.1 ∈ range X ∧
      ∀ s, IsBest f D X s → p ∈ s ∧ q ∈ s ∧ r ∈ s := by
  set d := (b - a) / 3
  have hd : 0 < d := by have : 0 < b - a := by linarith
                        positivity
  have hb : b = a + 3 * d := by simp only [d]; ring
  have sub {u w : ℝ} (h1 : a ≤ u) (h2 : w ≤ b) : Curved f u w := by
    have h := Ioo_subset_Ioo h1 h2
    exact ⟨fun x hx => hc.pos x (h hx), hc.smooth.mono h, fun x hx => hc.slope x (h hx),
      hc.convex.imp (·.subset h (convex_Ioo u w)) (·.subset h (convex_Ioo u w))⟩
  refine LWHP.of_mostly fun δ hδ => ?_
  have h3 : 0 < δ / 3 := by positivity
  have k1 := (hB f D a (a + d) hf hD (by linarith) (sub le_rfl (by linarith))).mostly h3
  have k2 := (hB f D (a + d) (a + 2 * d) hf hD (by linarith) (sub (by linarith) (by linarith))).mostly h3
  have k3 := (hB f D (a + 2 * d) b hf hD (by linarith) (sub (by linarith) le_rfl)).mostly h3
  refine ((k1.and k2 h3.le h3.le).and k3 (by positivity) h3.le).transfer (by linarith)
    (.of_forall fun n X ⟨⟨⟨i, m, hi, h1⟩, j, m', hj, h2⟩, l, m'', hl, h3⟩ => ?_)
  by_cases hne : ∃ s, IsBest f D X s
  · obtain ⟨s, hs⟩ := hne
    have hfit := (Zone.Cell.core_facts hs.1).2
    have e1 := (hfit _ (h1 s hs)).2
    have e3 := (hfit _ (h3 s hs)).1
    refine ⟨(X i, m), (X j, m'), (X l, m''), hi.1, hi.2.trans hj.1, hj.2.trans hl.1, hl.2, ?_,
      ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨l, rfl⟩, fun s hs => ⟨h1 s hs, h2 s hs, h3 s hs⟩⟩
    have e2 : upto X (X i) < below X (X l) := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun he => ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        linarith [hi.2, hj.1, hj.2, hl.1]
      · have : j ∈ Finset.univ.filter fun a => X a ≤ X i := by
          rw [he]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; linarith [hj.2, hl.1]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        linarith [hi.2, hj.1]
    simp only at e1 e3 ⊢
    omega
  · push Not at hne
    exact ⟨(X i, 0), (X j, 0), (X l, 1), hi.1, hi.2.trans hj.1, hj.2.trans hl.1, hl.2, one_pos,
      ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨l, rfl⟩, fun s hs => (hne s hs).elim⟩

/-- **The arm** in the coordinate `t`. -/
theorem sameIn_arm (hS : SureAgree) (hE : NoEmpty) (hT : TipKnot) (hB : BaseKnot) (hN : Near k f R)
    (hf : Density f) (hD : IsDomain f D) {J : ℤ} (hJ : (2 : ℝ) ^ J ∈ zone R k) (hδ : 0 < δ) :
    SameIn f D (k.arm J) δ := by
  set c : ℝ := 2 ^ J
  have hNc := hN.mono hJ
  have hsub := Near.zone_sub hJ
  have h3 : 0 < δ / 3 := by positivity
  have hA : LMostly f (δ / 3) fun n X => Function.Injective X ∧ ∀ s s', IsBest f D X s →
      IsBest f D X s' → ∀ p q : Knot, p.1 ∈ zone R k → q.1 ∈ zone R k → p.1 < q.1 →
      p.1 ∈ range X → q.1 ∈ range X → p ∈ s → q ∈ s → p ∈ s' → q ∈ s' → FullIn p.1 q.1 s →
      FullIn p.1 q.1 s' → ∀ z : Knot, z.1 ∈ Icc p.1 q.1 → (z ∈ s ↔ z ∈ s') :=
    (LWHP.of_ae fun n => by
      rw [← samples_eq_tail]
      exact (ae_injective f n).and (hS k f R D n hN hf hD)).mostly h3
  have hT := hT k f c D hNc hf hD (δ / 3) h3
  have hlarge := sqrt_large h3 1
  -- the two kinds of ends
  cases k with
  | pole =>
    have hcv : Curved f c R := hN.curved fun x hx => ⟨hJ.1.trans hx.1, hx.2⟩
    refine ((hA.and hT h3.le h3.le).and ((base_three hB hf hD hJ.2 hcv).mostly h3)
      (by positivity) h3.le).transfer (by linarith) (hlarge.mono fun n hn X hX s s' hs hs' => ?_)
    obtain ⟨⟨⟨hinj, hA⟩, i, j, hi, hj, hji, hb, ho, hz⟩, p, q, r, p1, p2, p3, p4, p5, o1, o2, o3, hp⟩ := hX
    have h0 : 0 < X i := hi.1
    have h1 : X i < c := hi.2
    have hsame := same_of_knots hE hN hf hD hA hs hs' (p := (X i, upto X (X i))) (q := p) (r := r)
      (hsub hi) ⟨h0.trans (h1.trans p1), by linarith⟩ ⟨h0.trans (by linarith), p4⟩ (h1.trans p1) p5
      ⟨i, rfl⟩ o1 (fun s hs => ⟨(hz s hs).1, (hp s hs).1, (hp s hs).2.2⟩)
      (ordConnected_Icc (a := X i) (b := c)) (Icc_subset_Icc_right p1.le)
    refine (close_of_same (T := Icc 0 (X i)) (x := X i) (A := Icc 0 c) hinj hs.1 hs'.1
      (Icc_subset_Icc_left h0.le) ordConnected_Icc
      (.inr ⟨fun y hy h => ⟨hy.1, h⟩, fun y hy h => ⟨h, hy.2⟩⟩) hsame ho).trans ?_
    have : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  | tail =>
    have hcv : Curved f R c := hN.curved fun x hx => hx.1
    refine ((hA.and hT h3.le h3.le).and ((base_three hB hf hD hJ hcv).mostly h3)
      (by positivity) h3.le).transfer (by linarith) (hlarge.mono fun n hn X hX s s' hs hs' => ?_)
    obtain ⟨⟨⟨hinj, hA⟩, i, j, hi, hj, hji, hb, ho, hz⟩, p, q, r, p1, p2, p3, p4, p5, o1, o2, o3, hp⟩ := hX
    have h1 : c < X i := hi
    have h2 : X i < X j := lt_of_le_of_ne hb hji.symm
    have hsame := same_of_knots hE hN hf hD hA hs hs' (p := p) (q := (X i, upto X (X i)))
      (r := (X j, upto X (X j))) p1 (hsub hi) (hsub hj) (by linarith : p.1 < X i) (upto_lt h2) o1
      ⟨i, rfl⟩ (fun s hs => ⟨(hp s hs).1, (hz s hs).1, (hz s hs).2⟩)
      (ordConnected_Icc (a := c) (b := X i)) (Icc_subset_Icc_left (by linarith))
    refine (close_of_same (T := Ici (X i)) (x := X i) (A := Ici c) hinj hs.1 hs'.1
      Icc_subset_Ici_self ordConnected_Ici
      (.inl ⟨fun y hy h => ⟨hy, h⟩, fun y hy h => h⟩) hsame ho).trans ?_
    have : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    nlinarith

/-- An arm that is short enough begins in the zone. -/
theorem eventually_zone {e : End} (hR : 0 < R) : ∀ᶠ J in deep e, (2 : ℝ) ^ J ∈ zone R (kind e) := by
  have h1 : Tendsto (fun J : ℤ => (2 : ℝ) ^ J) atTop atTop := Zone.tendsto_pt .top
  have h2 : Tendsto (fun J : ℤ => (2 : ℝ) ^ J) atBot (𝓝[>] 0) := by
    simpa [pt, End.filter, deep] using Zone.tendsto_pt (.right 0)
  have h3 : Ioo 0 R ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hR
  cases e
  exacts [h1.eventually (Ioi_mem_atTop R), h1.eventually (Ioi_mem_atTop R), h2.eventually h3,
    h2.eventually h3]

/-- **The statements give `GapAnalytic`.** -/
theorem gapAnalytic_of_parts (hN : NearEnd) (hS : SureAgree) (hE : NoEmpty) (hT : TipKnot)
    (hB : BaseKnot) : Agree.GapAnalytic := by
  intro f D hf hD e he hc _ ha hs hl δ hδ
  obtain ⟨R, hR⟩ := hN f D hf hD e he hc ha hs hl
  have hm := Edge.armMove f D e 0 0 hf.density hD
  exact (Zone.tendsto_pt e).frequently ((eventually_zone hR.R_pos).mono fun J hJ =>
    Agree.sameIn_pt hf.density e J (sameIn_arm hS hE hT hB hR hm.1 hm.2.1 hJ hδ)).frequently

/-- **The gap law** from the statements. -/
theorem gapLaw_of_parts (hN : NearEnd) (hS : ChainLeast → ChainDiffer → SureAgree)
    (h1 : ChainLeast) (h2 : ChainDiffer) (hE : NoEmpty) (hT : TipKnot) (hB : BaseKnot) : GapLaw :=
  Agree.gapLaw_of_analytic (gapAnalytic_of_parts hN (hS h1 h2) hE hT hB)

end TameBins.Last

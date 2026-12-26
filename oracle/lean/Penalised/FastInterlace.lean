module
public import Penalised.FastResponseProfile
import Mathlib.Tactic

/-! Interior interlacing for a common edge score. Bellman upper bounds,
tight along the two chains, let us compare the two swaps even when
the chains start and end at different points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse.Interlace

def edge (Y : ℝ → ℝ) (a b : ℝ) := (Y b - Y a)^2 / (b-a) - 1

/-- Remove a common affine slope. The correction telescopes along any chain. -/
theorem center (Y : ℝ → ℝ) (v : ℝ) {a b : ℝ} (hab : a < b) :
    edge Y a b = (Y b - Y a - v*(b-a))^2 / (b-a) +
      2*v*(Y b - Y a) - v^2*(b-a) - 1 := by
  unfold edge
  have hn := sub_ne_zero.mpr hab.ne'
  field_simp
  ring

/-- The middle slope v lies strictly above the first and below the last
chord slope. Uncrossing strictly increases the total score. -/
theorem edge_gain {Y : ℝ → ℝ} {a b c d v : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hl : Y c - Y a < v*(c-a)) (hm : Y d - Y c = v*(d-c))
    (hr : v*(b-d) < Y b - Y d) :
    edge Y a b + edge Y c d < edge Y a d + edge Y c b := by
  let A := v*(c-a) - (Y c - Y a)
  let B := Y b - Y d - v*(b-d)
  have h : (B-A)^2/(b-a) < A^2/(d-a) + B^2/(b-c) := by
    have hh : (B-A)^2 < A^2 + B^2 := by
      have ha : 0 < A := sub_pos.mpr hl
      have hb : 0 < B := sub_pos.mpr hr
      nlinarith [mul_pos ha hb]
    refine (div_lt_div_of_pos_right hh (show 0 < b-a by linarith)).trans_le ?_
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith))
      (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith))
  rw [center Y v (show a < b by linarith), center Y v hcd,
    center Y v (hac.trans hcd), center Y v (hcd.trans hdb),
    show Y b - Y a - v*(b-a) = B-A by unfold A B; linarith,
    show Y d - Y a - v*(d-a) = -A by unfold A; linarith,
    show Y b - Y c - v*(b-c) = B by unfold B; linarith,
    show Y d - Y c - v*(d-c) = 0 by linarith, neg_sq, zero_pow (by decide : 2 ≠ 0), zero_div]
  linarith

/-- The local supporting lines at both inner cuts imply the chord
inequalities needed for a strict gain. -/
theorem gain_of_support {Y : ℝ → ℝ} {a b c d l v r : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hl : l < v) (hr : v < r) (hm : Y d - Y c = v*(d-c))
    (hc : (l+v)*(a-c)/2 ≤ Y a - Y c)
    (hd : (v+r)*(b-d)/2 ≤ Y b - Y d) :
    edge Y a b + edge Y c d < edge Y a d + edge Y c b := by
  apply edge_gain hac hcd hdb _ hm
  · nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hac)]
  · nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hdb)]

/-- Bellman potentials F and G bound every feasible splice from above.
The interval covers the common portion of the two horizons. -/
def Major (E : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (L R : ℝ) : Prop :=
  ∀ a b, L ≤ a → b ≤ R → 1/2 ≤ b-a → b-a ≤ 2 → E a b ≤ F b - F a

def Tight (E : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  E a b = F b - F a

variable {E : ℝ → ℝ → ℝ} {F G : ℝ → ℝ} {L R : ℝ}

/-- A strict uncrossing forces opposite strict orders at its two ends. -/
theorem nested_orders (hf : Major E F L R) (hg : Major E G L R)
    {a b c d : ℝ} (ha : L ≤ a) (hb : b ≤ R) (hac : a < c)
    (hdb : d < b) (hlo : 1/2 ≤ d-c) (hhi : b-a ≤ 2)
    (hA : Tight E F a b) (hB : Tight E G c d)
    (hs : E a b + E c d < E a d + E c b) :
    F a - G a > F c - G c ∧ F b - G b < F d - G d := by
  unfold Tight at hA hB
  constructor
  · linarith [hg a d ha (by linarith) (by linarith) (by linarith),
      hf c b (by linarith) hb (by linarith) (by linarith)]
  · linarith [hf a d ha (by linarith) (by linarith) (by linarith),
      hg c b (by linarith) hb (by linarith) (by linarith)]

/-- The first chain's potential difference is nonincreasing along
its edges, the second's nondecreasing along its edges. Two strict
crossings with the same orientation would reverse both orders. -/
theorem no_double {b d a' c' : ℝ}
    (first : F b - G b < F d - G d)
    (last : F a' - G a' > F c' - G c')
    (alongA : F a' - G a' ≤ F b - G b)
    (alongB : F d - G d ≤ F c' - G c') : False :=
  (not_lt_of_ge alongA) (first.trans (alongB.trans_lt last))

/-- A family of outer edges and a set of inner cuts in their open gaps.
The potential comparisons between edges follow by summing ordinary
Bellman inequalities on the intervening path, which can have zero edges.
Every pair of inner cuts closer than 1.05 must be consecutive under the
lower spacing bound 0.95, hence is required to be tight. -/
structure Region (E : ℝ → ℝ → ℝ) (F G : ℝ → ℝ) (L R : ℝ)
    (A B : Finset ℝ) (right : ℝ → ℝ) : Prop where
  majorA : Major E F L R
  majorB : Major E G L R
  outer : ∀ a ∈ A, L ≤ a ∧ right a ≤ R ∧ right a - a ≤ 1.05 ∧ Tight E F a (right a)
  apart : ∀ a ∈ A, ∀ a' ∈ A, a < a' → right a ≤ a'
  alongA : ∀ a ∈ A, ∀ a' ∈ A, a < a' → F a' - G a' ≤ F (right a) - G (right a)
  alongB : ∀ b ∈ B, ∀ b' ∈ B, b < b' → F b - G b ≤ F b' - G b'
  spaced : ∀ c ∈ B, ∀ d ∈ B, c < d → 0.95 ≤ d-c
  inner : ∀ c ∈ B, ∀ d ∈ B, c < d → d-c ≤ 1.05 → Tight E G c d
  gain : ∀ a ∈ A, ∀ c ∈ B, ∀ d ∈ B, a < c → c < d → d < right a →
    E a (right a) + E c d < E a d + E c (right a)

variable {A B : Finset ℝ} {right : ℝ → ℝ}

def gap (B : Finset ℝ) (right : ℝ → ℝ) (a : ℝ) : Finset ℝ :=
  B.filter (fun c => a < c ∧ c < right a)

theorem Region.two (H : Region E F G L R A B right) {a : ℝ} (ha : a ∈ A) :
    (gap B right a).card ≤ 2 := by
  by_contra! ht
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp ht
  simp only [gap, Finset.mem_filter] at hx hy hz
  have hi := (H.outer a ha).2.2.1
  have step {u v : ℝ} (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
      0.95 ≤ v-u ∨ 0.95 ≤ u-v := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact Or.inl (H.spaced u hu v hv h)
    · exact Or.inr (H.spaced v hv u hu h)
  rcases step hx.1 hy.1 hxy with h1|h1 <;>
    rcases step hx.1 hz.1 hxz with h2|h2 <;>
    rcases step hy.1 hz.1 hyz with h3|h3 <;> linarith

theorem Region.cross (H : Region E F G L R A B right) {a : ℝ} (ha : a ∈ A)
    (h : 1 < (gap B right a).card) :
    ∃ c ∈ B, ∃ d ∈ B, a < c ∧ d < right a ∧
      F a - G a > F c - G c ∧ F (right a) - G (right a) < F d - G d := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp h
  simp only [gap, Finset.mem_filter] at hx hy
  have pair : ∃ c ∈ B, ∃ d ∈ B, a < c ∧ c < d ∧ d < right a := by
    rcases lt_or_gt_of_ne hne with hxy|hyx
    · exact ⟨x,hx.1,y,hy.1,hx.2.1,hxy,hy.2.2⟩
    · exact ⟨y,hy.1,x,hx.1,hy.2.1,hyx,hx.2.2⟩
  obtain ⟨c,hc,d,hd,hac,hcd,hdb⟩ := pair
  obtain ⟨hL,hR,hsize,hout⟩ := H.outer a ha
  have hlo := H.spaced c hc d hd hcd
  exact ⟨c,hc,d,hd,hac,hdb,nested_orders H.majorA H.majorB hL hR hac hdb
    (by linarith) (by linarith) hout (H.inner c hc d hd hcd (by linarith))
    (H.gain a ha c hc d hd hac hcd hdb)⟩

theorem Region.unique_double (H : Region E F G L R A B right)
    {a a' : ℝ} (ha : a ∈ A) (ha' : a' ∈ A) (h : a < a')
    (hn : 1 < (gap B right a).card) (hn' : 1 < (gap B right a').card) : False := by
  obtain ⟨_,_,d,hd,_,hdb,_,hf⟩ := H.cross ha hn
  obtain ⟨c,hc,_,_,hac,_,hl,_⟩ := H.cross ha' hn'
  exact no_double hf hl (H.alongA a ha a' ha' h)
    (H.alongB d hd c hc ((hdb.trans_le (H.apart a ha a' ha' h)).trans hac))

/-- In all complete open gaps combined there is at most one excess cut. -/
theorem Region.count (H : Region E F G L R A B right)
    (hcover : ∀ b ∈ B, ∃ a ∈ A, a < b ∧ b < right a) :
    B.card ≤ A.card + 1 := by
  let D := A.filter fun a => 1 < (gap B right a).card
  have hd : D.card ≤ 1 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
    simp only [D, Finset.mem_filter] at ha hb
    rcases lt_or_gt_of_ne hab with h|h
    · exact H.unique_double ha.1 hb.1 h ha.2 hb.2
    · exact H.unique_double hb.1 ha.1 h hb.2 ha.2
  have hsub : B ⊆ A.biUnion (gap B right) := by
    intro b hb
    obtain ⟨a,ha,hab⟩ := hcover b hb
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hb,hab⟩⟩
  calc
    B.card ≤ ∑ a ∈ A, (gap B right a).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (1 + if 1 < (gap B right a).card then 1 else 0) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hh := H.two ha
      split <;> omega
    _ = A.card + D.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [D]
    _ ≤ A.card + 1 := by omega

/-- Telescoping along a finite segment of the first optimal chain.
A shared endpoint corresponds to a path with no edges. -/
theorem along_path (hg : Major E G L R) {a b : ℝ}
    (hp : Relation.ReflTransGen
      (fun x y => L ≤ x ∧ y ≤ R ∧ 1/2 ≤ y-x ∧ y-x ≤ 2 ∧ Tight E F x y) a b) :
    F b - G b ≤ F a - G a := by
  induction hp with
  | refl => exact le_rfl
  | @tail x y _ step ih =>
    obtain ⟨hl,hr,hlo,hhi,ht⟩ := step
    unfold Tight at ht
    linarith [hg x y hl hr hlo hhi]

/-- End buffers may leave some cuts uncovered. -/
theorem Region.count_with_ends (H : Region E F G L R A B right)
    (ends : Finset ℝ) (hcover : ∀ b ∈ B, b ∉ ends → ∃ a ∈ A, a < b ∧ b < right a) :
    B.card ≤ A.card + 1 + ends.card := by
  have hh : Region E F G L R A (B \ ends) right := {
    majorA := H.majorA
    majorB := H.majorB
    outer := H.outer
    apart := H.apart
    alongA := H.alongA
    alongB := fun b hb c hc => H.alongB b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1
    spaced := fun b hb c hc => H.spaced b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1
    inner := fun b hb c hc => H.inner b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1
    gain := fun a ha b hb c hc => H.gain a ha b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1 }
  have h := hh.count (fun b hb => hcover b (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2)
  have hsub : B ⊆ (B \ ends) ∪ ends := by
    intro x hx
    by_cases he : x ∈ ends
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,he⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Both orientations of the open-gap estimate bound absolute discrepancy. -/
theorem discrepancy {other : ℝ → ℝ}
    (H : Region E F G L R A B right) (H' : Region E G F L R B A other)
    (ends : Finset ℝ)
    (hB : ∀ b ∈ B, b ∉ ends → ∃ a ∈ A, a < b ∧ b < right a)
    (hA : ∀ a ∈ A, a ∉ ends → ∃ b ∈ B, b < a ∧ a < other b) :
    |(B.card : ℤ) - A.card| ≤ 1 + (ends.card : ℤ) := by
  have hb := H.count_with_ends ends hB
  have ha := H'.count_with_ends ends hA
  rw [abs_le]
  omega

end OracleCount.Penalised.Extreme.Fast.LongResponse.Interlace

module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! The trees of a map g of a finite set to itself. Every point ends on a cycle. The points on
cycles are the roots, and the tree of a root holds the points whose first cyclic point it is.
Fix which point lies in which tree. Then the maps with ordered roots are counted by a product
over the trees, times the number of permutations of the roots. -/

open Finset Function
noncomputable section
@[expose] public section
namespace OracleCount
variable {ι : Type*} [Fintype ι] {r : ℕ} {g h : ι → ι} {a : Fin r → ι} {b : ι → Fin r}

open Classical in
/-- The points on cycles. -/
def roots (g : ι → ι) : Finset ι := {x | x ∈ periodicPts g}

open Classical in
/-- The points whose first point on a cycle is p. -/
def tree (g : ι → ι) (p : ι) : Finset ι :=
  univ.filter fun x => ∃ m, g^[m] x = p ∧ ∀ j < m, g^[j] x ∉ roots g

/-- a lists the roots of g, each once. -/
def Lists (g : ι → ι) (a : Fin r → ι) : Prop := Injective a ∧ ∀ x, x ∈ roots g ↔ x ∈ Set.range a

/-- a lists the roots of g, and the tree of a i is where b = i. -/
structure Labels (g : ι → ι) (a : Fin r → ι) (b : ι → Fin r) : Prop where
  sec : ∀ i, b (a i) = i
  root : ∀ x, x ∈ roots g ↔ x ∈ Set.range a
  step : ∀ x, x ∉ roots g → b (g x) = b x

theorem mem_roots {x : ι} : x ∈ roots g ↔ x ∈ periodicPts g := by simp [roots]

theorem mem_tree {x p : ι} :
    x ∈ tree g p ↔ ∃ m, g^[m] x = p ∧ ∀ j < m, g^[j] x ∉ roots g := by simp [tree]

theorem reach (g : ι → ι) (x : ι) : ∃ m, g^[m] x ∈ roots g := by
  obtain ⟨m, k, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite fun m => g^[m] x
  wlog hlt : m < k generalizing m k
  · exact this k m hne.symm he.symm (by omega)
  refine ⟨m, mem_roots.2 ⟨k - m, by omega, ?_⟩⟩
  rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hlt.le]
  exact he.symm

/-- If the maps agree off S, every orbit of g reaches S, and h permutes S, then S are the roots of h. -/
theorem roots_eq {S : Finset ι} (hS : ∀ x ∈ S, h x ∈ S) (hi : Set.InjOn h S)
    (hr : ∀ x, ∃ m, g^[m] x ∈ S) (he : ∀ x ∉ S, h x = g x) (x : ι) : x ∈ roots h ↔ x ∈ S := by
  have stay : ∀ m, ∀ y ∈ S, h^[m] y ∈ S := by
    intro m
    induction m with
    | zero => intro y hy; exact hy
    | succ m ih => intro y hy; exact ih _ (hS y hy)
  have hit : ∀ m y, g^[m] y ∈ S → ∃ k, h^[k] y ∈ S := by
    intro m
    induction m with
    | zero => intro y hy; exact ⟨0, hy⟩
    | succ m ih =>
      intro y hy
      by_cases hyS : y ∈ S
      · exact ⟨0, hyS⟩
      · obtain ⟨k, hk⟩ := ih (g y) hy
        exact ⟨k+1, by rw [iterate_succ_apply, he y hyS]; exact hk⟩
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := mem_roots.1 hx
    obtain ⟨m, hm⟩ := hr x
    obtain ⟨k, hk⟩ := hit m x hm
    have h1 := (hx.mul_const k).eq
    have h2 : k ≤ p * k := Nat.le_mul_of_pos_left k hp
    rw [← Nat.sub_add_cancel h2, iterate_add_apply] at h1
    rw [← h1]; exact stay _ _ hk
  · intro hx
    obtain ⟨m, k, hne, hmk⟩ := Finite.exists_ne_map_eq_of_infinite fun m => h^[m] x
    wlog hlt : m < k generalizing m k
    · exact this k m hne.symm hmk.symm (by omega)
    have inj : ∀ m, Set.InjOn h^[m] S := by
      intro m
      induction m with
      | zero => intro y _ z _ h; exact h
      | succ m ih =>
        intro y hy z hz hyz
        exact hi hy hz (ih (hS y hy) (hS z hz) hyz)
    refine mem_roots.2 ⟨k - m, by omega, ?_⟩
    refine inj m (stay _ _ hx) hx ?_
    rw [← iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hmk.symm

theorem Labels.lists (hl : Labels g a b) : Lists g a :=
  ⟨fun i j h => by rw [← hl.sec i, h, hl.sec], hl.root⟩

theorem Labels.along (hl : Labels g a b) {x : ι} : ∀ {m}, (∀ j < m, g^[j] x ∉ roots g) →
    b (g^[m] x) = b x := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hj
    rw [iterate_succ_apply', hl.step _ (hj m (Nat.lt_succ_self m)), ih fun j h => hj j (by omega)]

/-- The first point on a cycle. -/
theorem first_root (g : ι → ι) (x : ι) :
    ∃ m, g^[m] x ∈ roots g ∧ ∀ j < m, g^[j] x ∉ roots g := by
  classical
  exact ⟨Nat.find (reach g x), Nat.find_spec (reach g x), fun j hj => Nat.find_min _ hj⟩

theorem first_unique {x : ι} {m k : ℕ} (h1 : g^[m] x ∈ roots g) (h2 : ∀ j < m, g^[j] x ∉ roots g)
    (h3 : g^[k] x ∈ roots g) (h4 : ∀ j < k, g^[j] x ∉ roots g) : m = k := by
  rcases lt_trichotomy m k with h | h | h
  · exact absurd h1 (h4 m h)
  · exact h
  · exact absurd h3 (h2 k h)

/-- The labels are the trees. -/
theorem Labels.tree_eq (hl : Labels g a b) (i : Fin r) : tree g (a i) = univ.filter fun x => b x = i := by
  ext x
  rw [mem_tree, mem_filter, and_iff_right (mem_univ x)]
  constructor
  · rintro ⟨m, hm, hj⟩
    rw [← hl.along hj, hm, hl.sec]
  · intro hb
    obtain ⟨m, hm, hj⟩ := first_root g x
    obtain ⟨j, hj'⟩ := (hl.root _).1 hm
    refine ⟨m, ?_, hj⟩
    rw [← hb, ← hl.along hj, ← hj', hl.sec]

/-- A list of the roots gives exactly one labelling. -/
theorem exists_labels (hl : Lists g a) : ∃! b, Labels g a b := by
  have hex : ∀ x, ∃ i m, g^[m] x = a i ∧ ∀ j < m, g^[j] x ∉ roots g := fun x => by
    obtain ⟨m, hm, hj⟩ := first_root g x
    obtain ⟨i, hi⟩ := (hl.2 _).1 hm
    exact ⟨i, m, hi.symm, hj⟩
  have ha (i) : a i ∈ roots g := (hl.2 _).2 ⟨i, rfl⟩
  have uniq {x i j m k} (h1 : g^[m] x = a i) (h2 : ∀ j < m, g^[j] x ∉ roots g)
      (h3 : g^[k] x = a j) (h4 : ∀ j < k, g^[j] x ∉ roots g) : i = j := by
    have := first_unique (h1 ▸ ha i) h2 (h3 ▸ ha j) h4
    subst this
    exact hl.1 (h1.symm.trans h3)
  choose b M h1 h2 using hex
  refine ⟨b, ⟨fun i => ?_, hl.2, fun x hx => ?_⟩, fun c hc => ?_⟩
  · exact uniq (h1 (a i)) (h2 _) (m := M (a i)) (k := 0) rfl (by simp)
  · refine uniq (x := x) (m := M (g x) + 1) (h1 (g x)) ?_ (h1 x) (h2 x)
    intro j hj
    rcases j with _ | j
    · exact hx
    · exact h2 (g x) j (by omega)
  · funext x
    rw [← hc.along (h2 x), h1, hc.sec]

/-! ### Counting with fixed labels -/

/-- Number of maps with one point on cycles, that is, of trees with a root. -/
def rooted (κ : Type*) [Fintype κ] [DecidableEq κ] : ℕ := #{g : κ → κ | #(roots g) = 1}

/-- Put together one map for each label. -/
def joinMaps (b : ι → Fin r) (t : ∀ i, {x // b x = i} → {x // b x = i}) (x : ι) : ι := t (b x) ⟨x, rfl⟩

omit [Fintype ι] in
theorem join_apply (t : ∀ i, {x // b x = i} → {x // b x = i}) {i : Fin r} (y : {x // b x = i}) :
    joinMaps b t y = t i y := by
  obtain ⟨x, rfl⟩ := y; rfl

omit [Fintype ι] in
theorem join_iterate (t : ∀ i, {x // b x = i} → {x // b x = i}) {i : Fin r} (m : ℕ) :
    ∀ y : {x // b x = i}, (joinMaps b t)^[m] y = (t i)^[m] y := by
  induction m with
  | zero => intro y; rfl
  | succ m ih => intro y; rw [iterate_succ_apply, join_apply, ih, iterate_succ_apply]

theorem join_roots (t : ∀ i, {x // b x = i} → {x // b x = i}) {i : Fin r} (y : {x // b x = i}) :
    (y : ι) ∈ roots (joinMaps b t) ↔ y ∈ roots (t i) := by
  simp only [mem_roots, periodicPts, Set.mem_ofPred_eq, IsPeriodicPt, IsFixedPt, join_iterate,
    Subtype.ext_iff]

/-- Maps that keep the labels and have the root a i in tree i. -/
def Forest (h : ι → ι) (a : Fin r → ι) (b : ι → Fin r) : Prop :=
  (∀ i, b (a i) = i) ∧ (∀ x, x ∈ roots h ↔ x ∈ Set.range a) ∧ ∀ x, b (h x) = b x

variable [DecidableEq ι]

open Classical in
theorem forest_card (b : ι → Fin r) :
    #{p : (ι → ι) × (Fin r → ι) | Forest p.1 p.2 b} = ∏ i, rooted {x // b x = i} := by
  unfold rooted
  rw [← Fintype.card_piFinset]
  symm
  have key (t : ∀ i, {x // b x = i} → {x // b x = i})
      (ht : t ∈ Fintype.piFinset fun i => ({g | #(roots g) = 1} : Finset _)) :
      ∃ s : ∀ i, {x // b x = i}, ∀ i, roots (t i) = {s i} := by
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, card_eq_one] at ht
    exact ⟨fun i => (ht i).choose, fun i => (ht i).choose_spec⟩
  refine card_bij (fun t ht => (joinMaps b t, fun i => ((key t ht).choose i : ι))) ?_ ?_ ?_
  · intro t ht
    have hs := (key t ht).choose_spec
    generalize (key t ht).choose = s at hs
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun i => (s i).2, fun x => ?_, fun x => (t (b x) ⟨x, rfl⟩).2⟩
    rw [show x = ((⟨x, rfl⟩ : {y // b y = b x}) : ι) from rfl, join_roots, hs, mem_singleton]
    constructor
    · intro h; exact ⟨b x, (congrArg Subtype.val h).symm⟩
    · rintro ⟨i, hi⟩
      have hb : b x = i := by rw [← show ((s i : ι)) = x from hi]; exact (s i).2
      subst hb; exact Subtype.ext hi.symm
  · intro t _ u _ htu
    have h1 := (Prod.ext_iff.1 htu).1
    funext i y
    exact Subtype.ext (by rw [← join_apply, ← join_apply]; exact congrFun h1 y)
  · rintro ⟨h, a⟩ hf
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hf).2
    let t : ∀ i, {x // b x = i} → {x // b x = i} := fun i y => ⟨h y, (h3 y).trans y.2⟩
    have hj : joinMaps b t = h := rfl
    have hs (i) : roots (t i) = {⟨a i, h1 i⟩} := by
      ext y
      rw [← join_roots t y, hj, mem_singleton]
      refine (h2 y).trans ⟨?_, fun hy => ⟨i, by rw [hy]⟩⟩
      rintro ⟨j, hj⟩
      have : j = i := by rw [← h1 j, hj]; exact y.2
      subst this; exact Subtype.ext hj.symm
    have ht : t ∈ Fintype.piFinset fun i => ({g | #(roots g) = 1} : Finset _) := by
      simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
      intro i; rw [hs]; rfl
    refine ⟨t, ht, Prod.ext hj (funext fun i => ?_)⟩
    have := (key t ht).choose_spec i
    rw [hs, singleton_inj] at this
    exact (congrArg Subtype.val this).symm

/-- Let the roots move by π. -/
def turn (b : ι → Fin r) (π : Equiv.Perm (Fin r)) (h : ι → ι) (a : Fin r → ι) (x : ι) : ι :=
  if x = a (b x) then a (π (b x)) else h x

open Classical in
/-- **Maps with labelled trees.** With the points of each tree and the order of the trees given,
there are r! times the product of the numbers of rooted trees. -/
theorem labels_card (b : ι → Fin r) :
    #{p : (ι → ι) × (Fin r → ι) | Labels p.1 p.2 b} = r.factorial * ∏ i, rooted {x // b x = i} := by
  rw [← forest_card b, show r.factorial = #(univ : Finset (Equiv.Perm (Fin r))) by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin], ← card_product]
  symm
  have fix {h : ι → ι} {a : Fin r → ι} (hf : Forest h a b) (i) : h (a i) = a i := by
    have h1 : h (a i) ∈ roots h := mem_roots.2
      ((bijOn_periodicPts h).mapsTo (mem_roots.1 ((hf.2.1 _).2 ⟨i, rfl⟩)))
    obtain ⟨j, hj⟩ := (hf.2.1 _).1 h1
    have : j = i := by rw [← hf.1 j, hj, hf.2.2, hf.1]
    rw [← hj, this]
  have off {a : Fin r → ι} (ha : ∀ i, b (a i) = i) {x : ι} : x = a (b x) ↔ x ∈ Set.range a :=
    ⟨fun h => ⟨_, h.symm⟩, by rintro ⟨i, rfl⟩; rw [ha]⟩
  refine card_bij (fun p _ => (turn b p.1 p.2.1 p.2.2, p.2.2)) ?_ ?_ ?_
  · rintro ⟨π, h, a⟩ hp
    have hf : Forest h a b := (mem_filter.1 (mem_product.1 hp).2).2
    simp only [mem_filter, mem_univ, true_and]
    have hr : ∀ x, x ∈ roots (turn b π h a) ↔ x ∈ roots h := by
      refine roots_eq (g := h) (fun x hx => ?_) ?_ (reach h) fun x hx => ?_
      · rw [turn, ite_eq_left ((off hf.1).2 ((hf.2.1 x).1 hx))]
        exact (hf.2.1 _).2 ⟨_, rfl⟩
      · intro x hx y hy hxy
        have h1 := (off hf.1).2 ((hf.2.1 x).1 hx)
        have h2 := (off hf.1).2 ((hf.2.1 y).1 hy)
        rw [turn, turn, ite_eq_left h1, ite_eq_left h2] at hxy
        have := congrArg b hxy
        rw [hf.1, hf.1] at this
        rw [h1, h2, π.injective this]
      · rw [turn, ite_eq_right fun h1 => hx ((hf.2.1 x).2 ((off hf.1).1 h1))]
    refine ⟨hf.1, fun x => (hr x).trans (hf.2.1 x), fun x hx => ?_⟩
    rw [turn, ite_eq_right fun h1 => hx ((hr x).2 ((hf.2.1 x).2 ((off hf.1).1 h1))), hf.2.2]
  · rintro ⟨π, h, a⟩ hp ⟨ρ, k, c⟩ hq he
    have hf : Forest h a b := (mem_filter.1 (mem_product.1 hp).2).2
    have hf' : Forest k c b := (mem_filter.1 (mem_product.1 hq).2).2
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    simp only at h1 h2
    subst h2
    have h3 : π = ρ := by
      ext i
      have := congrArg b (congrFun h1 (a i))
      simp only [turn, hf.1, ↓reduceIte] at this
      rw [this]
    have h4 : h = k := by
      funext x
      by_cases hx : x = a (b x)
      · rw [hx, fix hf, fix hf']
      · have := congrFun h1 x
        rwa [turn, turn, ite_eq_right hx, ite_eq_right hx] at this
    rw [h3, h4]
  · rintro ⟨g, a⟩ hg
    have hl : Labels g a b := (mem_filter.1 hg).2
    have hro (i) : g (a i) = a (b (g (a i))) := (off hl.sec).2 ((hl.root _).1 (mem_roots.2
      ((bijOn_periodicPts g).mapsTo (mem_roots.1 ((hl.root _).2 ⟨i, rfl⟩)))))
    have hinj : Injective fun i => b (g (a i)) := fun i j hij => hl.lists.1
      ((bijOn_periodicPts g).injOn (mem_roots.1 ((hl.root _).2 ⟨i, rfl⟩))
        (mem_roots.1 ((hl.root _).2 ⟨j, rfl⟩)) (by rw [hro i, hro j]; exact congrArg a hij))
    let π : Equiv.Perm (Fin r) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    let h : ι → ι := fun x => if x = a (b x) then x else g x
    have hr : ∀ x, x ∈ roots h ↔ x ∈ roots g := by
      have still {x} (hx : x ∈ roots g) : h x = x := ite_eq_left ((off hl.sec).2 ((hl.root x).1 hx))
      refine roots_eq (g := g) (fun x hx => by rwa [still hx]) (fun x hx y hy hxy => ?_) (reach g)
        fun x hx => ite_eq_right fun h1 => hx ((hl.root x).2 ((off hl.sec).1 h1))
      rwa [still hx, still hy] at hxy
    refine ⟨(π, h, a), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hl.sec,
      fun x => (hr x).trans (hl.root x), fun x => ?_⟩⟩, Prod.ext (funext fun x => ?_) rfl⟩
    · by_cases hx : x = a (b x)
      · simp only [h, ite_eq_left hx]
      · simp only [h, ite_eq_right hx]
        exact hl.step x fun h1 => hx ((off hl.sec).2 ((hl.root x).1 h1))
    · by_cases hx : x = a (b x)
      · simp only [turn, ite_eq_left hx]
        change a (b (g (a (b x)))) = g x
        rw [← hro, ← hx]
      · simp only [turn, h, ite_eq_right hx]

end OracleCount

module

public import TameBins.EdgeInterface
public import TameBins.FlatChord
public import TameBins.GapExist
public import CountClt.PoissonWindow
import Mathlib.Tactic

/-!
# Reflection and translation of the best histograms

`small_flip`: `SmallArm` for the reflected density gives `SmallArm`. A translation is a product of two
reflections, so `armMove : ArmMove` follows. The list of knots is reversed and the count `k` of a
knot becomes `n - k`. The loss, the number of bins and the number of bins in a set are sums over
neighbouring knots (`pairs`), so one lemma on such sums is enough.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge.Move
open OracleCount (Batch draw poissonSample countIn)
open OracleCount.CLT (countField countIn_field mapBatch)
open FreeCuts (Knot below upto loss binLoss)
open FreeCuts.Notch (Rel)
open Rest (inside SmallArm Close Within)
open Gap (cells IsBest IsCore knots right)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D I : Set ℝ} {s u v : List Knot} {a : ℝ}

/-! ### Sums over neighbours -/

/-- The sum of `F` over all pairs of neighbours. -/
def pairs (F : Knot → Knot → ℝ) : List Knot → ℝ
  | p :: q :: s => F p q + pairs F (q :: s)
  | _ => 0

theorem pairs_append (F : Knot → Knot → ℝ) (p : Knot) (v : List Knot) :
    ∀ u : List Knot, pairs F (u ++ p :: v) = pairs F (u ++ [p]) + pairs F (p :: v)
  | [] => by simp [pairs]
  | [a] => by cases v <;> simp [pairs]
  | a :: b :: u => by
    have := pairs_append F p v (b :: u)
    simp only [List.cons_append, pairs] at this ⊢
    rw [this]; ring

theorem pairs_flip (F : Knot → Knot → ℝ) (φ : Knot → Knot) :
    ∀ s : List Knot, pairs F (s.map φ).reverse = pairs (fun p q => F (φ q) (φ p)) s
  | [] => rfl
  | [_] => rfl
  | p :: q :: s => by
    have h := pairs_flip F φ (q :: s)
    simp only [List.map_cons, List.reverse_cons] at h ⊢
    rw [List.append_assoc, List.singleton_append, pairs_append, h]
    simp [pairs, add_comm]

theorem pairs_congr {F G : Knot → Knot → ℝ} :
    ∀ s : List Knot, (∀ p ∈ s, ∀ q ∈ s, F p q = G p q) → pairs F s = pairs G s
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: s, h => by
    rw [pairs, pairs, h p (by simp) q (by simp), pairs_congr (q :: s) fun a ha b hb =>
      h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]

theorem loss_pairs (f : ℝ → ℝ) (n : ℕ) : ∀ s, loss f n s = pairs (binLoss f n) s
  | [] => rfl
  | [_] => rfl
  | p :: q :: s => by rw [loss, pairs, loss_pairs f n (q :: s)]

open Classical in
theorem inside_pairs (I : Set ℝ) : ∀ s, (inside I s : ℝ) =
    pairs (fun p q => if p.2 < q.2 ∧ p.1 ∈ I ∧ q.1 ∈ I then 1 else 0) s
  | [] => by simp [inside, pairs]
  | [_] => by simp [inside, pairs]
  | p :: q :: s => by rw [inside, pairs, ← inside_pairs I (q :: s)]; push_cast; rfl

/-- One for an occupied bin. -/
def occ (p q : Knot) : ℝ := if p.2 < q.2 then 1 else 0

theorem right_pairs (n : ℕ) : ∀ (s : List Knot) (p : Knot),
    ((right n (p :: s)).length : ℝ) = pairs occ (p :: (s ++ [(0, n)]))
  | [], p => by by_cases h : p.2 < n <;> simp [right, pairs, occ, h]
  | q :: s, p => by
    have ih := right_pairs n s q
    rw [List.cons_append, pairs, ← ih, right]
    by_cases h : p.2 < q.2 <;> simp [occ, h, add_comm]

theorem cells_pairs (n : ℕ) (h : s ≠ []) :
    ((cells n s).length : ℝ) = pairs occ ((0, 0) :: (s ++ [(0, n)])) := by
  cases s with
  | nil => exact absurd rfl h
  | cons p s =>
    rw [List.cons_append, pairs, ← right_pairs, cells]
    by_cases h : 0 < p.2 <;> simp [occ, h, add_comm]

/-! ### The reflection -/

/-- The knot after the reflection `x ↦ a - x`. -/
def fk (a : ℝ) (n : ℕ) (z : Knot) : Knot := (a - z.1, n - z.2)

/-- The list after the reflection. -/
def flip (a : ℝ) (n : ℕ) (s : List Knot) : List Knot := (s.map (fk a n)).reverse

theorem mem_flip {w : Knot} : w ∈ flip a n s ↔ ∃ z ∈ s, fk a n z = w := by simp [flip]

theorem upto_flip (a : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    upto (fun i => a - X i) (a - x) = n - below X x := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => X i < x)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have e : upto (fun i => a - X i) (a - x) = (Finset.univ.filter fun i => ¬ X i < x).card := by
    unfold upto; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> linarith
  rw [e, below]; omega

theorem below_flip (a : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    below (fun i => a - X i) (a - x) = n - upto X x := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => X i ≤ x)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have e : below (fun i => a - X i) (a - x) = (Finset.univ.filter fun i => ¬ X i ≤ x).card := by
    unfold below; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> linarith
  rw [e, upto]; omega

/-- The reflected domain. -/
abbrev fD (a : ℝ) (D : Set ℝ) : Set ℝ := {t | a - t ∈ D}

theorem below_flip_iff : BddBelow (fD a D) ↔ BddAbove D := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨a - b, fun x hx => ?_⟩
    have := hb (show a - x ∈ fD a D by simpa [fD] using hx)
    linarith
  · rintro ⟨b, hb⟩
    refine ⟨a - b, fun x (hx : a - x ∈ D) => ?_⟩
    have := hb hx
    linarith

theorem above_flip_iff : BddAbove (fD a D) ↔ BddBelow D := by
  have h := below_flip_iff (a := a) (D := fD a D)
  rw [show fD a (fD a D) = D by ext x; simp [fD]] at h
  exact h.symm

theorem fk_mem {z : Knot} (hz : z ∈ knots D X) : fk a n z ∈ knots (fD a D) fun i => a - X i := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [fD, fk] using hz.1
  · simp only [fk]; rw [below_flip]; exact Nat.sub_le_sub_left hz.2.2 n
  · simp only [fk]; rw [upto_flip]; exact Nat.sub_le_sub_left hz.2.1 n

theorem core_flip (h : IsCore D X s) : IsCore (fD a D) (fun i => a - X i) (flip a n s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := FlatPiece.core_iff.1 h
  refine FlatPiece.core_iff.2 ⟨by simpa [flip] using h1, ?_, ?_, ?_, ?_⟩
  · rw [flip, List.pairwise_reverse, List.pairwise_map]
    exact h2.imp fun h => ⟨sub_lt_sub_left h.1 a, Nat.sub_le_sub_left h.2 n⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_flip.1 hw
    exact fk_mem (h3 z hz)
  · intro p hp
    rw [flip, List.head?_reverse, List.getLast?_map] at hp
    obtain ⟨q, hq, rfl⟩ := Option.mem_map.1 hp
    rw [below_flip_iff]
    exact (h5 q hq).imp (fun h => by simp [fk, h]) id
  · intro p hp
    rw [flip, List.getLast?_reverse, List.head?_map] at hp
    obtain ⟨q, hq, rfl⟩ := Option.mem_map.1 hp
    rw [above_flip_iff]
    exact (h4 q hq).imp (fun h => by simp [fk, h]) id

theorem core_le (h : IsCore D X s) {z : Knot} (hz : z ∈ s) : z.2 ≤ n :=
  ((FlatPiece.core_iff.1 h).2.2.1 z hz).2.2.trans (FreeCuts.upto_le X _)

theorem loss_flip (h : ∀ z ∈ s, z.2 ≤ n) : loss (fun t => f (a - t)) n (flip a n s) = loss f n s := by
  rw [loss_pairs, loss_pairs, flip, pairs_flip]
  refine pairs_congr s fun p hp q hq => ?_
  have h1 := h p hp
  have h2 := h q hq
  simp only [binLoss, FreeCuts.height, fk, intervalIntegral.integral_comp_sub_left, sub_sub_cancel,
    Nat.cast_sub h1, Nat.cast_sub h2]
  ring

theorem inside_flip (I : Set ℝ) (h : ∀ z ∈ s, z.2 ≤ n) : inside (fD a I) (flip a n s) = inside I s := by
  classical
  have : (inside (fD a I) (flip a n s) : ℝ) = inside I s := by
    rw [inside_pairs, inside_pairs, flip, pairs_flip]
    refine pairs_congr s fun p hp q hq => ?_
    have h1 := h p hp
    have h2 := h q hq
    have e : (n - q.2 < n - p.2) ↔ p.2 < q.2 := by omega
    simp only [fk, fD, mem_ofPred_eq, sub_sub_cancel, e, and_comm (a := q.1 ∈ I)]
  exact_mod_cast this

theorem cells_flip (h0 : s ≠ []) (h : ∀ z ∈ s, z.2 ≤ n) :
    (cells n (flip a n s)).length = (cells n s).length := by
  have : ((cells n (flip a n s)).length : ℝ) = (cells n s).length := by
    rw [cells_pairs n (by simpa [flip] using h0), cells_pairs n h0]
    have e : ∀ F : Knot → Knot → ℝ, (∀ p q : Knot, F p q = occ p q) →
        pairs occ ((0, 0) :: (flip a n s ++ [(0, n)])) =
          pairs occ ((((0, 0) : Knot) :: (s ++ [(0, n)])).map (fk a n)).reverse := by
      intro _ _
      simp only [flip, List.map_cons, List.map_append, List.map_nil, List.reverse_cons,
        List.reverse_append, List.reverse_nil, List.nil_append, List.singleton_append, fk]
      -- `occ` only sees the counts
      have key : ∀ (l : List Knot) (x y : ℝ), pairs occ ((x, 0) :: (l ++ [(y, n)])) =
          pairs occ ((0, 0) :: (l ++ [(0, n)])) := by
        intro l x y
        have k2 : ∀ (l : List Knot) (p : Knot), pairs occ (p :: (l ++ [(y, n)])) =
            pairs occ (p :: (l ++ [(0, n)])) := by
          intro l
          induction l with
          | nil => intro p; simp [pairs, occ]
          | cons b l ih => intro p; simp only [List.cons_append, pairs, ih]
        cases l with
        | nil => simp [pairs, occ]
        | cons b l => simp only [List.cons_append, pairs, k2 l b]; simp [occ]
      have := key (s.map fun z => ((a - z.1, n - z.2) : Knot)).reverse (a - 0) (a - 0)
      simp only [List.cons_append, Nat.sub_self, Nat.sub_zero] at this ⊢
      exact this.symm
    rw [e occ fun _ _ => rfl, pairs_flip]
    refine pairs_congr _ fun p hp q hq => ?_
    have hle : ∀ z ∈ ((0, 0) : Knot) :: (s ++ [((0, n) : Knot)]), z.2 ≤ n := by
      intro z hz
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hz | rfl
      · exact Nat.zero_le _
      · exact h z hz
      · exact le_rfl
    have h1 := hle p hp
    have h2 := hle q hq
    have e : (n - q.2 < n - p.2) ↔ p.2 < q.2 := by omega
    simp only [occ, fk, e]
  exact_mod_cast this

theorem flip_flip (h : ∀ z ∈ s, z.2 ≤ n) : flip a n (flip a n s) = s := by
  rw [flip, flip, List.map_reverse, List.reverse_reverse, List.map_map]
  refine (List.map_congr_left fun z hz => ?_).trans (List.map_id s)
  have := h z hz
  simp only [Function.comp, fk, id]
  exact Prod.ext (by simp) (by simp only; omega)

theorem best_flip (h : IsBest f D X s) :
    IsBest (fun t => f (a - t)) (fD a D) (fun i => a - X i) (flip a n s) := by
  refine ⟨core_flip h.1, fun s' hs' => ?_⟩
  have h1 := core_flip (a := a) hs'
  simp only [fD, mem_ofPred_eq, sub_sub_cancel, Set.ofPred_mem_eq] at h1
  have h2 := h.2 _ h1
  have h3 := loss_flip (f := fun t => f (a - t)) (a := a) (n := n) fun z hz => core_le hs' hz
  simp only [sub_sub_cancel] at h3
  rw [h3] at h2
  rwa [loss_flip fun z hz => core_le h.1 hz]

/-- The numbers of bins of the best histograms. -/
theorem lengths (hf : Density f) (hD : IsClosed D) (hn : 0 < n) :
    List.length '' best f D X = {k | ∃ s, IsBest f D X s ∧ (cells n s).length = k} := by
  ext k
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨s, h1, rfl⟩ := Gap.exists_core hf hD hn hc
    exact ⟨s, h1, rfl⟩
  · rintro ⟨s, h1, rfl⟩
    exact ⟨_, h1.mem_best hf, rfl⟩

theorem density_flip (hf : Density f) (a : ℝ) : Density fun t => f (a - t) :=
  ⟨hf.meas.comp (measurable_const.sub measurable_id), fun t => hf.nonneg _,
    hf.integrable.comp_sub_left a, by rw [integral_sub_left_eq_self]; exact hf.total⟩

theorem domain_flip (hD : IsDomain f D) (a : ℝ) : IsDomain (fun t => f (a - t)) (fD a D) := by
  refine ⟨hD.closed.preimage (by fun_prop), ⟨fun x hx y hy z hz => ?_⟩, fun x hx => hD.support _ hx⟩
  exact hD.interval.out hy hx ⟨by linarith [hz.2], by linarith [hz.1]⟩

theorem closed_flip (hD : IsClosed D) : IsClosed (fD a D) := hD.preimage (by fun_prop)

theorem lengths_flip (hf : Density f) (hD : IsClosed D) (hn : 0 < n) (a : ℝ) :
    List.length '' best (fun t => f (a - t)) (fD a D) (fun i => a - X i) =
      List.length '' best f D X := by
  have key {f : ℝ → ℝ} {D : Set ℝ} {X : Fin n → ℝ} (hf : Density f) (hD : IsClosed D) :
      List.length '' best f D X ⊆
        List.length '' best (fun t => f (a - t)) (fD a D) (fun i => a - X i) := by
    rw [lengths hf hD hn, lengths (D := fD a D) (density_flip hf a) (closed_flip hD) hn]
    rintro _ ⟨s, h, rfl⟩
    exact ⟨_, best_flip h, cells_flip (FlatPiece.core_iff.1 h.1).1 fun z hz => core_le h.1 hz⟩
  refine subset_antisymm ?_ (key hf hD)
  have h := key (X := fun i => a - X i) (density_flip hf a) (closed_flip (a := a) hD)
  simpa only [fD, mem_ofPred_eq, sub_sub_cancel, Set.ofPred_mem_eq] using h

/-! ### The laws -/

theorem law_flip (f : ℝ → ℝ) (a : ℝ) : MeasurePreserving (fun x => a - x) (law f)
    (law fun t => f (a - t)) := by
  have hm : Measurable fun x : ℝ => a - x := by fun_prop
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, law, law, withDensity_apply _ (hm hS), withDensity_apply _ hS]
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) a).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subLeft a).measurableEmbedding (fun t => ENNReal.ofReal (f (a - t))) S
  simpa only [sub_sub_cancel] using h

theorem samples_flip (hf : Density f) (n : ℕ) (a : ℝ) :
    MeasurePreserving (fun (X : Fin n → ℝ) i => a - X i) (samples f n)
      (samples (fun t => f (a - t)) n) := by
  have := hf.prob
  have := (density_flip hf a).prob
  exact measurePreserving_pi _ _ fun _ => law_flip f a

theorem poisson_flip (hf : Density f) (n : ℕ) (a : ℝ) :
    MeasurePreserving (mapBatch fun x => a - x) (poissonSample (law f) n)
      (poissonSample (law fun t => f (a - t)) n) := by
  have := hf.prob
  have hm : Measurable fun x : ℝ => a - x := by fun_prop
  refine ⟨OracleCount.CLT.measurable_mapBatch hm, ?_⟩
  rw [OracleCount.CLT.mapBatch_law (law f) hm, (law_flip f a).map_eq]

/-- **The reflection of an arm.** -/
theorem small_flip (hf : Density f) (hD : IsDomain f D) (a : ℝ) {δ : ℝ} {ext : Set ℕ → ℕ}
    (h : SmallArm (fun t => f (a - t)) (fD a D)
      (fun _ X => ext (List.length '' best (fun t => f (a - t)) (fD a D) X)) (fD a I) δ) :
    SmallArm f D (fun _ X => ext (List.length '' best f D X)) I δ := by
  obtain ⟨O, hO, hO1, hY⟩ := h
  have hm : Measurable fun x : ℝ => a - x := by fun_prop
  refine ⟨fD a O, hm hO, ?_, ?_⟩
  · rw [← (law_flip f a).measureReal_preimage hO.nullMeasurableSet] at hO1; exact hO1
  filter_upwards [hY, eventually_gt_atTop 0] with n ⟨Y, y1, y2, y3, E, e1, e2, e3⟩ hn
  have hp := poisson_flip hf n a
  have hs := samples_flip hf n a
  refine ⟨Y ∘ mapBatch fun x => a - x, ?_, y2.comp_measurePreserving hp, ?_,
    E ∘ fun X i => a - X i, e1.comp_measurePreserving hs, ?_, ?_⟩
  · refine y1.comp (measurable_iff_comap_le.2 ?_)
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 ?_
    let _ : MeasurableSpace Batch := countField (fD a O)
    refine Measurable.of_eval fun S => ?_
    exact countIn_field (hm S.2.1) fun x hx => S.2.2 hx
  · rw [show Var[Y ∘ mapBatch (fun x => a - x); poissonSample (law f) n] =
      Var[Y; (poissonSample (law f) n).map (mapBatch fun x => a - x)] from
        (variance_map (by rw [hp.map_eq]; exact y2.aemeasurable) hp.measurable.aemeasurable).symm,
      hp.map_eq]
    exact y3
  · refine (le_of_eq ?_).trans e2
    have he : AEStronglyMeasurable (fun X => E X ^ 2) (samples (fun t => f (a - t)) n) := e1.aestronglyMeasurable.pow 2
    rw [← hs.map_eq] at he ⊢
    exact (integral_map hs.measurable.aemeasurable he).symm
  · filter_upwards [hs.quasiMeasurePreserving.ae e3] with X hX s hbest hlen
    have hle : ∀ z ∈ s, z.2 ≤ n := fun z hz => core_le hbest.1 hz
    have h1 := hX _ (best_flip hbest) (by
      rw [cells_flip (FlatPiece.core_iff.1 hbest.1).1 hle, hlen]
      simp only [lengths_flip hf hD.closed hn a])
    rw [inside_flip I hle] at h1
    exact h1

end TameBins.Edge.Move

namespace TameBins.Edge
open Rest (End SmallArm)
open Move

/-- **Reflection and translation.** -/
theorem armMove : ArmMove := by
  intro f D e J δ hf hD
  have h2 (z : ℝ) : ∀ t : ℝ, z - (0 - t) = z + t := fun t => by ring
  cases e with
  | top =>
    refine ⟨hf, hD, fun h => h, fun h => h⟩
  | bot =>
    simp only [Zone.pt, Zone.arm, End.arm, kind, Kind.arm]
    have e1 : ∀ t : ℝ, 0 - t = -t := fun t => by ring
    have e2 : fD 0 (Iic (-(2:ℝ) ^ J)) = Ici (2 ^ J) := by
      ext t; simp [fD]
    have g1 := density_flip hf 0
    have g2 := domain_flip hD 0
    have g3 := fun ext h => small_flip (I := Iic (-(2:ℝ) ^ J)) (δ := δ) (ext := ext) hf hD 0 h
    rw [e2] at g3
    simp only [fD, e1] at g1 g2 g3
    exact ⟨g1, g2, g3 sInf, g3 sSup⟩
  | left z =>
    simp only [Zone.pt, Zone.arm, End.arm, kind, Kind.arm]
    have e2 : fD z (Icc (z - (2:ℝ) ^ J) z) = Icc 0 (2 ^ J) := by
      ext t; simp only [fD, mem_ofPred_eq, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    have g3 := fun ext h => small_flip (I := Icc (z - (2:ℝ) ^ J) z) (δ := δ) (ext := ext) hf hD z h
    rw [e2] at g3
    exact ⟨density_flip hf z, domain_flip hD z, g3 sInf, g3 sSup⟩
  | right z =>
    simp only [Zone.pt, Zone.arm, End.arm, kind, Kind.arm]
    have e2 : fD 0 (fD z (Icc z (z + (2:ℝ) ^ J))) = Icc 0 (2 ^ J) := by
      ext t; simp only [fD, mem_ofPred_eq, mem_Icc, h2]; constructor <;> rintro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    have f1 := density_flip hf z
    have d1 := domain_flip hD z
    have g1 := density_flip f1 0
    have g2 := domain_flip d1 0
    have g3 := fun ext h => small_flip (I := Icc z (z + (2:ℝ) ^ J)) (δ := δ) (ext := ext) hf hD z
      (small_flip f1 d1 0 h)
    rw [e2] at g3
    simp only [fD, mem_ofPred_eq, h2] at g1 g2 g3
    exact ⟨g1, g2, g3 sInf, g3 sSup⟩

end TameBins.Edge

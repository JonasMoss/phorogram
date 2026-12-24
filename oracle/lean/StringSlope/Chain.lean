module

public import StringSlope.Rare
public import TautString.Tube
import Mathlib.Tactic

/-! # From a chain of faces to a run

`Chain`: the points τ 0 < … < τ K are observations, a wall h = (rank + e)/n has slope c j between
τ j and τ (j+1) and is on one side of this segment, and s·c increases. `Chain.runIn`: then the gaps
of the sample contain a run of length K. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open TautString

variable {n K : ℕ} {X : Fin n → ℝ} {u v s e : ℝ} {h : ℝ → ℝ} {τ c : ℕ → ℝ}

theorem labels_sorted (p q : ℕ) : (labels n p q).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

theorem labels_append {p r q : ℕ} (h1 : p ≤ r) (h2 : r ≤ q) :
    labels n p r ++ labels n r q = labels n p q := by
  refine List.Perm.eq_of_pairwise' (r := (· < ·)) ?_ (labels_sorted p q) ?_
  · refine List.pairwise_append.mpr ⟨labels_sorted _ _, labels_sorted _ _, fun a ha b hb => ?_⟩
    rw [mem_labels] at ha hb
    exact Fin.lt_def.mpr (by omega)
  · refine (List.perm_ext_iff_of_nodup ?_ (labels_nodup _ _ _)).mpr fun a => ?_
    · refine List.nodup_append.mpr ⟨labels_nodup _ _ _, labels_nodup _ _ _, fun a ha b hb => ?_⟩
      rw [mem_labels] at ha hb
      rintro rfl; omega
    · simp only [List.mem_append, mem_labels]; omega

theorem labels_one {q : ℕ} (hq : q + 1 < n) : labels n q (q+1) = [⟨q+1, hq⟩] := by
  refine List.Perm.eq_of_pairwise' (r := (· < ·)) (labels_sorted _ _) (List.pairwise_singleton _ _) ?_
  refine (List.perm_ext_iff_of_nodup (labels_nodup _ _ _) (List.nodup_singleton _)).mpr fun a => ?_
  simp only [mem_labels, List.mem_singleton, Fin.ext_iff]; omega

theorem labels_self (q : ℕ) : labels n q q = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
  rw [mem_labels] at ha; omega

theorem labels_step {p i : ℕ} (h : p + (i+1) < n) :
    labels n p (p+(i+1)) = labels n p (p+i) ++ [⟨p+(i+1), h⟩] := by
  rw [← labels_append (show p ≤ p+i by omega) (show p+i ≤ p+(i+1) by omega)]
  congr 1
  exact labels_one (q := p+i) h

theorem labels_length {p q : ℕ} (h : p ≤ q) (hq : q < n) : (labels n p q).length = q - p := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  induction i with
  | zero => simp [labels_self]
  | succ i ih => rw [labels_step hq, List.length_append, ih (by omega) (by omega)]; simp

theorem wt_labels (y : Fin n → ℝ) (s : ℝ) {p q : ℕ} (h : p ≤ q) (hq : q < n) :
    wt (fun r => s * gaps y r) (labels n p q) = s * (y ⟨q, hq⟩ - y ⟨p, by omega⟩) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  induction i with
  | zero => simp [labels_self, wt]
  | succ i ih =>
    rw [labels_step hq, wt_append, ih (by omega) (by omega)]
    simp only [wt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gaps]
    rw [dite_eq_right (by omega)]
    simp only [show p + (i+1) - 1 = p + i by omega]
    ring

theorem labels_take {p q i : ℕ} (h : p ≤ q) (hq : q < n) (hi : i ≤ q - p) :
    (labels n p q).take i = labels n p (p+i) := by
  rw [← labels_append (show p ≤ p+i by omega) (show p+i ≤ q by omega)]
  exact List.take_left' (by rw [labels_length (by omega) (by omega)]; omega)

theorem flatten_labels {a : ℕ → ℕ} : ∀ K, (∀ j < K, a j ≤ a (j+1)) →
    (List.ofFn fun j : Fin K => labels n (a j) (a (j+1))).flatten = labels n (a 0) (a K) ∧
      a 0 ≤ a K
  | 0, _ => by simp [labels_self]
  | K+1, h => by
    obtain ⟨h1, h2⟩ := flatten_labels K fun j hj => h j (by omega)
    refine ⟨?_, h2.trans (h K (by omega))⟩
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [h1, labels_append h2 (h K (by omega))]

/-- K consecutive faces of a convex minorant (s = 1) or a concave majorant (s = -1). -/
structure Chain (X : Fin n → ℝ) (s e : ℝ) (h : ℝ → ℝ) (K : ℕ) (τ c : ℕ → ℝ) : Prop where
  sign : s = 1 ∨ s = -1
  rank : ∀ x, (∃ i, X i = x) → h x = (((Finset.univ.filter fun j => X j < x).card : ℝ) + e) / n
  obs : ∀ j ≤ K, ∃ i, X i = τ j
  lt : ∀ j < K, τ j < τ (j+1)
  face : ∀ j < K, h (τ (j+1)) - h (τ j) = c j * (τ (j+1) - τ j)
  side : ∀ j < K, ∀ x ∈ Icc (τ j) (τ (j+1)), 0 ≤ s * (h x - h (τ j) - c j * (x - τ j))
  pos : ∀ j < K, 0 < c j
  mono : ∀ i < K, ∀ j < i, s * c j < s * c i

theorem Chain.runIn (H : Chain X s e h K τ c) (hX : Function.Injective X)
    (hu : ∀ j ≤ K, τ j ∈ Icc u v) : RunIn s K u v X := by
  classical
  set σ := Tuple.sort X
  set y := X ∘ σ
  have hy : StrictMono y := (Tuple.monotone_sort X).strictMono_of_injective (hX.comp σ.injective)
  obtain ⟨i0, hi0⟩ := H.obs 0 (Nat.zero_le _)
  have hn : 0 < n := i0.pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hrank (l : Fin n) : h (y l) = (l.val + e)/n := by
    rw [H.rank (y l) ⟨σ l, rfl⟩]
    congr 3
    have : (Finset.univ.filter fun j => X j < y l) = (Finset.Iio l).map σ.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_Iio,
        Equiv.coe_toEmbedding]
      constructor
      · intro h1
        refine ⟨σ.symm j, ?_, by simp⟩
        rw [← hy.lt_iff_lt]; simpa [y] using h1
      · rintro ⟨i, hi, rfl⟩; exact hy hi
    rw [this, Finset.card_map, Fin.card_Iio]
  -- the ranks of the knots
  have hex (j : ℕ) : ∃ a : Fin n, j ≤ K → y a = τ j := by
    by_cases hj : j ≤ K
    · obtain ⟨i, hi⟩ := H.obs j hj
      exact ⟨σ.symm i, fun _ => by simp [y, hi]⟩
    · exact ⟨i0, fun h => absurd h hj⟩
  choose a ha using hex
  have hstep (j) (hj : j < K) : (a j).val < (a (j+1)).val := by
    rw [← Fin.lt_def, ← hy.lt_iff_lt, ha j hj.le, ha (j+1) hj]; exact H.lt j hj
  have hslope (j) (hj : j < K) : (((a (j+1)).val:ℝ) - (a j).val) / n = c j * (τ (j+1) - τ j) := by
    rw [← H.face j hj, ← ha j hj.le, ← ha (j+1) hj, hrank, hrank]; ring
  -- the observations in [u,v]
  let I := Finset.univ.filter fun l => y l ∈ Icc u v
  have hne : I.Nonempty := ⟨a 0, by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; rw [ha 0 (Nat.zero_le _)]; exact hu 0 (Nat.zero_le _)⟩
  set p := I.min' hne
  set q := I.max' hne
  have hp : y p ∈ Icc u v := (Finset.mem_filter.mp (I.min'_mem hne)).2
  have hq : y q ∈ Icc u v := (Finset.mem_filter.mp (I.max'_mem hne)).2
  have hpq (l : Fin n) : y l ∈ Icc u v ↔ p.val ≤ l.val ∧ l.val ≤ q.val := by
    constructor
    · intro hl
      have : l ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
      exact ⟨I.min'_le l this, I.le_max' l this⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hp.1.trans (hy.monotone h1), (hy.monotone (show l ≤ q from h2)).trans hq.2⟩
  have hap (j) (hj : j ≤ K) := (hpq (a j)).mp (by rw [ha j hj]; exact hu j hj)
  obtain ⟨hf1, hf2⟩ := flatten_labels (n := n) (a := fun j => (a j).val) K fun j hj => (hstep j hj).le
  have hc : Cut.all (labels n p (a 0), (fun j : Fin K => labels n (a j) (a (j+1))),
      labels n (a K) q) = labels n p q := by
    simp only [Cut.all]
    rw [hf1, labels_append (hap 0 (Nat.zero_le _)).1 hf2,
      labels_append ((hap 0 (Nat.zero_le _)).1.trans hf2) (hap K le_rfl).2]
  have hmean (j) (hj : j < K) : mean (fun r => s * gaps y r) (labels n (a j) (a (j+1))) =
      s / (n * c j) := by
    have h1 := hstep j hj
    have h2 : (0:ℝ) < (a (j+1)).val - (a j).val := by
      rw [sub_pos]; exact_mod_cast h1
    rw [mean, wt_labels y s h1.le (a (j+1)).2, labels_length h1.le (a (j+1)).2, Nat.cast_sub h1.le]
    have h3 := hslope j hj
    have h4 := H.pos j hj
    have e1 : y ⟨(a (j+1)).val, (a (j+1)).2⟩ = τ (j+1) := ha (j+1) hj
    have e2 : y ⟨(a j).val, (a j).2⟩ = τ j := ha j hj.le
    rw [e1, e2]
    field_simp at h3 ⊢
    linear_combination -s*h3
  refine ⟨σ, p, q, I.min'_le _ (I.max'_mem hne), ⟨hy, hpq⟩, _, ⟨⟨by rw [hc], fun j => ⟨?_, ?_⟩⟩, ?_⟩, hc⟩
  · have h1 := hstep j j.2
    dsimp only
    rw [ne_eq, ← List.length_eq_zero_iff, labels_length h1.le (a (j+1)).2]; omega
  · intro i hi
    have h1 := hstep j j.2
    dsimp only at hi ⊢
    rw [labels_length h1.le (a (j+1)).2] at hi
    rw [labels_take h1.le (a (j+1)).2 hi, wt_labels y s (by omega) (by omega), hmean j j.2]
    have hm1 : y (a j) ≤ y ⟨(a j).val+i, by omega⟩ := hy.monotone (Fin.le_def.mpr (by simp))
    have hm2 : y ⟨(a j).val+i, by omega⟩ ≤ y (a (j+1)) :=
      hy.monotone (Fin.le_def.mpr (by simp only; omega))
    have h2 := H.side j j.2 (y ⟨(a j).val+i, by omega⟩) (by
      rw [← ha j j.2.le, ← ha (j+1) j.2]; exact ⟨hm1, hm2⟩)
    rw [← ha j j.2.le, hrank, hrank] at h2
    have h4 := H.pos j j.2
    have e2 : y ⟨(a j).val, by omega⟩ = y (a j) := rfl
    rw [e2]
    push_cast at h2
    have e3 : s * (((a j).val + i + e)/n - ((a j).val + e)/n -
        c j * (y ⟨(a j).val+i, by omega⟩ - y (a j))) =
        s * i / n - c j * (s * (y ⟨(a j).val+i, by omega⟩ - y (a j))) := by ring
    rw [e3] at h2
    have e4 : (i:ℝ) * (s / (n * c j)) = (s * i / n) / c j := by field_simp
    rw [e4, le_div_iff₀ h4]; linarith
  · intro i j hij
    dsimp only
    rw [hmean i i.2, hmean j j.2]
    have h1 := H.mono j j.2 i hij
    have h2 := H.pos i i.2
    have h3 := H.pos j j.2
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### The walls -/

theorem loCdf_rank (X : Fin n → ℝ) (x : ℝ) :
    loCdf X x = (((Finset.univ.filter fun j => X j < x).card : ℝ) + 0)/n := by
  rw [loCdf, add_zero, Finset.card_filter]; push_cast; rfl

theorem upCdf_rank (hX : Function.Injective X) {x : ℝ} (hx : ∃ i, X i = x) :
    upCdf X x = (((Finset.univ.filter fun j => X j < x).card : ℝ) + 1)/n := by
  classical
  obtain ⟨i, rfl⟩ := hx
  have h1 : (Finset.univ.filter fun j => X j ≤ X i) =
      insert i (Finset.univ.filter fun j => X j < X i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_lt_or_eq]
    rw [hX.eq_iff, or_comm]
  have h2 : upCdf X (X i) = ((Finset.univ.filter fun j => X j ≤ X i).card : ℝ)/n := by
    rw [upCdf, Finset.card_filter]; push_cast; rfl
  rw [h2, h1, Finset.card_insert_of_notMem (by simp)]; push_cast; rfl

theorem obs_of_lt {x : ℝ} (h : loCdf X x < upCdf X x) : ∃ i, X i = x := by
  by_contra! hne
  refine h.ne ?_
  unfold loCdf upCdf
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hne i
  split_ifs <;> grind

end OracleCount.StringSlope

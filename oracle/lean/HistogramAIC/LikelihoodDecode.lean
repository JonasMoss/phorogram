module
public import HistogramAIC.LikelihoodPoissonGrid
import Mathlib.Tactic

/-! Recover the local sample and histogram paths from a block count process.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.PoissonGrid

variable {n j K : ℕ} {X : Sample n} {i : Fin (j+1)} {l r : ℝ}

/-- Pad with 2, outside every physical block. -/
def pad (i : Fin (j+1)) (X : Sample n) (k : Fin n) :=
  if X k ∈ Ioc (start i) (stop i) then X k else 2

def probe (z : ℝ → ℕ) (k : ℕ) (q : ℚ) : ℝ :=
  if (q:ℝ) < 2 ∧ z q ≤ k then q else 0

def decode (n : ℕ) (z : ℝ → ℕ) (k : Fin n) := ⨆ q, probe z k.val q

theorem decode_meas (n : ℕ) : Measurable (decode n) := by
  refine Measurable.of_eval fun k => Measurable.iSup fun q => ?_
  exact Measurable.ite ((MeasurableSet.const _).inter
    (measurableSet_le (measurable_pi_apply (q:ℝ)) measurable_const))
    measurable_const measurable_const

theorem record_rank (i : Fin (j+1)) (X : Sample n) (k : Fin n) {t : ℝ} (ht : t < 2) :
    record i (draw n X) t ≤ k.val ↔ t < pad i X (Tuple.sort (pad i X) k) := by
  classical
  let f := pad i X
  let σ := Tuple.sort f
  have hm : Monotone (f ∘ σ) := Tuple.monotone_sort f
  let s := Finset.univ.filter fun a => f (σ a) ≤ t
  have he : record i (draw n X) t = s.card := by
    change (∑ a, if X a ∈ cell i t then (1:ℕ) else 0) = _
    rw [← Equiv.sum_comp σ]
    have h (a : Fin n) : X (σ a) ∈ cell i t ↔ f (σ a) ≤ t := by
      simp only [cell,mem_Ioc,le_min_iff,f,pad]
      split <;> grind
    simp only [h,Finset.sum_boole,Nat.cast_id,s]
  rw [he]
  constructor
  · intro hc
    by_contra! hl
    have h : Finset.Iic k ⊆ s := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hm (Finset.mem_Iic.mp ha)).trans hl⟩
    have := Finset.card_le_card h
    rw [Fin.card_Iic] at this
    omega
  · intro h
    have hs : s ⊆ Finset.Iio k := by
      intro a ha
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hk =>
        h.not_ge ((hm hk).trans (Finset.mem_filter.mp ha).2))
    exact (Finset.card_le_card hs).trans_eq (Fin.card_Iio k)

theorem decode_record (i : Fin (j+1)) (X : Sample n) :
    decode n (record i (draw n X)) = pad i X ∘ Tuple.sort (pad i X) := by
  funext k
  let y := pad i X (Tuple.sort (pad i X) k)
  have hy : 0 ≤ y ∧ y ≤ 2 := by
    unfold y pad
    split
    · rename_i h
      exact ⟨(equal_blocks j).1.lo i |>.trans h.1.le,
        (h.2.trans ((equal_blocks j).1.hi i)).trans (by norm_num)⟩
    norm_num
  let f := probe (record i (draw n X)) k.val
  have hb (q : ℚ) : f q ≤ y := by
    unfold f probe
    split
    · rename_i h
      exact ((record_rank i X k h.1).mp h.2).le
    exact hy.1
  change iSup f = y
  refine le_antisymm (ciSup_le hb) (le_of_not_gt fun h => ?_)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  have ht := hq'.trans_le hy.2
  have he : f q = q := ite_eq_left ⟨ht,(record_rank i X k ht).mpr hq'⟩
  exact hq.not_ge (he ▸ le_ciSup (f:=f) ⟨y,forall_mem_range.mpr hb⟩ q)

/-- A permutation matches all observations inside the block. -/
def Match (i : Fin (j+1)) (X Y : Sample n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ k,
    X k ∈ Ioc (start i) (stop i) ∨ Y (σ k) ∈ Ioc (start i) (stop i) → X k = Y (σ k)

variable {Y : Sample n}

theorem Match.symm (h : Match i X Y) : Match i Y X := by
  obtain ⟨σ,h⟩ := h
  refine ⟨σ.symm,fun k hk => ?_⟩
  have he := h (σ.symm k)
  rw [σ.apply_symm_apply] at he
  exact (he hk.symm).symm

theorem decode_match (i : Fin (j+1)) (X : Sample n) :
    Match i (decode n (record i (draw n X))) X := by
  rw [decode_record]
  refine ⟨Tuple.sort (pad i X),fun k => ?_⟩
  simp only [Function.comp_apply,pad]
  split
  · simp
  · rename_i h
    have := (equal_blocks j).1.hi i
    simp only [mem_Ioc] at *
    grind

theorem Match.count (h : Match i X Y) (hl : start i ≤ l) (hr : r ≤ stop i) :
    binCount X l r = binCount Y l r := by
  obtain ⟨σ,h⟩ := h
  unfold binCount
  rw [← Equiv.sum_comp σ (fun k => if Y k ∈ Ioc l r then (1:ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro k _
  have he := h k
  simp only [mem_Ioc] at *
  split_ifs <;> grind

theorem Match.gain_eq (h : Match i X Y) (hl : start i ≤ l) (hr : r ≤ stop i)
    (hlt : l < r) : gain X l r = gain Y l r := by
  have hc := h.count hl hr
  obtain ⟨σ,h⟩ := h
  let f (Z : Sample n) (k : Fin n) (x : ℝ) := if Z k ≤ x then log (density (Z k)) else 0
  have hs : (∑ k, f X k r) - (∑ k, f X k l) = (∑ k, f Y k r) - (∑ k, f Y k l) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
      ← Equiv.sum_comp σ (fun k => f Y k r - f Y k l)]
    apply Finset.sum_congr rfl
    intro k _
    have he := h k
    simp only [mem_Ioc] at he
    unfold f
    split_ifs <;> grind
  unfold f at hs
  unfold gain Trade.val Trade.trial Trade.ht offset
  rw [hc]
  split <;> linarith

theorem Match.path (h : Match i X Y) (hl : start i ≤ l) (hr : r ≤ stop i)
    {k : ℕ} {s : ℝ} (p : Seg X (cap X K) (gain X) l r k s) :
    Seg Y (cap Y K) (gain Y) l r k s := by
  have obs {x : ℝ} (hx : start i < x) (hx' : x ≤ stop i) (a : ∃ k, X k = x) :
      ∃ k, Y k = x := by
    obtain ⟨k,rfl⟩ := a
    obtain ⟨σ,h⟩ := h
    exact ⟨σ k,(h k (.inl ⟨hx,hx'⟩)).symm⟩
  have bin {a b : ℝ} (ha : start i ≤ a) (hb : b ≤ stop i) (e : Bin X a b) :
      Bin Y a b := by
    obtain ⟨k,hk⟩ := e.occ
    obtain ⟨u,hu⟩ := obs (ha.trans_lt hk.1) (hk.2.trans hb) ⟨k,rfl⟩
    exact ⟨e.width,u,hu.symm ▸ hk⟩
  induction p with
  | single e c =>
    rw [h.gain_eq hl hr e.lt]
    exact .single (bin hl hr e) (by unfold cap; rw [← h.count hl hr]; exact c)
  | cons e c a tail ih =>
    have hu := tail.lt.le.trans hr
    have ht := hl.trans_lt e.lt
    rw [h.gain_eq hl hu e.lt]
    exact .cons (bin hl hu e) (by unfold cap; rw [← h.count hl hu]; exact c)
      (obs ht hu a) (ih ht.le hr)

theorem Match.paths (h : Match i X Y) (K : ℕ) :
    (menu X K start stop).paths i = (menu Y K start stop).paths i := by
  have he : choices X K (gain X) (start i) (stop i) =
      choices Y K (gain Y) (start i) (stop i) := by
    ext v
    rw [mem_choices,mem_choices]
    exact exists_congr fun _ => and_congr_right fun _ =>
      ⟨h.path le_rfl le_rfl,h.symm.path le_rfl le_rfl⟩
  simp only [menu,he]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.PoissonGrid

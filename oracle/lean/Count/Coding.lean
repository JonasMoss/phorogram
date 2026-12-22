module

public import Count.Live
public import Count.Alphabet
public import Count.Rounding

/-! The active list is encoded after observing the path. Its decoded function
belongs to a fixed finite family at each scale and length. Arbitrary, possibly
overlapping words are clipped to keep the coefficient of each jump bounded.
Clipping does nothing to a selected word. -/

open Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

variable {R y : ℝ} {j k : ℕ} {u Z H v v' g g' : ℝ → ℝ}

def letterTest (g g' : ℝ → ℝ) (l : Letter R y j) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  if left l.depth l.index ≤ t ∧ t < right l.depth l.index then
    g (Z t - l.fine) - g' (Z t - l.coarse) else 0

def listed (g g' : ℝ → ℝ) (c : ListCode R y j k) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  max (-1) (min 1 (∑ i, letterTest g g' (c i) Z t))

theorem listed_abs (g g' : ℝ → ℝ) (c : ListCode R y j k) (Z : ℝ → ℝ) (t : ℝ) :
    |listed g g' c Z t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

def Encodes (R y : ℝ) (u Z H g g' : ℝ → ℝ) (j : ℕ) : Prop :=
  ∃ c : ListCode R y j (liveList u H j).card, EqOn (listed g g' c Z) H (Ico 0 1)

theorem encode_live (hu : HasEnergyOn u 0 1 1) (hb : ∀ t ∈ Ico (0:ℝ) 1, |H t| ≤ 1)
    (hrep : ∀ d i, Leaf u j d i →
      (∃ t ∈ Ico (left d i) (right d i), H t ≠ 0) →
      ∃ z w : ℤ, |decodeFine j z| ≤ R * (y+1) ∧ |decodeCoarse j w| ≤ R * (y+1) ∧
        ∀ t ∈ Ico (left d i) (right d i),
          H t = g (Z t - decodeFine j z) - g' (Z t - decodeCoarse j w)) :
    Encodes R y u Z H g g' j := by
  classical
  let S := liveList u H j
  have one (p : ↥S) : ∃ l : Letter R y j, ∀ t, letterTest g g' l Z t =
      if left p.val.1 p.val.2 ≤ t ∧ t < right p.val.1 p.val.2 then H t else 0 := by
    obtain ⟨hleaf, hit⟩ := (mem_liveList hu).mp p.property
    obtain ⟨z,w,hz,hw,heq⟩ := hrep _ _ hleaf hit
    obtain ⟨l, hd, hk, hf, hc⟩ := exists_letter (hleaf.depth hu).2.le hleaf.valid hz hw
    refine ⟨l, fun t => ?_⟩
    rw [letterTest, hd, hk, hf, hc]
    split
    · exact (heq t (by assumption)).symm
    · rfl
  choose f hf using one
  let e := Fintype.equivFinOfCardEq (α := ↥S) (Fintype.card_coe S)
  refine ⟨fun i => f (e.symm i), ?_⟩
  intro t ht
  have hsum : (∑ p : ↥S, letterTest g g' (f p) Z t) = H t := by
    by_cases hn : H t = 0
    · simp [hf, hn]
    obtain ⟨d, i, hd, hi⟩ := exists_leaf hu j ht
    let p : ↥S := ⟨⟨d,i⟩, (mem_liveList hu).mpr ⟨hd, t, hi, hn⟩⟩
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _), hf]
    · exact ite_eq_left hi
    intro q _ hne
    rw [hf]
    apply ite_eq_right
    intro hq
    have hne' : (q.val.1, q.val.2) ≠ (d,i) := by
      intro he
      apply hne
      apply Subtype.ext
      exact Sigma.ext (congrArg Prod.fst he) (heq_of_eq (congrArg Prod.snd he))
    rcases ((mem_liveList hu).mp q.property).1.disjoint hd hne' with hl | hr
    · exact hq.2.not_ge (hl.trans hi.1)
    · exact hi.2.not_ge (hr.trans hq.1)
  have he := Equiv.sum_comp e.symm (fun p => letterTest g g' (f p) Z t)
  have h := abs_le.mp (hb t ht)
  unfold listed
  rw [he.trans hsum, min_eq_right h.2, max_eq_right h.1]

private lemma unit_cell {d i : ℕ} (h : Leaf u j d i) {t : ℝ}
    (ht : t ∈ Ico (left d i) (right d i)) : t ∈ Icc (0:ℝ) 1 :=
  ⟨(left_nonneg _ _).trans ht.1, ht.2.le.trans (right_le h.valid)⟩

theorem encode_increment {B : ℝ} (hu : HasEnergyOn u 0 1 1)
    (hv : Rounded u (j+1) v) (hv' : Rounded u j v')
    (hy : 1 ≤ y) (hB : 1 ≤ B) (hR : B + 16 ≤ R)
    (hZ : ∀ t ∈ Icc (0:ℝ) 1, |Z t| ≤ 8*y)
    (heq : ∀ t, H t = g (Z t - v t) - g' (Z t - v' t))
    (hH : SupportedDiff Z u (width (j+1)) B H) :
    Encodes R y u Z H g g' (j+1) := by
  apply encode_live hu (fun t ht => (hH t (Ico_subset_Icc_self ht)).1)
  intro d i h hit
  obtain ⟨t, ht, hn⟩ := hit
  have ht' := unit_cell h ht
  obtain ⟨z,hz⟩ := hv.code h
  obtain ⟨e,l,hl,_,hlx,hrx⟩ := h.refines (Nat.le_succ j)
  obtain ⟨w,hw⟩ := hv'.code hl
  have hz' (s : ℝ) (hs : s ∈ Ico (left d i) (right d i)) :
      v s = decodeFine (j+1) z := by
    rw [hz s hs, decodeFine, width, mul_div_assoc]
  have hw' (s : ℝ) (hs : s ∈ Ico (left d i) (right d i)) :
      v' s = decodeCoarse (j+1) w := by
    rw [hw s ⟨hlx.trans hs.1, hs.2.trans_le hrx⟩, width_succ, decodeCoarse, width]
    ring
  have h1 (m : ℕ) : width m ≤ 1 :=
    (width_anti.antitone (Nat.zero_le m)).trans_eq (by simp [width])
  have hu' : |u t| ≤ 8*y + B := by
    have hh := (hH t ht').2 hn
    have hbh := hh.trans (mul_le_of_le_one_right (by linarith) (h1 (j+1)))
    rw [abs_sub_le_iff] at hbh
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (hZ t ht')).1, (abs_le.mp (hZ t ht')).2])
  have bound (p : ℝ) (hp : |u t - p| ≤ 1) : |p| ≤ R * (y+1) := by
    have hbig : 8*y+B+1 ≤ R*(y+1) := by nlinarith
    have hab := abs_sub_le p (u t) 0
    rw [sub_zero, sub_zero, abs_sub_comm p] at hab
    linarith
  refine ⟨z,w, ?_, ?_, ?_⟩
  · rw [← hz' t ht]
    exact bound _ ((hv.approx t ht').trans (h1 _))
  · rw [← hw' t ht]
    exact bound _ ((hv'.approx t ht').trans (h1 _))
  · intro s hs
    rw [heq, hz' s hs, hw' s hs]

theorem encode_base (hu : HasEnergyOn u 0 1 1) (hv : Rounded u 0 v)
    (hy : 1 ≤ y) (hR : 16 ≤ R) (hv0 : ∀ t ∈ Icc (0:ℝ) 1, |v t| ≤ 16*y)
    (hg : ∀ z, |g z| ≤ 1) :
    Encodes R y u Z (fun t => g (Z t - v t)) g (fun _ => 0) 0 := by
  apply encode_live hu fun _ _ => hg _
  intro d i h hit
  obtain ⟨t, ht, _⟩ := hit
  obtain ⟨z,hz⟩ := hv.code h
  have hz' (s : ℝ) (hs : s ∈ Ico (left d i) (right d i)) :
      v s = decodeFine 0 z := by
    rw [hz s hs, decodeFine, width, mul_div_assoc]
  refine ⟨z,0,?_,?_,?_⟩
  · rw [← hz' t ht]
    exact (hv0 t (unit_cell h ht)).trans (by nlinarith)
  · simp only [decodeCoarse, Int.cast_zero, zero_mul, abs_zero]
    exact mul_nonneg (by linarith) (by linarith)
  · intro s hs
    rw [hz' s hs, sub_zero]

end OracleCount

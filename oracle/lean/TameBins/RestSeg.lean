module

public import TameBins.RestInside
public import TameBins.GapCuts
public import TameBins.LinksBasic
public import TameBins.NormalPieces

/-!
# The number of bins between two shared knots

Let `a < b` be two knots with left counts of a best histogram with the least count. Then its number of
bins between them is the least count of the problem on `[a,b)`, up to 2 (`least_part`). The same holds
for the greatest count (`greatest_part`). The reason: the best parts between the two knots have exactly
the limiting counts of the problem on `[a,b)` as their numbers of bins (`part_count`), and each best
part can replace the one that is there. The error 2 comes from the two end bins only.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Rest
open FreeCuts (Knot below upto loss bins)
open FreeCuts.Notch (chain_iff bins_middle loss_middle)
open Rigid (IsSeg marks markNum binsOf cost_binsOf partOn_binsOf exists_knots)
open OracleCount (Bins draw)
open OracleCount.CLT (WinMin winCounts winLo winHi markOcc mem_winCounts winCounts_bdd)
open TameBins.Normal (Scaled)
open TameBins.Gap (knots marks_num marks_left segMin zoom_best move)

variable {n : ℕ} {X Y : Fin n → ℝ} {f F : ℝ → ℝ} {D : Set ℝ} {s u v m : List Knot}
  {p q z : Knot} {a b : ℝ} {k : ℕ}

theorem inside_univ : ∀ s, inside univ s = bins s
  | [] => rfl
  | [_] => rfl
  | p :: q :: s => by rw [inside, bins, inside_univ (q :: s)]; simp

/-- The bins between two knots. -/
theorem inside_part (h : Steps (u ++ p :: (m ++ q :: v))) :
    inside (Icc p.1 q.1) (u ++ p :: (m ++ q :: v)) = bins (p :: (m ++ [q])) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := Gap.places h
  rw [inside_filter ordConnected_Icc _ h, inside_univ]
  congr 1
  have e1 : u.filter (fun z => decide (z.1 ∈ Icc p.1 q.1)) = [] :=
    List.filter_eq_nil_iff.2 fun z hz => by simp [h2 z hz]
  have e2 : v.filter (fun z => decide (z.1 ∈ Icc p.1 q.1)) = [] :=
    List.filter_eq_nil_iff.2 fun z hz => by simp [h4 z hz]
  have e3 : m.filter (fun z => decide (z.1 ∈ Icc p.1 q.1)) = m :=
    List.filter_eq_self.2 fun z hz => by simp [(h3 z hz).1.le, (h3 z hz).2.le]
  have ep : decide (p.1 ∈ Icc p.1 q.1) = true := by simp [h1.le]
  have eq : decide (q.1 ∈ Icc p.1 q.1) = true := by simp [h1.le]
  simp only [List.filter_append, List.filter_cons, ep, eq, e1, e2, e3, ite_true, List.nil_append]

/-! ### Marked minimizers and best parts -/

/-- The list with the counts that the marks give. -/
def remark (Y : Fin n → ℝ) (σ : ℝ → Bool) (z : Knot) : Knot := (z.1, markNum Y σ z.1)

theorem markNum_mem (Y : Fin n → ℝ) (σ : ℝ → Bool) (t : ℝ) :
    below Y t ≤ markNum Y σ t ∧ markNum Y σ t ≤ upto Y t := by
  have := FreeCuts.below_le_upto Y t
  unfold markNum; split_ifs <;> omega

theorem steps_remark (σ : ℝ → Bool) (h : Steps s) : Steps (s.map (remark Y σ)) :=
  List.isChain_map_of_isChain _ (fun p q h => ⟨h.1, (markNum_mem Y σ p.1).2.trans
    ((Gap.count_lt h.1).trans (markNum_mem Y σ q.1).1)⟩) h

theorem binsOf_remark (Y : Fin n → ℝ) (σ : ℝ → Bool) :
    ∀ s : List Knot, binsOf (s.map (remark Y σ)) = binsOf s
  | [] => rfl
  | [_] => rfl
  | p :: q :: s => by
    have := binsOf_remark Y σ (q :: s)
    simp only [List.map_cons, binsOf] at this ⊢
    rw [this]; rfl

/-- **Each marked minimizer is a best part.** -/
theorem part_of_min (hF : Continuous F) (hn : 0 < n) (hY : Function.Injective Y) (hab : a < b)
    {σ : ℝ → Bool} {P : Bins} (h : WinMin F n a b (draw n Y) σ P) :
    ∃ s, Rigid.IsBest F n (knots univ Y) (a, below Y a) (b, below Y b) s ∧
      bins s = (markOcc (draw n Y) σ P).card := by
  obtain ⟨t, t1, t2, t3, rfl⟩ := exists_knots Y b _ a P le_rfl hab.le h.part
  set s₀ : List Knot := (a, below Y a) :: t with hs₀
  have ea : remark Y σ (a, below Y a) = (a, below Y a) := by simp [remark, markNum, h.left]
  have eb : remark Y σ (b, below Y b) = (b, below Y b) := by simp [remark, markNum, h.right]
  have e0 : s₀.map (remark Y σ) = (a, below Y a) :: t.map (remark Y σ) := by
    rw [hs₀, List.map_cons, ea]
  have c1 : Steps (s₀.map (remark Y σ)) := steps_remark σ t1
  have c2 : (s₀.map (remark Y σ)).getLast? = some (b, below Y b) := by
    rw [List.getLast?_map, t2]; simp [eb]
  have c3 : ∀ z ∈ s₀.map (remark Y σ), z.2 = markNum Y σ z.1 := fun z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; rfl
  have hseg : IsSeg (knots univ Y) (a, below Y a) (b, below Y b) (s₀.map (remark Y σ)) :=
    ⟨c1, by rw [e0]; rfl, c2, fun z hz => ⟨mem_univ _, by
      have := markNum_mem Y σ z.1; rw [← c3 z hz] at this; exact this⟩⟩
  have hc := cost_binsOf (X := Y) hF _ _ (e0 ▸ c1) (e0 ▸ c2) (e0 ▸ c3)
  rw [← e0, binsOf_remark] at hc
  refine ⟨_, ⟨hseg, fun s' hs' => ?_⟩, hc.2.symm⟩
  obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 hs'.first
  have ha : (a, below Y a) ∈ (a, below Y a) :: w := by simp
  have hb := List.mem_of_getLast? hs'.last
  have h1 := h.le_marked hF hn hab (partOn_binsOf _ _ hs'.chain hs'.last).2
    (marks_left hs'.chain ha) (marks_left hs'.chain hb)
  rw [hc.1, (cost_binsOf (X := Y) hF _ _ hs'.chain hs'.last fun z hz =>
    marks_num hY hs'.chain (fun z hz => (hs'.mem z hz).2) hz).1] at h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := le_of_mul_le_mul_left h1 hn'
  linarith

/-- Best parts have the limiting counts, and conversely. -/
theorem part_count_cont (hF : Continuous F) (hn : 0 < n) (hY : Function.Injective Y) (hab : a < b) :
    k ∈ winCounts F n a b (draw n Y) ↔
      ∃ s, Rigid.IsBest F n (knots univ Y) (a, below Y a) (b, below Y b) s ∧ bins s = k := by
  rw [mem_winCounts hF hn hab]
  constructor
  · rintro ⟨σ, P, h, rfl⟩
    exact part_of_min hF hn hY hab h
  · rintro ⟨s, h, rfl⟩
    refine ⟨_, _, (segMin hF hY h hab).1, ?_⟩
    obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 h.1.first
    exact (cost_binsOf (X := Y) hF _ _ h.1.chain h.1.last fun z hz =>
      marks_num hY h.1.chain (fun z hz => (h.1.mem z hz).2) hz).2

theorem seg_places {A : Set Knot} (h : IsSeg A p q s) : ∀ z ∈ s, z.1 ∈ Icc p.1 q.1 := by
  intro z hz
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
  obtain ⟨u, v, e⟩ := List.append_of_mem hz
  constructor
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact le_rfl
    · exact ((List.pairwise_cons.1 (steps_iff.1 h.chain)).1 z hz).1.le
  · rw [e] at h
    refine (Gap.seg_le (q := q) (A := A) (s := v) (p := z) ⟨(List.isChain_split.1 h.chain).2, rfl, ?_,
      fun x hx => h.mem x (by simp only [List.mem_append]; tauto)⟩).1
    have := h.last; rwa [List.getLast?_append_of_ne_nil _ (by simp)] at this

theorem part_congr (h : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D) (hp : a ≤ p.1) (hq : q.1 ≤ b)
    (hs : Rigid.IsBest f n (knots D X) p q s) : Rigid.IsBest F n (knots univ X) p q s := by
  have e : move 0 1 = id := by funext z; simp [move]
  have := zoom_best (g := F) (t := 0) (c := 1) ⟨one_pos, fun x hx => by simpa using h x hx⟩ hI hp hq hs
  simpa [e] using this

/-- **Best parts and limiting counts**, for a target that is continuous on `[a,b]`. -/
theorem part_count (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D)
    (hn : 0 < n) (hX : Function.Injective X) (hab : a < b) :
    k ∈ winCounts f n a b (draw n X) ↔
      ∃ s, Rigid.IsBest f n (knots D X) (a, below X a) (b, below X b) s ∧ bins s = k := by
  rw [winCounts_congr (g := F) (.of_forall fun x hx => h x (Ioo_subset_Icc_self hx)),
    part_count_cont hF hn hX hab]
  refine exists_congr fun s => and_congr_left fun _ => ⟨fun hs => ?_, part_congr h hI le_rfl le_rfl⟩
  have h1 := part_congr (f := F) (F := f) (D := univ) (fun x hx => (h x hx).symm) (subset_univ _)
    le_rfl le_rfl hs
  exact ⟨⟨h1.1.chain, h1.1.first, h1.1.last, fun z hz => ⟨hI (seg_places h1.1 z hz),
    (h1.1.mem z hz).2⟩⟩, fun s' hs' => h1.2 s' ⟨hs'.chain, hs'.first, hs'.last, fun z hz =>
    ⟨mem_univ _, (hs'.mem z hz).2⟩⟩⟩

/-! ### The counts of best histograms -/

/-- A best part can replace the part between two knots of a best core. -/
theorem replace_part (h : Gap.IsBest f D X (u ++ p :: (m ++ q :: v)))
    (hs : Rigid.IsBest f n (knots D X) p q s) :
    ∃ m', s = p :: (m' ++ [q]) ∧ Gap.IsBest f D X (u ++ p :: (m' ++ q :: v)) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hs.1.first
  have hpq := (Gap.places h.1.chain).1
  have hm : ∃ m', t = m' ++ [q] := by
    rcases List.eq_nil_or_concat t with rfl | ⟨m', x, rfl⟩
    · have := hs.1.last; simp at this; subst this; exact absurd hpq (lt_irrefl _)
    · refine ⟨m', ?_⟩
      have := hs.1.last
      rw [List.concat_eq_append, ← List.cons_append, List.getLast?_concat] at this
      simpa using this
  obtain ⟨m', rfl⟩ := hm
  refine ⟨m', rfl, h.1.replace hs.1.chain (fun z hz => (hs.1.mem z (by simp [hz])).1)
    fun z hz => ?_, fun s' hs' => le_trans ?_ (h.2 s' hs')⟩
  · by_cases hw : z ∈ m'
    · exact (hs.1.mem z (by simp [hw])).2
    · refine h.1.count z ?_
      simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
  · rw [loss_middle, loss_middle]
    have := hs.2 _ (Gap.isBest_part h).1
    linarith

theorem part_near (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D)
    (hn : 0 < n) (hX : Function.Injective X) (hab : a < b)
    (hs : Gap.IsBest f D X s) (ha : (a, below X a) ∈ s) (hb : (b, below X b) ∈ s) :
    inside (Icc a b) s ∈ winCounts f n a b (draw n X) ∧ ∀ k ∈ winCounts f n a b (draw n X),
      ∃ s', Gap.IsBest f D X s' ∧ inside univ s' + inside (Icc a b) s = inside univ s + k := by
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split hs.1.chain ha hb hab
  have e := inside_part hs.1.chain
  simp only at e
  rw [e]
  refine ⟨(part_count hF h hI hn hX hab).2 ⟨_, Gap.isBest_part hs, rfl⟩, fun k hk => ?_⟩
  obtain ⟨t, ht, rfl⟩ := (part_count hF h hI hn hX hab).1 hk
  obtain ⟨m', rfl, h1⟩ := replace_part hs ht
  refine ⟨_, h1, ?_⟩
  rw [inside_univ, inside_univ, bins_middle, bins_middle]; omega

/-- **The least count between two shared knots.** -/
theorem least_part (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D)
    (hn : 0 < n) (hX : Function.Injective X) (hf : Density f) (hab : a < b)
    (hs : Gap.IsBest f D X s) (hc : (Gap.cells n s).length = least f D X)
    (ha : (a, below X a) ∈ s) (hb : (b, below X b) ∈ s) :
    |(inside (Icc a b) s : ℝ) - winLo f n a b (draw n X)| ≤ 2 := by
  obtain ⟨h1, h2⟩ := part_near hF h hI hn hX hab hs ha hb
  obtain ⟨s', h3, h4⟩ := h2 _ (Nat.sInf_mem ⟨_, h1⟩)
  have h5 := least_le (h3.mem_best hf)
  have h6 := cells_length n s
  have h7 := cells_length n s'
  have h8 := Nat.sInf_le h1
  have h9 : inside (Icc a b) s ≤ sInf (winCounts f n a b (draw n X)) + 2 := by omega
  rw [winLo, abs_le]
  constructor
  · have : ((sInf (winCounts f n a b (draw n X)) : ℕ) : ℝ) ≤ inside (Icc a b) s := by exact_mod_cast h8
    linarith
  · have : (inside (Icc a b) s : ℝ) ≤ (sInf (winCounts f n a b (draw n X)) : ℕ) + 2 := by exact_mod_cast h9
    linarith

/-- **The greatest count between two shared knots.** -/
theorem greatest_part (hF : Continuous F) (h : ∀ x ∈ Icc a b, f x = F x) (hI : Icc a b ⊆ D)
    (hn : 0 < n) (hX : Function.Injective X) (hf : Density f) (hab : a < b)
    (hs : Gap.IsBest f D X s) (hc : (Gap.cells n s).length = greatest f D X)
    (ha : (a, below X a) ∈ s) (hb : (b, below X b) ∈ s) :
    |(inside (Icc a b) s : ℝ) - winHi f n a b (draw n X)| ≤ 2 := by
  obtain ⟨h1, h2⟩ := part_near hF h hI hn hX hab hs ha hb
  have hbd : BddAbove (winCounts f n a b (draw n X)) := by
    rw [winCounts_congr (g := F) (.of_forall fun x hx => h x (Ioo_subset_Icc_self hx))]
    exact winCounts_bdd hF hn hab _
  obtain ⟨s', h3, h4⟩ := h2 _ (Nat.sSup_mem ⟨_, h1⟩ hbd)
  have h5 := le_greatest (h3.mem_best hf)
  have h6 := cells_length n s
  have h7 := cells_length n s'
  have h8 := le_csSup hbd h1
  have h9 : sSup (winCounts f n a b (draw n X)) ≤ inside (Icc a b) s + 2 := by omega
  rw [winHi, abs_le]
  constructor
  · have : ((sSup (winCounts f n a b (draw n X)) : ℕ) : ℝ) ≤ inside (Icc a b) s + 2 := by exact_mod_cast h9
    linarith
  · have : (inside (Icc a b) s : ℝ) ≤ (sSup (winCounts f n a b (draw n X)) : ℕ) := by exact_mod_cast h8
    linarith

end TameBins.Rest

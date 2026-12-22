module

public import Count.Energy

/-! Terminal dyadic cells for curves of unit energy.
A leaf has passed its test and either started at the requested scale or
had a failed parent. The definition uses no stopping-depth truncation. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.Dyadic

def width (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ d

def left (d k : ℕ) : ℝ := (k : ℝ) * width d

def right (d k : ℕ) : ℝ := left d (k+1)

def Fails (u : ℝ → ℝ) (j d k : ℕ) : Prop :=
  FailsTest u (left d k) (right d k) (width j)

structure Leaf (u : ℝ → ℝ) (j d k : ℕ) : Prop where
  start : j ≤ d
  valid : k < 2 ^ d
  passed : ¬ Fails u j d k
  parent : j < d → Fails u j (d - 1) (k / 2)

def cells (u : ℝ → ℝ) (j d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 ^ d)).filter (Leaf u j d)

variable {u : ℝ → ℝ} {j d k e i m : ℕ}

theorem mem_cells : k ∈ cells u j d ↔ Leaf u j d k := by
  classical
  simp only [cells, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨h.valid, h⟩⟩

theorem width_pos (d : ℕ) : 0 < width d := by unfold width; positivity

theorem width_anti : StrictAnti width :=
  pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)

theorem width_succ (d : ℕ) : width d = 2 * width (d+1) := by
  unfold width
  rw [pow_succ]
  ring

theorem width_mul (d : ℕ) : ((2 ^ d : ℕ) : ℝ) * width d = 1 := by
  unfold width
  push_cast
  rw [← mul_pow]
  norm_num

theorem left_nonneg (d k : ℕ) : 0 ≤ left d k := mul_nonneg (by positivity) (width_pos d).le

theorem left_mono (d : ℕ) : StrictMono (left d) :=
  fun _ _ h => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (width_pos d)

theorem left_lt_right (d k : ℕ) : left d k < right d k := left_mono d (Nat.lt_succ_self k)

theorem right_le (hk : k < 2 ^ d) : right d k ≤ 1 :=
  (left_mono d).monotone hk |>.trans_eq (width_mul d)

theorem right_sub_left (d k : ℕ) : right d k - left d k = width d := by
  simp only [right, left, Nat.cast_add, Nat.cast_one]
  ring

theorem level_intervals (s : Finset ℕ) (h : ∀ k ∈ s, k < 2 ^ d) :
    DisjointIntervals 0 1 (fun k : ↥s => left d k) (fun k => right d k) := by
  refine ⟨fun _ => left_nonneg _ _, fun _ => left_lt_right _ _,
    fun k => right_le (h _ k.property), ?_⟩
  intro k i hki
  rcases lt_or_gt_of_ne (show k.val ≠ i.val from fun e => hki (Subtype.ext e)) with h | h
  · exact Or.inl ((left_mono d).monotone h)
  · exact Or.inr ((left_mono d).monotone h)

theorem parent_valid (hk : k < 2 ^ (d+1)) : k / 2 < 2 ^ d := by
  rw [pow_succ] at hk
  omega

theorem parent_left (d k : ℕ) : left d (k/2) ≤ left (d+1) k := by
  unfold left
  rw [width_succ d, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self k 2)
    (width_pos _).le

theorem parent_right (d k : ℕ) : right (d+1) k ≤ right d (k/2) := by
  unfold right left
  rw [width_succ d, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (width_pos _).le
  exact_mod_cast (show k+1 ≤ (k/2+1)*2 by omega)

/-- A finer cell sits inside or to one side of any coarser cell. -/
theorem compare_cells (h : d ≤ e) (k i : ℕ) :
    (left d k ≤ left e i ∧ right e i ≤ right d k) ∨
      right d k ≤ left e i ∨ right e i ≤ left d k := by
  induction e, h using Nat.le_induction generalizing i with
  | base =>
    rcases lt_trichotomy k i with hi | rfl | hi
    · exact Or.inr (Or.inl ((left_mono d).monotone hi))
    · exact Or.inl ⟨le_rfl, le_rfl⟩
    · exact Or.inr (Or.inr ((left_mono d).monotone hi))
  | succ e _ ih =>
    rcases ih (i / 2) with ⟨hl,hr⟩ | h | h
    · exact Or.inl ⟨hl.trans (parent_left _ _), (parent_right _ _).trans hr⟩
    · exact Or.inr (Or.inl (h.trans (parent_left _ _)))
    · exact Or.inr (Or.inr ((parent_right _ _).trans h))

theorem Fails.mono (h : Fails u j d k) (hj : j ≤ m)
    (hl : left e i ≤ left d k) (hr : right d k ≤ right e i) : Fails u m e i := by
  obtain ⟨x, y, hx, hxy, hy, hz⟩ := h
  exact ⟨x, y, hl.trans hx, hxy, hy.trans hr,
    (div_le_div_of_nonneg_right (width_anti.antitone hj) (by norm_num : (0:ℝ) ≤ 4)).trans_lt hz⟩

theorem Leaf.osc (h : Leaf u j d k) {s t : ℝ} (hs : s ∈ Icc (left d k) (right d k))
    (ht : t ∈ Icc (left d k) (right d k)) : |u t - u s| ≤ width j / 4 := by
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact le_of_not_gt fun e => h.passed ⟨s,t,hs.1,hst,ht.2,e⟩
  · simpa using (div_pos (width_pos j) (by norm_num : (0:ℝ) < 4)).le
  · rw [abs_sub_comm]
    exact le_of_not_gt fun e => h.passed ⟨t,s,ht.1,hst,hs.2,e⟩

theorem Leaf.separate (h : Leaf u j d k) (h' : Leaf u j e i) (hd : d < e) :
    right d k ≤ left e i ∨ right e i ≤ left d k := by
  cases e with
  | zero => omega
  | succ e =>
    rcases compare_cells (show d ≤ e by omega) k (i / 2) with ⟨hl,hr⟩ | hl | hr
    · exact (h.passed ((h'.parent (h.start.trans_lt hd)).mono le_rfl hl hr)).elim
    · exact Or.inl (hl.trans (parent_left _ _))
    · exact Or.inr ((parent_right _ _).trans hr)

theorem Leaf.disjoint (h : Leaf u j d k) (h' : Leaf u j e i)
    (hne : (d,k) ≠ (e,i)) : right d k ≤ left e i ∨ right e i ≤ left d k := by
  rcases lt_trichotomy d e with hd | rfl | hd
  · exact h.separate h' hd
  · rcases lt_or_gt_of_ne (show k ≠ i by intro he; simp [he] at hne) with hki | hki
    · exact Or.inl ((left_mono d).monotone hki)
    · exact Or.inr ((left_mono d).monotone hki)
  · exact (h'.separate h hd).symm

theorem passing_ancestor (hs : j ≤ d) (hk : k < 2 ^ d) (hp : ¬ Fails u j d k) :
    ∃ e i, Leaf u j e i ∧ e ≤ d ∧ left e i ≤ left d k ∧ right d k ≤ right e i := by
  induction d generalizing k with
  | zero =>
    exact ⟨0,k,⟨hs,hk,hp,by omega⟩,le_rfl,le_rfl,le_rfl⟩
  | succ d ih =>
    by_cases h : j < d+1 → Fails u j d (k/2)
    · exact ⟨d+1,k,⟨hs,hk,hp,h⟩,le_rfl,le_rfl,le_rfl⟩
    push Not at h
    obtain ⟨e,i,h',hd,hl,hr⟩ := ih (by omega) (parent_valid hk) h.2
    exact ⟨e,i,h',Nat.le_succ_of_le hd,hl.trans (parent_left _ _),(parent_right _ _).trans hr⟩

/-- Each fine terminal cell lies in a single coarser cell. -/
theorem Leaf.refines (h : Leaf u m d k) (hj : j ≤ m) :
    ∃ e i, Leaf u j e i ∧ e ≤ d ∧ left e i ≤ left d k ∧ right d k ≤ right e i :=
  passing_ancestor (hj.trans h.start) h.valid (fun hf => h.passed (hf.mono hj le_rfl le_rfl))

theorem width_depth (j : ℕ) : width (2*j+5) = width j ^ 2 / 32 := by
  unfold width
  rw [pow_add, Nat.mul_comm 2 j, pow_mul]
  ring

theorem Leaf.width_lower (h : Leaf u j d k) (hu : HasEnergyOn u 0 1 1) :
    width j ^ 2 / 32 < width d := by
  rcases h.start.eq_or_lt with rfl | hj
  · have h1 : width j ≤ 1 := by simpa [width] using width_anti.antitone (Nat.zero_le j)
    nlinarith [width_pos j]
  cases d with
  | zero => omega
  | succ d =>
    exact hu.child_width (width_pos j) (left_nonneg _ _) (right_le (parent_valid h.valid))
      (by rw [Nat.add_sub_cancel, right_sub_left, width_succ d]) (h.parent hj)

theorem Leaf.depth (h : Leaf u j d k) (hu : HasEnergyOn u 0 1 1) :
    j ≤ d ∧ d < 2*j+5 := by
  refine ⟨h.start, lt_of_not_ge fun hge => ?_⟩
  have hw := width_anti.antitone hge
  rw [width_depth] at hw
  exact (h.width_lower hu).not_ge hw

theorem passes_at_depth (hu : HasEnergyOn u 0 1 1) (hk : k < 2 ^ d) (h : 2*j+5 ≤ d) :
    ¬ Fails u j d k := by
  intro hf
  have hw := hu.child_width (width_pos j) (left_nonneg _ _) (right_le hk)
    (w := width d) (by rw [right_sub_left]; linarith [width_pos d]) hf
  rw [← width_depth] at hw
  exact hw.not_ge (width_anti.antitone h)

theorem level_covers (d : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ k < 2 ^ d, x ∈ Ico (left d k) (right d k) := by
  induction d with
  | zero => exact ⟨0,by simp,by simpa [right,left,width] using hx⟩
  | succ d ih =>
    obtain ⟨k,hk,hl,hr⟩ := ih
    have hl' : left (d+1) (k*2) = left d k := by
      unfold left
      rw [width_succ d]
      push_cast
      ring
    have hr' : right (d+1) (k*2+1) = right d k := by
      unfold right left
      rw [width_succ d]
      push_cast
      ring
    rw [pow_succ]
    rcases lt_or_ge x (left (d+1) (k*2+1)) with h | h
    · exact ⟨k*2,by omega,by rw [hl']; exact hl,h⟩
    · exact ⟨k*2+1,by omega,h,by rw [hr']; exact hr⟩

theorem exists_leaf (hu : HasEnergyOn u 0 1 1) (j : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ d k, Leaf u j d k ∧ x ∈ Ico (left d k) (right d k) := by
  obtain ⟨k,hk,hx'⟩ := level_covers (2*j+5) hx
  obtain ⟨e,i,he,_,hl,hr⟩ := passing_ancestor (show j ≤ 2*j+5 by omega) hk
    (passes_at_depth hu hk le_rfl)
  exact ⟨e,i,he,Ico_subset_Ico hl hr hx'⟩

theorem exists_last (hu : HasEnergyOn u 0 1 1) (j : ℕ) :
    ∃ d k, Leaf u j d k ∧ right d k = 1 := by
  let r := 2*j+5
  have hp : 0 < 2^r := by positivity
  obtain ⟨e,i,he,_,_,hr⟩ := passing_ancestor (show j ≤ r by unfold r; omega)
    (show 2^r-1 < 2^r by omega) (passes_at_depth hu (by omega) le_rfl)
  rw [right, Nat.sub_add_cancel hp, show left r (2^r) = 1 from width_mul r] at hr
  exact ⟨e,i,he,le_antisymm (right_le he.valid) hr⟩

theorem children_card (s : Finset ℕ) :
    s.card ≤ 2 * (s.image (fun k => k / 2)).card := by
  let p := s.image (fun k => k / 2)
  have hsub : s ⊆ p.image (fun i => 2*i) ∪ p.image (fun i => 2*i+1) := by
    intro k hk
    have hp : k / 2 ∈ p := Finset.mem_image_of_mem _ hk
    apply Finset.mem_union.mpr
    by_cases h : 2*(k/2) = k
    · exact Or.inl (Finset.mem_image.mpr ⟨k/2,hp,h⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨k/2,hp,by omega⟩)
  rw [two_mul]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

theorem cells_card (hu : HasEnergyOn u 0 1 1) (j d : ℕ) :
    ((cells u j d).card : ℝ) ≤ 64 * width d / width j ^ 2 := by
  by_cases hs : d ≤ j
  · have hc : (cells u j d).card ≤ 2^d := by
      simpa using Finset.card_le_card (show cells u j d ⊆ Finset.range (2^d) from
        fun _ h => Finset.mem_range.mpr (mem_cells.mp h).valid)
    apply (le_div_iff₀ (sq_pos_of_pos (width_pos _))).mpr
    calc
      _ ≤ ((2^d : ℕ) : ℝ) * width d ^ 2 :=
        mul_le_mul (Nat.cast_le.mpr hc)
          (pow_le_pow_left₀ (width_pos _).le (width_anti.antitone hs) 2)
          (sq_nonneg _) (by positivity)
      _ ≤ 64 * width d := by
        rw [sq, ← mul_assoc, width_mul]
        linarith [width_pos d]
  cases d with
  | zero => omega
  | succ d =>
    let p := (cells u j (d+1)).image (fun k => k/2)
    have hv : ∀ i ∈ p, i < 2^d := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact parent_valid (mem_cells.mp hk).valid
    have hf (i : ↥p) : FailsTest u (left d i) (right d i) (width j) := by
      obtain ⟨k,hk,he⟩ := Finset.mem_image.mp i.property
      rw [← he]
      exact (mem_cells.mp hk).parent (by omega)
    have hb := hu.child_count (width_pos j) (width_pos (d+1)) (level_intervals p hv)
      (fun i => by rw [right_sub_left, width_succ d]) hf
    rw [Fintype.card_coe, mul_one] at hb
    exact le_trans (by exact_mod_cast children_card (cells u j (d+1))) hb

theorem cells_intervals (u : ℝ → ℝ) (j d : ℕ) :
    DisjointIntervals 0 1 (fun k : ↥(cells u j d) => left d k) (fun k => right d k) :=
  level_intervals _ (fun _ hk => (mem_cells.mp hk).valid)

/-- A finite deterministic parametrization. The depth cutoff is redundant
for every curve with energy at most one. -/
def partition (u : ℝ → ℝ) (j : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2*j+5)).biUnion fun d => (cells u j d).image (Prod.mk d)

theorem mem_partition (hu : HasEnergyOn u 0 1 1) :
    (d,k) ∈ partition u j ↔ Leaf u j d k := by
  constructor
  · intro h
    obtain ⟨e, _, h'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h'
    cases he
    exact mem_cells.mp hi
  · intro h
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (h.depth hu).2,
      Finset.mem_image.mpr ⟨k, mem_cells.mpr h, rfl⟩⟩

theorem partition_intervals (hu : HasEnergyOn u 0 1 1) (j : ℕ) :
    DisjointIntervals 0 1 (fun c : ↥(partition u j) => left c.val.1 c.val.2)
      (fun c => right c.val.1 c.val.2) := by
  have hv (c : ↥(partition u j)) : Leaf u j c.val.1 c.val.2 :=
    (mem_partition hu).mp c.property
  exact ⟨fun _ => left_nonneg _ _, fun _ => left_lt_right _ _,
    fun c => right_le (hv c).valid,
    fun c c' h => (hv c).disjoint (hv c') (fun e => h (Subtype.ext e))⟩

theorem partition_covers (hu : HasEnergyOn u 0 1 1) (j : ℕ) :
    (⋃ c ∈ partition u j, Ico (left c.1 c.2) (right c.1 c.2)) = Ico (0:ℝ) 1 := by
  refine Subset.antisymm (iUnion₂_subset fun c hc =>
    Ico_subset_Ico (left_nonneg _ _) (right_le ((mem_partition hu).mp hc).valid)) ?_
  intro x hx
  obtain ⟨d,k,h,hx'⟩ := exists_leaf hu j hx
  exact mem_iUnion₂.mpr ⟨(d,k), (mem_partition hu).mpr h, hx'⟩

end OracleCount.Dyadic

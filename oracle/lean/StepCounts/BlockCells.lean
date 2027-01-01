module

public import StepCounts.Meetings
import Mathlib.Tactic

/-! Cut an assignment of n labels to n cells at its meetings. The labels between two meetings form a
block. With the labels of each block given, the assignments are counted by a product over the
blocks. The factor is the number of assignments that meet only at the end. -/

open Finset Function
@[expose] public section
namespace OracleCount
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r n : ℕ} {c : ι → ℕ} {b : ι → Fin r}

/-- Number of labels in the first i blocks. -/
def cum (b : ι → Fin r) (i : ℕ) : ℕ := #{x | (b x : ℕ) < i}

/-- The label x lies between the meetings with numbers b x and b x + 1. -/
structure Blocks (c : ι → ℕ) (b : ι → Fin r) : Prop where
  surj : ∀ i, ∃ x, b x = i
  lt : ∀ x, ∀ i ≤ r, c x < cum b i ↔ (b x : ℕ) < i
  meets : meetTimes c (Fintype.card ι) = univ.image fun i : Fin r => cum b (i+1)

omit [DecidableEq ι] in
theorem cum_zero (b : ι → Fin r) : cum b 0 = 0 := by simp [cum]

omit [DecidableEq ι] in
theorem cum_top (b : ι → Fin r) : cum b r = Fintype.card ι := by simp [cum]

omit [DecidableEq ι] in
theorem cum_mono (b : ι → Fin r) : Monotone (cum b) := fun _ _ h =>
  card_le_card (monotone_filter_right _ fun _ _ h' => lt_of_lt_of_le h' h)

omit [DecidableEq ι] in
theorem cum_succ (b : ι → Fin r) (i : Fin r) :
    cum b (i+1) = cum b i + Fintype.card {x // b x = i} := by
  classical
  rw [cum, cum, Fintype.card_subtype, ← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_filter, mem_univ, true_and, mem_union, Fin.ext_iff]; omega
  · rw [disjoint_left]; intro x h1 h2
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; simp only [Fin.ext_iff] at this; omega

omit [DecidableEq ι] in
theorem Blocks.strict (h : Blocks c b) : StrictMono fun i : Fin r => cum b (i+1) := by
  intro i j hij
  have h1 : 0 < Fintype.card {x // b x = j} := Fintype.card_pos_iff.2 ⟨⟨_, (h.surj j).choose_spec⟩⟩
  have h2 : cum b (i+1) ≤ cum b j := cum_mono b (by have : (i:ℕ) < j := hij; omega)
  have h3 := cum_succ b j
  change cum b (i+1) < cum b (j+1); omega

omit [DecidableEq ι] in
theorem Blocks.card (h : Blocks c b) : #(meetTimes c (Fintype.card ι)) = r := by
  rw [h.meets, card_image_of_injective _ h.strict.injective, card_univ, Fintype.card_fin]

omit [DecidableEq ι] in
theorem Blocks.unique {b' : ι → Fin r} (h : Blocks c b) (h' : Blocks c b') : b = b' := by
  have h1 : (fun i : Fin r => cum b (i+1)) = fun i : Fin r => cum b' (i+1) := by
    refine (h.strict.range_inj_of_wellFoundedLT h'.strict).1 ?_
    have := h.meets.symm.trans h'.meets
    simpa [← coe_image, ← Set.image_univ, ← coe_univ, coe_inj] using congrArg (fun s : Finset ℕ => (s : Set ℕ)) this
  funext x
  have key (i : Fin r) : (b x : ℕ) < i+1 ↔ (b' x : ℕ) < i+1 := by
    rw [← h.lt x _ i.2, ← h'.lt x _ i.2]; exact iff_of_eq (congrArg (c x < ·) (congrFun h1 i))
  have h2 := (key (b x)).1 (Nat.lt_succ_self _)
  have h3 := (key (b' x)).2 (Nat.lt_succ_self _)
  exact Fin.ext (by omega)

theorem top_meets (hc : c ∈ cells ι (Fintype.card ι)) : below c (Fintype.card ι) = Fintype.card ι := by
  unfold below
  rw [filter_true_of_mem fun i _ => mem_cells.1 hc i, card_univ]

/-- Every assignment has blocks. -/
theorem exists_blocks (hc : c ∈ cells ι (Fintype.card ι))
    (hr : #(meetTimes c (Fintype.card ι)) = r) : ∃ b : ι → Fin r, Blocks c b := by
  set S := meetTimes c (Fintype.card ι) with hS
  let e := S.orderEmbOfFin hr
  have he (i) : e i ∈ S := orderEmbOfFin_mem S hr i
  have hm (i) : below c (e i) = e i := (mem_meetTimes.1 (he i)).2
  have hlab (x) (i : Fin r) : c x < e i ↔ #{j | e j ≤ c x} ≤ (i : ℕ) := by
    constructor
    · intro h
      rw [← Fin.card_Iio i]
      refine card_le_card fun j hj => mem_Iio.2 ?_
      exact e.lt_iff_lt.1 ((mem_filter.1 hj).2.trans_lt h)
    · intro h; by_contra! h1
      have : #(Iic i) ≤ #{j | e j ≤ c x} := card_le_card fun j hj =>
        mem_filter.2 ⟨mem_univ _, (e.monotone (mem_Iic.1 hj)).trans h1⟩
      rw [Fin.card_Iic] at this; omega
  have hlt (x) : #{j | e j ≤ c x} < r := by
    have hx := mem_cells.1 hc x
    have h1 : Fintype.card ι ∈ S := mem_meetTimes.2 ⟨⟨by omega, le_rfl⟩, top_meets hc⟩
    have h2 : (Fintype.card ι) ∈ Set.range e := by
      rw [range_orderEmbOfFin]; exact h1
    obtain ⟨i, hi⟩ := h2
    exact ((hlab x i).1 (by rw [hi]; exact hx)).trans_lt i.2
  let b : ι → Fin r := fun x => ⟨_, hlt x⟩
  have hcum (i : Fin r) : cum b (i+1) = e i := by
    rw [← hm i, cum, below]; congr 1; ext x
    simp only [mem_filter, mem_univ, true_and, hlab x i, b, Nat.lt_succ_iff]
  refine ⟨b, fun i => ?_, fun x i hi => ?_, ?_⟩
  · have h1 : cum b i < cum b (i+1) := by
      rw [hcum]
      obtain ⟨i, hi⟩ := i
      rcases i with _ | j
      · rw [cum_zero]; exact (mem_meetTimes.1 (he _)).1.1
      · have := hcum ⟨j, by omega⟩
        simp only at this ⊢
        rw [this]; exact e.strictMono (by simp [Fin.lt_def])
    rw [cum_succ] at h1
    obtain ⟨x, hx⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card {x // b x = i} by omega)
    exact ⟨x, hx⟩
  · rcases i with _ | j
    · simp [cum_zero]
    · rw [hcum ⟨j, hi⟩, hlab x ⟨j, hi⟩, Nat.lt_succ_iff]
  · simp only [hcum]
    ext m
    rw [← hS, ← mem_coe, ← range_orderEmbOfFin S hr]; simp [e]

/-! ### Counting with fixed blocks -/

/-- Number of assignments that meet only at the end. -/
def once (κ : Type*) [Fintype κ] [DecidableEq κ] : ℕ := exactly κ (Fintype.card κ) 1

/-- Put together one assignment for each block. -/
def joinCells (b : ι → Fin r) (d : ∀ i, {x // b x = i} → ℕ) (x : ι) : ℕ :=
  cum b (b x) + d (b x) ⟨x, rfl⟩

omit [DecidableEq ι] in
theorem joinCells_apply (d : ∀ i, {x // b x = i} → ℕ) {i : Fin r} (y : {x // b x = i}) :
    joinCells b d y = cum b i + d i y := by obtain ⟨x, rfl⟩ := y; rfl

omit [DecidableEq ι] in
theorem join_lt {d : ∀ i, {x // b x = i} → ℕ} (hd : ∀ i y, d i y < Fintype.card {x // b x = i})
    (x : ι) {i j : ℕ} (hi : i < r) (hj : j ≤ Fintype.card {x // b x = ⟨i, hi⟩}) :
    joinCells b d x < cum b i + j ↔ (b x : ℕ) < i ∨ ∃ h : b x = ⟨i, hi⟩, d _ ⟨x, h⟩ < j := by
  have h1 := cum_succ b (b x)
  have h2 := hd _ ⟨x, rfl⟩
  have h3 := cum_succ b ⟨i, hi⟩
  rcases lt_trichotomy (b x : ℕ) i with h | h | h
  · have := cum_mono b (show (b x : ℕ) + 1 ≤ i from h)
    refine iff_of_true ?_ (Or.inl h)
    unfold joinCells; omega
  · subst h
    simp [joinCells]
  · have := cum_mono b (show i + 1 ≤ b x from h)
    refine iff_of_false ?_ ?_
    · unfold joinCells; simp only at h3; omega
    · rintro (h4 | ⟨h4, _⟩)
      · omega
      · rw [h4] at h; simp at h

theorem below_join {d : ∀ i, {x // b x = i} → ℕ} (hd : ∀ i y, d i y < Fintype.card {x // b x = i})
    (i : Fin r) {j : ℕ} (hj : j ≤ Fintype.card {x // b x = i}) :
    below (joinCells b d) (cum b i + j) = cum b i + below (d i) j := by
  have h1 : below (d i) j = #((univ.filter fun y => d i y < j).map (Embedding.subtype _)) := by
    rw [card_map]; rfl
  rw [h1, cum, ← card_union_of_disjoint, below, ← cum]
  · congr 1; ext x
    rw [mem_filter, and_iff_right (mem_univ _), join_lt hd x i.2 hj]
    simp
  · rw [disjoint_left]; intro x h1 h2
    obtain ⟨y, _, rfl⟩ := mem_map.1 h2
    have := (mem_filter.1 h1).2
    simp [y.2] at this

omit [DecidableEq ι] in
theorem locate (b : ι → Fin r) {m : ℕ} (h0 : 1 ≤ m) (hm : m ≤ Fintype.card ι) :
    ∃ i : Fin r, ∃ j, 1 ≤ j ∧ j ≤ Fintype.card {x // b x = i} ∧ m = cum b i + j := by
  have hex : ∃ i, m ≤ cum b i := ⟨r, by rwa [cum_top]⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ r := Nat.find_min' hex (by rwa [cum_top])
  have h3 := fun j => Nat.find_min hex (m := j)
  generalize Nat.find hex = i at h1 h2 h3
  rcases i with _ | i
  · rw [cum_zero] at h1; omega
  · have h4 := h3 i (Nat.lt_succ_self i)
    have h5 := cum_succ b ⟨i, h2⟩
    exact ⟨⟨i, h2⟩, m - cum b i, by omega, by simp only at h5; omega, by simp only; omega⟩

theorem once_iff {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
    (hd : d ∈ cells κ (Fintype.card κ)) : #(meetTimes d (Fintype.card κ)) = 1 ↔
      1 ≤ Fintype.card κ ∧ ∀ j, 1 ≤ j → j ≤ Fintype.card κ → below d j = j → j = Fintype.card κ := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := card_eq_one.1 h
    have h1 : 1 ≤ Fintype.card κ := by
      have := (mem_meetTimes.1 (hm ▸ mem_singleton_self m)).1; omega
    have h2 : Fintype.card κ ∈ meetTimes d (Fintype.card κ) :=
      mem_meetTimes.2 ⟨⟨h1, le_rfl⟩, top_meets hd⟩
    refine ⟨h1, fun j h3 h4 h5 => ?_⟩
    have h6 : j ∈ meetTimes d (Fintype.card κ) := mem_meetTimes.2 ⟨⟨h3, h4⟩, h5⟩
    rw [hm, mem_singleton] at h2 h6
    rw [h2, h6]
  · rintro ⟨h1, h2⟩
    refine card_eq_one.2 ⟨Fintype.card κ, ?_⟩
    ext j
    rw [mem_meetTimes, mem_singleton]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩; exact h2 j h3 h4 h5
    · rintro rfl; exact ⟨⟨h1, le_rfl⟩, top_meets hd⟩

open Classical in
/-- **Assignments with given blocks.** -/
theorem blocks_card (b : ι → Fin r) :
    #{c ∈ cells ι (Fintype.card ι) | Blocks c b} = ∏ i, once {x // b x = i} := by
  unfold once exactly
  rw [← Fintype.card_piFinset]
  symm
  refine card_bij (fun d _ => joinCells b d) ?_ ?_ ?_
  · intro d hd
    simp only [Fintype.mem_piFinset, mem_filter] at hd
    have hc (i y) := mem_cells.1 (hd i).1 y
    have ho (i) := (once_iff (hd i).1).1 (hd i).2
    have hlt (x) (i) (hi : i ≤ r) : joinCells b d x < cum b i ↔ (b x : ℕ) < i := by
      rcases hi.lt_or_eq with hi | rfl
      · have := join_lt hc x hi (Nat.zero_le _)
        simpa using this
      · refine iff_of_true ?_ (b x).2
        have h1 := cum_succ b (b x)
        have h2 := cum_mono b (show (b x : ℕ) + 1 ≤ i from (b x).2)
        have := hc _ ⟨x, rfl⟩
        unfold joinCells; omega
    refine mem_filter.2 ⟨mem_cells.2 fun x => ?_, fun i => ?_, hlt, ?_⟩
    · rw [← cum_top b, hlt x r le_rfl]; exact (b x).2
    · obtain ⟨x, hx⟩ := Fintype.card_pos_iff.1 (ho i).1; exact ⟨x, hx⟩
    · ext m
      simp only [mem_meetTimes, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨i, j, hj1, hj2, rfl⟩ := locate b h1 h2
        rw [below_join hc i hj2] at h3
        refine ⟨i, ?_⟩
        rw [cum_succ, (ho i).2 j hj1 hj2 (by omega)]
      · rintro ⟨i, rfl⟩
        have h1 := (ho i).1
        have h2 := cum_mono b (show (i : ℕ) + 1 ≤ r from i.2)
        rw [cum_top] at h2
        refine ⟨⟨by rw [cum_succ]; omega, h2⟩, ?_⟩
        rw [cum_succ, below_join hc i le_rfl, top_meets (hd i).1]
  · intro d _ e _ h
    funext i y
    have := congrFun h y
    rw [joinCells_apply, joinCells_apply] at this
    omega
  · intro c hc
    obtain ⟨hc, hb⟩ := mem_filter.1 hc
    have hlow (x) : cum b (b x) ≤ c x := by
      by_contra! h; exact lt_irrefl _ ((hb.lt x _ (b x).2.le).1 h)
    have hhigh (x) : c x < cum b (b x + 1) := (hb.lt x _ (b x).2).2 (Nat.lt_succ_self _)
    let d : ∀ i, {x // b x = i} → ℕ := fun i y => c y - cum b i
    have hd (i y) : d i y < Fintype.card {x // b x = i} := by
      obtain ⟨x, rfl⟩ := y
      have := hhigh x; have := cum_succ b (b x); have := hlow x
      simp only [d]; omega
    have hj : joinCells b d = c := by
      funext x; have := hlow x; simp only [joinCells, d]; omega
    refine ⟨d, Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_cells.2 (hd i), ?_⟩, hj⟩
    have h0 : 0 < Fintype.card {x // b x = i} := Fintype.card_pos_iff.2 ⟨⟨_, (hb.surj i).choose_spec⟩⟩
    refine (once_iff (mem_cells.2 (hd i))).2 ⟨h0, fun j h1 h2 h3 => ?_⟩
    have h4 := below_join hd i h2
    rw [hj, h3] at h4
    have h5 := cum_succ b i
    have h6 := cum_mono b (show (i : ℕ) + 1 ≤ r from i.2)
    rw [cum_top] at h6
    have h7 : cum b i + j ∈ meetTimes c (Fintype.card ι) := mem_meetTimes.2 ⟨by omega, h4⟩
    rw [hb.meets] at h7
    obtain ⟨u, _, hu⟩ := mem_image.1 h7
    have hi : (u : ℕ) = i := by
      rcases lt_trichotomy (u : ℕ) i with h | h | h
      · have := cum_mono b (show (u : ℕ) + 1 ≤ i from h); omega
      · exact h
      · have := hb.strict (show i < u from h); simp only at this; omega
    rw [hi] at hu; omega

end OracleCount

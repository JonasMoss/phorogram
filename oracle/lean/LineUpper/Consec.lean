module

public import H1Counts.Local

/-! Consecutive points of a finite set as bins. This gives comparison grids with free end points,
and fills the gaps between finitely many disjoint bins. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g h : ℝ → ℝ} {n m : ℕ} {X : Fin n → ℝ} {E : Finset ℝ} {B C : Bins} {a b δ : ℝ}
  {allowed : ℝ → Prop}

/-- The bins between consecutive points of E. -/
def consec (E : Finset ℝ) : Bins :=
  (E ×ˢ E).filter fun e => e.1 < e.2 ∧ ∀ x ∈ E, x ≤ e.1 ∨ e.2 ≤ x

theorem mem_consec {e : ℝ × ℝ} : e ∈ consec E ↔
    e.1 ∈ E ∧ e.2 ∈ E ∧ e.1 < e.2 ∧ ∀ x ∈ E, x ≤ e.1 ∨ e.2 ≤ x := by
  simp [consec, Finset.mem_filter, and_assoc]

theorem consec_patch (ha : a ∈ E) (hb : b ∈ E) (hE : ∀ x ∈ E, a ≤ x ∧ x ≤ b) :
    Patch (fun _ => True) a b (consec E) := by
  refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, fun e he d hd => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := mem_consec.mp he
    exact ⟨(hE _ h1).1, h3, (hE _ h2).2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := mem_consec.mp he
    obtain ⟨g1, g2, g3, g4⟩ := mem_consec.mp hd
    rcases h4 _ g1 with h5 | h5
    · rcases g4 _ h1 with g5 | g5
      · have e1 := le_antisymm g5 h5
        left
        refine Prod.ext e1 ?_
        rcases h4 _ g2 with h6 | h6
        · linarith
        rcases g4 _ h2 with g6 | g6
        · linarith
        exact le_antisymm h6 g6
      · exact .inr (.inr g5)
    · exact .inr (.inl h5)
  · let L := E.filter (· ≤ t)
    let R := E.filter (t < ·)
    have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, ht.1⟩⟩
    have hR : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, ht.2⟩⟩
    have h1 := Finset.mem_filter.mp (L.max'_mem hL)
    have h2 := Finset.mem_filter.mp (R.min'_mem hR)
    refine ⟨(L.max' hL, R.min' hR), mem_consec.mpr ⟨h1.1, h2.1, h1.2.trans_lt h2.2, fun x hx => ?_⟩,
      h1.2, h2.2⟩
    rcases le_or_gt x t with h | h
    · exact .inl (L.le_max' x (Finset.mem_filter.mpr ⟨hx, h⟩))
    · exact .inr (R.min'_le x (Finset.mem_filter.mpr ⟨hx, h⟩))

/-- Finitely many disjoint bins in [a,b) extend to a partition of [a,b) by bins that miss them. -/
theorem fill (hab : a ≤ b) (hB : ∀ e ∈ B, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b)
    (hs : ∀ e ∈ B, ∀ d ∈ B, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1) :
    ∃ C, Patch (fun _ => True) a b C ∧ B ⊆ C ∧
      ∀ c ∈ C, c ∉ B → ∀ e ∈ B, Disjoint (Ico c.1 c.2) (Ico e.1 e.2) := by
  let E := insert a (insert b (B.image Prod.fst ∪ B.image Prod.snd))
  have hE : ∀ x, x ∈ E ↔ x = a ∨ x = b ∨ ∃ e ∈ B, e.1 = x ∨ e.2 = x := by
    intro x
    simp only [E, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    grind
  have hP : Patch (fun _ => True) a b (consec E) := by
    refine consec_patch ((hE a).mpr (.inl rfl)) ((hE b).mpr (.inr (.inl rfl))) fun x hx => ?_
    rcases (hE x).mp hx with rfl | rfl | ⟨e, he, rfl | rfl⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hB e he; exact ⟨h1, h2.le.trans h3⟩
    · obtain ⟨h1, h2, h3⟩ := hB e he; exact ⟨h1.trans h2.le, h3⟩
  have hsub : B ⊆ consec E := by
    intro e he
    refine mem_consec.mpr ⟨(hE _).mpr (.inr (.inr ⟨e, he, .inl rfl⟩)),
      (hE _).mpr (.inr (.inr ⟨e, he, .inr rfl⟩)), (hB e he).2.1, fun x hx => ?_⟩
    rcases (hE x).mp hx with rfl | rfl | ⟨d, hd, h⟩
    · exact .inl (hB e he).1
    · exact .inr (hB e he).2.2
    · have h1 := (hB d hd).2.1
      have h2 := (hB e he).2.1
      rcases hs e he d hd with h3 | h3 | h3
      · subst h3; exact h.imp (fun h => h.ge) fun h => h.le
      · right; rcases h with rfl | rfl <;> linarith
      · left; rcases h with rfl | rfl <;> linarith
  refine ⟨consec E, hP, hsub, fun c hc hcB e he => disjoint_left.mpr fun x hx hy => ?_⟩
  rcases hP.sep c hc e (hsub he) with h | h | h
  · exact hcB (h ▸ he)
  · exact hx.2.not_ge (h.trans hy.1)
  · exact hy.2.not_ge (h.trans hx.1)

/-- Integrals over the bins of a patch add up. -/
theorem Patch.sum_integral (hC : Patch allowed a b C) (hab : a ≤ b)
    (hh : IntervalIntegrable h volume a b) :
    ∑ e ∈ C, (∫ x in e.1..e.2, h x) = ∫ x in a..b, h x := by
  have hu : (⋃ e ∈ C, Ico e.1 e.2) = Ico a b := by
    refine Subset.antisymm (iUnion₂_subset fun e he =>
      Ico_subset_Ico (hC.proper _ he).1 (hC.proper _ he).2.2) fun t ht => ?_
    obtain ⟨e, he, ht'⟩ := hC.covers t ht
    exact mem_iUnion₂.mpr ⟨e, he, ht'⟩
  have hi : IntegrableOn h (Ico a b) := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hh
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc, ← hu,
    integral_biUnion_finset C (fun _ _ => measurableSet_Ico) ?_ fun e he => hi.mono_set
      (Ico_subset_Ico (hC.proper _ he).1 (hC.proper _ he).2.2)]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [intervalIntegral.integral_of_le (hC.proper _ he).2.1.le, ← integral_Ico_eq_integral_Ioc]
  · intro e he d hd hne
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases (hC.sep e he d hd).resolve_left hne with h | h
    · exact hx.2.not_ge (h.trans hy.1)
    · exact hy.2.not_ge (h.trans hx.1)

/-- Squared count errors of the m equal cells of [0,1]. -/
def cellErr (f : ℝ → ℝ) (X : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (n*massErr f X (j/m) ((j+1:ℕ)/m))^2

/-- A comparison partition of [a,b): fixed cells inside, and at most two cells with an end point at
a or b. All cells have length between 1/m and 3/m. -/
theorem Dens.grid_patch (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) {K : ℝ}
    (hK : ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → (n*massErr f X l r)^2 ≤ K)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : 1/m ≤ b - a) :
    ∃ C, Patch (fun _ => True) a b C ∧
      lossOf f X C ≤ 9/m^2*(∫ x in a..b, g x ^ 2) + m/n^2*(cellErr f X m + 2*K) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hlt : a < b := by linarith [show 0 < 1/(m:ℝ) by positivity]
  let G := (Finset.range (m+1)).image fun j : ℕ => (j:ℝ)/m
  let E := insert a (insert b (G.filter fun x => a + 1/m ≤ x ∧ x ≤ b - 1/m))
  have hE (x) : x ∈ E ↔ x = a ∨ x = b ∨ (∃ j : ℕ, x = j/m) ∧ a+1/m ≤ x ∧ x ≤ b-1/m := by
    simp only [E, G, Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (h | h | ⟨⟨j, -, h⟩, h'⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨⟨j, h.symm⟩, h'⟩)
    · rintro (h | h | ⟨⟨j, h⟩, h'⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr ⟨⟨j, ?_, h.symm⟩, h'⟩)
        have h1 : (j:ℝ)/m ≤ 1 := by
          rw [← h]; linarith [h'.2, show 0 < 1/(m:ℝ) by positivity]
        rw [div_le_one hm'] at h1
        exact Nat.lt_succ_of_le (by exact_mod_cast h1)
  have hE' (x) (hx : x ∈ E) : a ≤ x ∧ x ≤ b := by
    have h0 : 0 < 1/(m:ℝ) := by positivity
    rcases (hE x).mp hx with rfl | rfl | ⟨-, h⟩
    · exact ⟨le_rfl, hlt.le⟩
    · exact ⟨hlt.le, le_rfl⟩
    · constructor <;> linarith [h.1, h.2]
  have hP := consec_patch ((hE a).mpr (.inl rfl)) ((hE b).mpr (.inr (.inl rfl))) hE'
  have step (i j : ℕ) (h : (i:ℝ)/m < j/m) : ((i+1:ℕ):ℝ)/m ≤ j/m := by
    rw [div_lt_div_iff_of_pos_right hm'] at h
    refine div_le_div_of_nonneg_right ?_ hm'.le
    exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast h) : i+1 ≤ j)
  have succ (i : ℕ) : ((i+1:ℕ):ℝ)/m = i/m + 1/m := by push_cast; ring
  have hlen (e) (he : e ∈ consec E) : 1/m ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3/m := by
    obtain ⟨h1, h2, h3, h4⟩ := mem_consec.mp he
    constructor
    · rcases (hE _).mp h1 with h5 | h5 | ⟨⟨i, h5⟩, h6⟩ <;>
        rcases (hE _).mp h2 with g5 | g5 | ⟨⟨j, g5⟩, g6⟩
      · linarith
      · rw [h5, g5]; exact hab
      · linarith [g6.1]
      · linarith
      · linarith
      · linarith [g6.2, show 0 < 1/(m:ℝ) by positivity]
      · linarith [h6.1, show 0 < 1/(m:ℝ) by positivity]
      · linarith [h6.2]
      · have := step i j (by rw [← h5, ← g5]; exact h3)
        rw [succ, ← h5, ← g5] at this; linarith
    · by_contra! hbig
      have h0 : 0 < 1/(m:ℝ) := by positivity
      have h3m : 3/(m:ℝ) = 3*(1/m) := by ring
      have ha1 := (hE' _ h1).1
      have hb1 := (hE' _ h2).2
      let j := ⌈(e.1+1/m)*m⌉₊
      have hj1 : e.1+1/m ≤ (j:ℝ)/m := by
        rw [le_div_iff₀ hm']; exact Nat.le_ceil _
      have hj2 : (j:ℝ)/m < e.1+2/m := by
        rw [div_lt_iff₀ hm']
        have := Nat.ceil_lt_add_one (show 0 ≤ (e.1+1/m)*m by
          have : 0 ≤ e.1 := ha.trans ha1
          positivity)
        refine this.trans_eq ?_
        field_simp; ring
      have h2m : 2/(m:ℝ) = 2*(1/m) := by ring
      have hj : (j:ℝ)/m ∈ E := (hE _).mpr (.inr (.inr ⟨⟨j, rfl⟩, by linarith, by linarith⟩))
      rcases h4 _ hj with h | h <;> linarith
  refine ⟨consec E, hP, ?_⟩
  have h1 (e) (he : e ∈ consec E) : binLossOf f X e.1 e.2 ≤
      9/m^2*(∫ x in e.1..e.2, g x ^ 2) + m/n^2*(n*massErr f X e.1 e.2)^2 := by
    obtain ⟨h2, h3⟩ := hlen e he
    have h4 := (hP.proper e he).2.1
    have h5 : 0 ≤ ∫ x in e.1..e.2, g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall h4.le fun _ => sq_nonneg _
    refine (hD.loss_le (X := X) h4).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_right ?_ h5
      calc (e.2-e.1)^2 ≤ (3/m)^2 := pow_le_pow_left₀ (by linarith) h3 2
        _ = 9/m^2 := by ring
    · rw [div_le_iff₀ (by linarith)]
      have h6 : 1 ≤ m*(e.2-e.1) := by
        have := mul_le_mul_of_nonneg_left h2 hm'.le
        rwa [mul_one_div_cancel hm'.ne'] at this
      calc massErr f X e.1 e.2 ^ 2 ≤ massErr f X e.1 e.2 ^ 2 * (m*(e.2-e.1)) :=
            le_mul_of_one_le_right (sq_nonneg _) h6
        _ = _ := by field_simp
  have h2 : ∑ e ∈ consec E, (n*massErr f X e.1 e.2)^2 ≤ cellErr f X m + 2*K := by
    let F (e : ℝ × ℝ) := (n*massErr f X e.1 e.2)^2
    let I := (Finset.range m).image fun j : ℕ => ((j:ℝ)/m, ((j+1:ℕ):ℝ)/m)
    have hF (e) : 0 ≤ F e := sq_nonneg _
    have hsub : consec E ⊆ I ∪ ((consec E).filter (·.1 = a) ∪ (consec E).filter (·.2 = b)) := by
      intro e he
      obtain ⟨h1, h2, h3, h4⟩ := mem_consec.mp he
      by_cases hea : e.1 = a
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hea⟩))
      by_cases heb : e.2 = b
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, heb⟩))
      refine Finset.mem_union_left _ ?_
      have hb1 := (hE' _ h2).2
      have ha1 := (hE' _ h1).1
      rcases (hE _).mp h1 with h5 | h5 | ⟨⟨i, h5⟩, h6⟩
      · exact (hea h5).elim
      · linarith
      rcases (hE _).mp h2 with g5 | g5 | ⟨⟨j, g5⟩, g6⟩
      · linarith
      · exact (heb g5).elim
      have h7 := step i j (by rw [← h5, ← g5]; exact h3)
      have h8 : ((i+1:ℕ):ℝ)/m ∈ E := by
        refine (hE _).mpr (.inr (.inr ⟨⟨i+1, rfl⟩, ?_, h7.trans (g5 ▸ g6.2)⟩))
        rw [succ, ← h5]; linarith [h6.1, show 0 < 1/(m:ℝ) by positivity]
      have h9 : e.2 = ((i+1:ℕ):ℝ)/m := by
        rcases h4 _ h8 with h | h
        · rw [succ, ← h5] at h; linarith [show 0 < 1/(m:ℝ) by positivity]
        · exact le_antisymm h (g5 ▸ h7)
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, Prod.ext h5.symm h9.symm⟩
      have h10 : ((i+1:ℕ):ℝ)/m ≤ 1 := by rw [← h9]; exact hb1.trans hb
      rw [div_le_one hm'] at h10
      exact Nat.lt_of_succ_le (by exact_mod_cast h10)
    have one (p : ℝ × ℝ → Prop) (hp : ∀ e ∈ consec E, ∀ d ∈ consec E, p e → p d → e = d) :
        ∑ e ∈ (consec E).filter p, F e ≤ K := by
      have hK0 : 0 ≤ K := (sq_nonneg _).trans (hK 0 0 le_rfl le_rfl zero_le_one)
      rcases ((consec E).filter p).eq_empty_or_nonempty with h | ⟨e, he⟩
      · rw [h, Finset.sum_empty]; exact hK0
      · have : (consec E).filter p = {e} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun d hd => ?_⟩
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
          obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hd
          exact hp _ g1 _ h1 g2 h2
        rw [this, Finset.sum_singleton]
        have h1 := hP.proper e (Finset.mem_filter.mp he).1
        exact hK _ _ (ha.trans h1.1) h1.2.1.le (h1.2.2.trans hb)
    have su (s t : Bins) : ∑ e ∈ s ∪ t, F e ≤ ∑ e ∈ s, F e + ∑ e ∈ t, F e := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hF e)
    have hI : ∑ e ∈ I, F e ≤ cellErr f X m := Finset.sum_image_le_of_nonneg (fun _ _ => hF _)
    have ha2 := one (·.1 = a) fun e he d hd h h' => by
      have h1 := (hP.proper e he).2.1
      have h2 := (hP.proper d hd).2.1
      rcases hP.sep e he d hd with h3 | h3 | h3
      · exact h3
      · linarith
      · linarith
    have hb2 := one (·.2 = b) fun e he d hd h h' => by
      have h1 := (hP.proper e he).2.1
      have h2 := (hP.proper d hd).2.1
      rcases hP.sep e he d hd with h3 | h3 | h3
      · exact h3
      · linarith
      · linarith
    have s1 := su I ((consec E).filter (·.1 = a) ∪ (consec E).filter (·.2 = b))
    have s2 := su ((consec E).filter (·.1 = a)) ((consec E).filter (·.2 = b))
    have s3 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hF e
    linarith
  calc lossOf f X (consec E) ≤ ∑ e ∈ consec E, (9/m^2*(∫ x in e.1..e.2, g x ^ 2) +
        m/n^2*(n*massErr f X e.1 e.2)^2) := Finset.sum_le_sum h1
    _ = 9/m^2*(∫ x in a..b, g x ^ 2) + m/n^2*∑ e ∈ consec E, (n*massErr f X e.1 e.2)^2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hP.sum_integral hlt.le (hD.sq a b)]
    _ ≤ _ := by gcongr

end OracleCount

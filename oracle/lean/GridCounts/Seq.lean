module

public import GridCounts.Join

/-! The bins of a grid partition in order, as a strictly increasing sequence
of grid indices, with the cumulative counts at the grid points. -/

open Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {m : ℕ} {g : ℕ → ℕ}

structure GridSeq (B : Bins) (G m : ℕ) (g : ℕ → ℕ) : Prop where
  zero : g 0 = 0
  last : g m = G
  lt : ∀ i < m, g i < g (i+1)
  mem : ∀ i < m, ((g i:ℝ)/G,(g (i+1):ℝ)/G) ∈ B
  all : ∀ e ∈ B, ∃ i < m, e = ((g i:ℝ)/G,(g (i+1):ℝ)/G)

private theorem next_bin (h : PartitionOn (OnGrid G) B) (hG : 0 < G) {a : ℕ} (ha : a < G)
    (hk : a = 0 ∨ ∃ e ∈ B, e.2 = (a:ℝ)/G) :
    ∃ b : ℕ, a < b ∧ b ≤ G ∧ ((a:ℝ)/G,(b:ℝ)/G) ∈ B := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have ha' : (a:ℝ)/G ∈ Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hG').mpr (by exact_mod_cast ha)⟩
  obtain ⟨e,he,hae⟩ := h.covers _ ha'
  have hl : e.1 = (a:ℝ)/G := by
    refine le_antisymm hae.1 (le_of_not_gt fun hlt => ?_)
    rcases hk with rfl|⟨f,hf,hfe⟩
    · have := (h.proper _ he).1
      simp only [Nat.cast_zero,zero_div] at hlt
      linarith
    · have hp := (h.proper _ hf).2.1
      rcases h.sep _ he _ hf with h'|h'|h'
      · rw [h',hfe] at hae; exact lt_irrefl _ hae.2
      · linarith [hae.2]
      · linarith
  obtain ⟨b,hb,hbe⟩ := (h.knots _ he).2
  refine ⟨b,?_,hb,?_⟩
  · have := (h.proper _ he).2.1
    rw [hl,hbe,div_lt_div_iff_of_pos_right hG'] at this
    exact_mod_cast this
  · rw [← hl,← hbe]; exact he

theorem PartitionOn.gridSeq (h : PartitionOn (OnGrid G) B) (hG : 0 < G) :
    ∃ m g, GridSeq B G m g := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let K (a : ℕ) := a = 0 ∨ ∃ e ∈ B, e.2 = (a:ℝ)/G
  have hnx (a : ℕ) : ∃ b : ℕ, (a < G ∧ K a) → a < b ∧ b ≤ G ∧ ((a:ℝ)/G,(b:ℝ)/G) ∈ B := by
    by_cases ha : a < G ∧ K a
    · obtain ⟨b,hb⟩ := next_bin h hG ha.1 ha.2
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h' => (ha h').elim⟩
  choose nx hnx using hnx
  let g : ℕ → ℕ := fun i => Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => if a < G then nx a else a) i
  have gs (i : ℕ) : g (i+1) = if g i < G then nx (g i) else g i := rfl
  have inv (i : ℕ) : K (g i) ∧ g i ≤ G := by
    induction i with
    | zero => exact ⟨.inl rfl,Nat.zero_le _⟩
    | succ i ih =>
      rw [gs]
      split
      · next hlt =>
        obtain ⟨_,hb,hm⟩ := hnx _ ⟨hlt,ih.1⟩
        exact ⟨.inr ⟨_,hm,rfl⟩,hb⟩
      · exact ih
  have hex : ∃ i, g i = G := by
    by_contra! hne
    have hlt (i : ℕ) : g i < G := lt_of_le_of_ne (inv i).2 (hne i)
    have hge (i : ℕ) : i ≤ g i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have h1 := (hnx _ ⟨hlt i,(inv i).1⟩).1
        rw [gs,ite_eq_left (hlt i)]
        omega
    exact absurd (hge G) (not_le.mpr (hlt G))
  let m := Nat.find hex
  have hlt (i : ℕ) (hi : i < m) : g i < G := lt_of_le_of_ne (inv i).2 (Nat.find_min hex hi)
  have hs (i : ℕ) (hi : i < m) := hnx _ ⟨hlt i hi,(inv i).1⟩
  have hgs (i : ℕ) (hi : i < m) : g (i+1) = nx (g i) := by rw [gs,ite_eq_left (hlt i hi)]
  refine ⟨m,g,rfl,Nat.find_spec hex,fun i hi => by rw [hgs i hi]; exact (hs i hi).1,
    fun i hi => by rw [hgs i hi]; exact (hs i hi).2.2,?_⟩
  intro e he
  obtain ⟨a,ha,hae⟩ := (h.knots _ he).1
  have hp := h.proper _ he
  have haG : a < G := by
    have h1 : (a:ℝ)/G < 1 := by rw [← hae]; exact hp.2.1.trans_le hp.2.2
    rw [div_lt_one hG'] at h1
    exact_mod_cast h1
  have hm : g m = G := Nat.find_spec hex
  have hf : ∃ i, a < g i := ⟨m,by rw [hm]; exact haG⟩
  let j := Nat.find hf
  have hj : a < g j := Nat.find_spec hf
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hj
    exact (Nat.not_lt_zero _ hj)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
  have hia : g i ≤ a := le_of_not_gt (Nat.find_min hf (by omega : i < j))
  have him : i < m := by
    by_contra! hmi
    have : m < j := by omega
    have := Nat.find_min hf this
    rw [hm] at this
    exact this haG
  refine ⟨i,him,?_⟩
  have hb := (hs i him).2.2
  rw [← hgs i him] at hb
  have h1 : (g i:ℝ)/G ≤ e.1 := by
    rw [hae]; exact div_le_div_of_nonneg_right (by exact_mod_cast hia) hG'.le
  have h2 : e.1 < (g (i+1):ℝ)/G := by
    rw [hae,div_lt_div_iff_of_pos_right hG']
    have : a < g (i+1) := by rw [hi] at hj; exact hj
    exact_mod_cast this
  rcases h.sep _ he _ hb with h'|h'|h'
  · exact h'
  · simp only at h'
    linarith [hp.2.1]
  · simp only at h'
    linarith

theorem GridSeq.lt_of_lt (s : GridSeq B G m g) {i j : ℕ} (hij : i < j) (hj : j ≤ m) : g i < g j := by
  induction j, hij using Nat.le_induction with
  | base => exact s.lt i hj
  | succ k hk ih => exact (ih (by omega)).trans (s.lt k hj)

theorem GridSeq.le_of_le (s : GridSeq B G m g) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : g i ≤ g j := by
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (s.lt_of_lt h hj).le

theorem GridSeq.pos (s : GridSeq B G m g) (hG : 0 < G) : 0 < m := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have := s.last
  rw [h,s.zero] at this
  omega

theorem GridSeq.occupied_le (s : GridSeq B G m g) (X : Fin n → ℝ) : occupied X B ≤ m := by
  have hsub : B ⊆ (Finset.range m).image fun i => ((g i:ℝ)/G,(g (i+1):ℝ)/G) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := s.all e he
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (Finset.card_range m).le))

theorem GridSeq.le (s : GridSeq B G m g) : m ≤ G := by
  have h (i : ℕ) (hi : i ≤ m) : i ≤ g i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := ih (by omega); have := s.lt i hi; omega
  exact (h m le_rfl).trans s.last.le

/-- Observations strictly to the left of a grid point. -/
def gridCum (X : Fin n → ℝ) (G a : ℕ) : ℕ := (Finset.univ.filter fun i => X i < (a:ℝ)/G).card

theorem gridCum_mono (X : Fin n → ℝ) (G : ℕ) : Monotone (gridCum X G) := by
  intro a b hab
  apply Finset.card_le_card
  intro i hi
  have := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,this.trans_le
    (div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg G))⟩

theorem gridCum_le (X : Fin n → ℝ) (G a : ℕ) : gridCum X G a ≤ n :=
  (Finset.card_le_univ _).trans (Fintype.card_fin n).le

theorem leftCDF_gridCum (X : Fin n → ℝ) (G a : ℕ) : leftCDF X ((a:ℝ)/G) = (gridCum X G a:ℝ)/n := by
  simp [leftCDF,gridCum,Finset.sum_boole]

theorem grid_mass (X : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) :
    sampleMass X ((a:ℝ)/G) ((b:ℝ)/G) = ((gridCum X G b:ℝ) - gridCum X G a)/n := by
  rw [sampleMass_eq X (div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg G)),
    leftCDF_gridCum,leftCDF_gridCum,sub_div]

/-- Merging gain in integers. The two strict cases of the profitable strip. -/
theorem grid_gain (X : Fin n → ℝ) (hn : 0 < n) (hG : 0 < G) {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    let q : ℝ := (b:ℝ)-a
    let q' : ℝ := (c:ℝ)-b
    let r : ℝ := ((gridCum X G c:ℝ)-gridCum X G b)*q - ((gridCum X G b:ℝ)-gridCum X G a)*q'
    (0 < sampleGain X ((a:ℝ)/G) ((b:ℝ)/G) ((c:ℝ)/G) ↔ 0 < r ∧ r < (n:ℝ)/G^2*q*q'*(q+q')) ∧
    (0 ≤ sampleGain X ((a:ℝ)/G) ((b:ℝ)/G) ((c:ℝ)/G) ↔ 0 ≤ r ∧ r ≤ (n:ℝ)/G^2*q*q'*(q+q')) := by
  intro q q' r
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq : 0 < q := by unfold q; exact sub_pos.mpr (by exact_mod_cast hab)
  have hq' : 0 < q' := by unfold q'; exact sub_pos.mpr (by exact_mod_cast hbc)
  have h1 : (a:ℝ)/G < (b:ℝ)/G := div_lt_div_of_pos_right (by exact_mod_cast hab) hG'
  have h2 : (b:ℝ)/G < (c:ℝ)/G := div_lt_div_of_pos_right (by exact_mod_cast hbc) hG'
  have hz : fittedCDF X ((a:ℝ)/G) ((c:ℝ)/G) ((b:ℝ)/G) - leftCDF X ((b:ℝ)/G) = r/(n*(q+q')) := by
    rw [fittedCDF,sampleHeight,grid_mass X (hab.trans hbc).le,leftCDF_gridCum,leftCDF_gridCum]
    have hs : (c:ℝ)-a ≠ 0 := by
      have : (c:ℝ)-a = q+q' := by unfold q q'; ring
      rw [this]; positivity
    have hs' : q+q' = (c:ℝ)-a := by unfold q q'; ring
    rw [hs']
    rw [← sub_div,← sub_div]
    field_simp
    unfold r q q'
    ring
  have ha : (b:ℝ)/G - (a:ℝ)/G = q/G := by rw [← sub_div]
  have hb : (c:ℝ)/G - (b:ℝ)/G = q'/G := by rw [← sub_div]
  rw [sampleGain_eq X h1 h2,hz,ha,hb]
  have hw : 0 < q+q' := by positivity
  have eq : r/(n*(q+q')) < q/G*(q'/G) ↔ r < (n:ℝ)/G^2*q*q'*(q+q') := by
    rw [div_lt_iff₀ (by positivity)]
    rw [show q/G*(q'/G)*(n*(q+q')) = (n:ℝ)/G^2*q*q'*(q+q') by field_simp]
  have eq' : r/(n*(q+q')) ≤ q/G*(q'/G) ↔ r ≤ (n:ℝ)/G^2*q*q'*(q+q') := by
    rw [div_le_iff₀ (by positivity)]
    rw [show q/G*(q'/G)*(n*(q+q')) = (n:ℝ)/G^2*q*q'*(q+q') by field_simp]
  constructor
  · rw [gain_pos_iff (by positivity) (by positivity),eq,div_pos_iff_of_pos_right (by positivity)]
  · have hw' : (0:ℝ) < n*(q+q') := by positivity
    have e0 : 0 ≤ r ↔ 0 ≤ r/(n*(q+q')) :=
      ⟨fun h => div_nonneg h hw'.le,fun h => by have := mul_nonneg h hw'.le; rwa [div_mul_cancel₀ _ hw'.ne'] at this⟩
    rw [← eq',e0]
    set z := r/(n*(q+q'))
    set u := q/G*(q'/G) with hu
    have hu0 : 0 < u := by positivity
    have hd : gain (q/G) (q'/G) z = ((q/G+q'/G)/u) * (z*(u-z)) := by
      rw [gain,← hu]; field_simp
    have hd0 : 0 < (q/G+q'/G)/u := by positivity
    rw [hd,mul_nonneg_iff_of_pos_left hd0,mul_nonneg_iff]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,by linarith [h.2]⟩
      · constructor <;> linarith [h.1,h.2]
    · exact fun h => .inl ⟨h.1,by linarith [h.2]⟩

end OracleCount

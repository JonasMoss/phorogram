module

public import SharpCount.Basic
public import Count.Mass

/-! Lemma 5, step 2, formula (3.3). The path spends little time very close to a curve of energy
at most one. Between two jumps the path falls with slope 1/ε. So one passage through a tube of
radius r takes time O(rε), unless the curve falls as fast as the path, which costs energy. Each
passage uses a fixed share of the tube mass at radius 2ε, so there are at most O(Q/ε) of them. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {ε r Q x y p : ℝ} {s : Finset ℝ} {u : ℝ → ℝ}

/-- The times whose last earlier jump is p. For p = 0 also the times before all jumps. -/
def jumpGap (s : Finset ℝ) (p : ℝ) : Set ℝ := {t | p < t ∧ ∀ q ∈ s, q < t → q ≤ p}

theorem jumpGap_step (hx : x ∈ jumpGap s p) (hy : y ∈ jumpGap s p) (h : x ≤ y) (ε : ℝ) :
    preState ε s y = preState ε s x - (y-x)/ε := by
  have : ∑ q ∈ s, (if q < y then (1:ℝ) else 0) = ∑ q ∈ s, (if q < x then (1:ℝ) else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases h1 : q < x
    · rw [ite_eq_left h1, ite_eq_left (h1.trans_le h)]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ((hy.2 q hq h2).trans_lt hx.1)]
  unfold preState
  rw [this]; ring

theorem jumpGap_first (hp : p ∈ s) (hy : y ∈ jumpGap s p) (ε : ℝ) :
    preState ε s y = preState ε s p + ε - (y-p)/ε := by
  have h1 : postState ε s p = preState ε s p + ε := by rw [postState_eq, ite_eq_left hp]
  have : ∑ q ∈ s, (if q < y then (1:ℝ) else 0) = ∑ q ∈ s, (if q ≤ p then (1:ℝ) else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases h1 : q ≤ p
    · rw [ite_eq_left h1, ite_eq_left (h1.trans_lt hy.1)]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hy.2 q hq h2)]
  rw [← h1]
  unfold preState postState
  rw [this]; ring

theorem jumpGap_ordered (hx : x ∈ jumpGap s p) {q : ℝ} (hq : q ∈ s) (h : p < q) : x ≤ q := by
  by_contra! hn
  exact (hx.2 q hq hn).not_gt h

theorem jumpGap_cover (s : Finset ℝ) (hx : 0 < x) :
    ∃ p ∈ insert 0 s, x ∈ jumpGap s p := by
  let S := (insert 0 s).filter (· < x)
  have hS : S.Nonempty := ⟨0, by simp [S, hx]⟩
  have hm := Finset.max'_mem S hS
  refine ⟨S.max' hS, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, fun q hq h => ?_⟩
  exact Finset.le_max' S q (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hq, h⟩)

/-- A curve of energy one moves by at most half the drift plus ε/2. -/
theorem unit_increment (hu : HasEnergyOn u 0 1 1) (he : 0 < ε) (hx : 0 ≤ x) (h : x ≤ y)
    (hy : y ≤ 1) : |u y - u x| ≤ (y-x)/(2*ε) + ε/2 := by
  have h1 := hu.oscillation_sq (x := x) (y := y) ⟨hx, h.trans hy⟩ ⟨hx.trans h, hy⟩
  rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)] at h1
  have h2 : (y-x)/(2*ε) + ε/2 = ((y-x) + ε^2)/(2*ε) := by field_simp
  rw [h2, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|u y - u x| - ε), abs_nonneg (u y - u x)]

/-- One gap that meets the narrow tube has mass at least ε²/4 in the tube of radius 2ε. -/
theorem gap_mass (hu : HasEnergyOn u 0 1 1) (he : 0 < ε) (hr : r ≤ ε/2)
    (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (hp : p ∈ s) (hx : x ∈ jumpGap s p) (hx1 : x ≤ 1)
    (h : |preState ε s x - u x| ≤ r) :
    |preState ε s p - u p| ≤ 2*ε ∨
      Ioc (x - ε^2/4) x ⊆ jumpGap s p ∩ timeTubeSet (preState ε s) u (2*ε) := by
  have h0 := abs_le.mp h
  have hp0 := (hs p hp).1
  rcases le_or_gt (x-p) (ε^2) with hl | hl
  · left
    have h1 := jumpGap_first hp hx ε
    have h2 := abs_le.mp (unit_increment hu he hp0 hx.1.le hx1)
    have h3 : (x-p)/(2*ε) = (x-p)/ε/2 := by field_simp
    have h4 : (x-p)/ε ≤ ε := (div_le_iff₀ he).mpr (by linarith [sq ε])
    have h5 : 0 ≤ (x-p)/ε := div_nonneg (sub_nonneg.mpr hx.1.le) he.le
    rw [h3] at h2
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]
  · right
    intro t ht
    have htp : p < t := by linarith [ht.1, sq_nonneg ε]
    have hg : t ∈ jumpGap s p := ⟨htp, fun q hq h => hx.2 q hq (h.trans_le ht.2)⟩
    refine ⟨hg, ⟨hp0.trans_lt htp, ht.2.trans hx1⟩, ?_⟩
    have h1 := jumpGap_step hg hx ht.2 ε
    have h2 := abs_le.mp (unit_increment hu he (hp0.trans htp.le) ht.2 hx1)
    have h3 : (x-t)/(2*ε) = (x-t)/ε/2 := by field_simp
    have h4 : (x-t)/ε ≤ ε/4 := (div_le_iff₀ he).mpr (by linarith [sq ε, ht.1])
    have h5 : 0 ≤ (x-t)/ε := div_nonneg (sub_nonneg.mpr ht.2) he.le
    rw [h3] at h2
    change |preState ε s t - u t| ≤ 2*ε
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]

theorem jumpGap_disjoint {q : ℝ} (hp : p ∈ s) (hq : q ∈ s) (h : p ≠ q) :
    Disjoint (jumpGap s p) (jumpGap s q) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne h with h | h
  · exact (jumpGap_ordered hx hq h).not_gt hy.1
  · exact (jumpGap_ordered hy hp h).not_gt hx.1

/-- The number of passages. -/
theorem passage_count (hu : HasEnergyOn u 0 1 1) (he : 0 < ε) (hr : r ≤ ε/2)
    (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (hQ : tubeMass ε s u (2*ε) ≤ Q * (2*ε)) :
    ((s.filter fun p => (jumpGap s p ∩ timeTubeSet (preState ε s) u r).Nonempty).card : ℝ) ≤
      8*Q/ε := by
  let N := s.filter fun p => (jumpGap s p ∩ timeTubeSet (preState ε s) u r).Nonempty
  let T := timeTubeSet (preState ε s) u (2*ε)
  have hN (p : ℝ) (hp : p ∈ N) : |preState ε s p - u p| ≤ 2*ε ∨
      ∃ x, Ioc (x - ε^2/4) x ⊆ jumpGap s p ∩ T := by
    obtain ⟨h1, x, h2, h3⟩ := Finset.mem_filter.mp hp
    exact (gap_mass hu he hr hs h1 h2 h3.1.2 h3.2).imp id fun h => ⟨x, h⟩
  let A := N.filter fun p => |preState ε s p - u p| ≤ 2*ε
  let B := N.filter fun p => ¬ |preState ε s p - u p| ≤ 2*ε
  have hB (p : ℝ) : ∃ x, p ∈ B → Ioc (x - ε^2/4) x ⊆ jumpGap s p ∩ T := by
    by_cases h : p ∈ B
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      obtain ⟨x, hx⟩ := (hN p h1).resolve_left h2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose X hX using hB
  have hBs (p : ℝ) (hp : p ∈ B) : p ∈ s :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have h1 : (B.card : ℝ) * (ε^2/4) ≤ volume.real T := by
    have hd : PairwiseDisjoint (B : Set ℝ) fun p => Ioc (X p - ε^2/4) (X p) := by
      intro p hp q hq hpq
      exact (jumpGap_disjoint (hBs p hp) (hBs q hq) hpq).mono
        ((hX p hp).trans inter_subset_left) ((hX q hq).trans inter_subset_left)
    have h2 := measureReal_mono (μ := volume)
      (iUnion₂_subset fun p hp => (hX p hp).trans inter_subset_right :
        ⋃ p ∈ B, Ioc (X p - ε^2/4) (X p) ⊆ T) (timeTubeSet_finite _ _ _).ne
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc)] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [volume_real_Ioc, max_eq_left] <;> nlinarith [sq_nonneg ε]
  have h2 : (A.card : ℝ) * ε^2 ≤
      ∑ t ∈ s, if |preState ε s t - u t| ≤ 2*ε then ε^2 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have h3 : (N.card : ℝ) = A.card + B.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := N) _).symm
  change (N.card : ℝ) ≤ _
  rw [h3, le_div_iff₀ he]
  unfold tubeMass at hQ
  have h4 : ((A.card:ℝ) + B.card) * ε * ε ≤ 8 * Q * ε := by
    have : 0 ≤ (A.card : ℝ) * ε^2 := by positivity
    nlinarith
  exact le_of_mul_le_mul_right h4 he

/-- The time of one passage. The energy term pays for steep pieces of the curve. -/
theorem passage_length (he : 0 < ε) (hr : 0 ≤ r) (p : ℝ) :
    ∃ a b : ℝ, volume.real (jumpGap s p ∩ timeTubeSet (preState ε s) u r) ≤ 8*r*ε ∨
      (a ∈ jumpGap s p ∩ Ioc 0 1 ∧ b ∈ jumpGap s p ∩ Ioc 0 1 ∧ a < b ∧
        volume.real (jumpGap s p ∩ timeTubeSet (preState ε s) u r) ≤
          8*ε^2 * ((u b - u a)^2/(b-a))) := by
  let W := jumpGap s p ∩ timeTubeSet (preState ε s) u r
  rcases le_or_gt (volume.real W) (8*r*ε) with h | h
  · exact ⟨0, 0, Or.inl h⟩
  let L := volume.real W
  have hL : 0 < L := lt_of_le_of_lt (by positivity) h
  have hbd : Bornology.IsBounded W :=
    (Metric.isBounded_Ioc 0 1).subset fun t ht => ht.2.1
  obtain ⟨a, ha, b, hb, hab, hl⟩ : ∃ a ∈ W, ∃ b ∈ W, a < b ∧ L/2 < b - a := by
    by_contra! hn
    have h1 : Metric.diam W ≤ L/2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
      rw [Real.dist_eq]
      rcases lt_trichotomy x y with h | h | h
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h)]; exact hn x hx y hy h
      · rw [h, sub_self, abs_zero]; positivity
      · rw [abs_of_pos (sub_pos.mpr h)]; exact hn y hy x hx h
    have h2 : L ≤ Metric.diam W := by
      refine ENNReal.toReal_mono hbd.ediam_ne_top (Real.volume_le_diam W)
    linarith
  refine ⟨a, b, Or.inr ⟨⟨ha.1, ha.2.1⟩, ⟨hb.1, hb.2.1⟩, hab, ?_⟩⟩
  have h1 := jumpGap_step ha.1 hb.1 hab.le ε
  have h2 := abs_le.mp (show |preState ε s a - u a| ≤ r from ha.2.2)
  have h3 := abs_le.mp (show |preState ε s b - u b| ≤ r from hb.2.2)
  have hd : 0 < b - a := sub_pos.mpr hab
  have h4 : (b-a)/(2*ε) ≤ -(u b - u a) := by
    have h5 : 2*r ≤ (b-a)/(2*ε) := by
      rw [le_div_iff₀ (by positivity)]; change 8*r*ε < L at h; linarith
    have h6 : (b-a)/ε = (b-a)/(2*ε) + (b-a)/(2*ε) := by field_simp; ring
    linarith [h2.1, h2.2, h3.1, h3.2]
  have h7 : (b-a)/(4*ε^2) ≤ (u b - u a)^2/(b-a) := by
    rw [le_div_iff₀ hd]
    have := pow_le_pow_left₀ (by positivity) h4 2
    calc _ = ((b-a)/(2*ε))^2 := by field_simp; ring
      _ ≤ _ := this
      _ = _ := by ring
  calc L ≤ 2*(b-a) := by linarith
    _ = 8*ε^2 * ((b-a)/(4*ε^2)) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- Formula (3.3): the time spent within r of the curve. -/
theorem passage_time (hu : HasEnergyOn u 0 1 1) (he : 0 < ε) (hr0 : 0 ≤ r) (hr : r ≤ ε/2)
    (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (hQ : tubeMass ε s u (2*ε) ≤ Q * (2*ε)) :
    volume.real (timeTubeSet (preState ε s) u r) ≤ 64*Q*r + 8*r*ε + 8*ε^2 := by
  let W (p : ℝ) := jumpGap s p ∩ timeTubeSet (preState ε s) u r
  choose a b hab using fun p => passage_length (s := s) (u := u) he hr0 p
  let S := insert 0 s
  let E := S.filter fun p => ¬ volume.real (W p) ≤ 8*r*ε
  let N := S.filter fun p => (W p).Nonempty
  have hE (p : ℝ) (hp : p ∈ E) := (hab p).resolve_left (Finset.mem_filter.mp hp).2
  have h1 : volume.real (timeTubeSet (preState ε s) u r) ≤ ∑ p ∈ S, volume.real (W p) := by
    refine (measureReal_mono ?_ ?_).trans (measureReal_biUnion_finset_le _ _)
    · intro t ht
      obtain ⟨p, hp, hp'⟩ := jumpGap_cover s ht.1.1
      exact mem_iUnion₂.mpr ⟨p, hp, hp', ht⟩
    · refine ((measure_biUnion_finset_le _ _).trans_lt ?_).ne
      exact ENNReal.sum_lt_top.mpr fun p _ =>
        (measure_mono inter_subset_right).trans_lt (timeTubeSet_finite _ _ _)
  have h2 (p : ℝ) (_ : p ∈ S) : volume.real (W p) ≤ (if (W p).Nonempty then 8*r*ε else 0) +
      if ¬ volume.real (W p) ≤ 8*r*ε then 8*ε^2 * ((u (b p) - u (a p))^2/(b p - a p)) else 0 := by
    have h0 : 0 ≤ 8*r*ε := by positivity
    split_ifs with h3 h4 h4
    · linarith
    · have := ((hab p).resolve_left h4).2.2.2
      change volume.real (W p) ≤ _ at this
      linarith
    · rw [not_nonempty_iff_eq_empty.mp h3]; simp
    · rw [not_nonempty_iff_eq_empty.mp h3] at h4; simp at h4; linarith
  have h3 : ∑ p ∈ E, (u (b p) - u (a p))^2/(b p - a p) ≤ 1 := by
    rw [← Finset.sum_coe_sort]
    refine hu.bound (s := fun p : ↥E => a p) (t := fun p => b p) ⟨?_, ?_, ?_, ?_⟩
    · exact fun p => (hE p p.2).1.2.1.le
    · exact fun p => (hE p p.2).2.2.1
    · exact fun p => (hE p p.2).2.1.2.2
    · intro p q hpq
      have hmem (p : ℝ) (hp : p ∈ E) := Finset.mem_insert.mp (Finset.mem_filter.mp hp).1
      have hs0 (p : ℝ) (hp : p ∈ E) : 0 ≤ p := by
        rcases hmem p hp with h | h
        · exact h.ge
        · exact (hs p h).1
      have key (p q : ℝ) (hp : p ∈ E) (hq : q ∈ E) (h : p < q) : b p ≤ a q := by
        have hq' : q ∈ s := (hmem q hq).resolve_left ((hs0 p hp).trans_lt h).ne'
        exact (jumpGap_ordered (hE p hp).2.1.1 hq' h).trans (hE q hq).1.1.1.le
      rcases lt_or_gt_of_ne (fun h => hpq (Subtype.ext h) : (p:ℝ) ≠ q) with h | h
      · exact Or.inl (key p q p.2 q.2 h)
      · exact Or.inr (key q p q.2 p.2 h)
  have h4 : (N.card : ℝ) ≤ 8*Q/ε + 1 := by
    have h5 : N.card ≤ (s.filter fun p => (W p).Nonempty).card + 1 := by
      refine (Finset.card_le_card ?_).trans (Finset.card_insert_le 0 _)
      intro p hp
      obtain ⟨h6, h7⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_insert.mp h6 with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h, h7⟩)
    have h6 : (N.card : ℝ) ≤ ((s.filter fun p => (W p).Nonempty).card : ℝ) + 1 := by
      exact_mod_cast h5
    linarith [passage_count hu he hr hs hQ]
  refine h1.trans ((Finset.sum_le_sum h2).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 8*r*ε)
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 8*ε^2)
  have h7 : (8*Q/ε + 1) * (8*r*ε) = 64*Q*r + 8*r*ε := by field_simp; ring
  change (N.card : ℝ) * _ + 8*ε^2 * ∑ p ∈ E, _ ≤ _
  linarith

end OracleCount.SharpCount

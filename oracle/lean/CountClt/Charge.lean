module

public import Count.JointTube
public import Count.WindowKnot
public import Mathlib.Tactic

/-! # Up-crossings of any curve, in the time of any law

`UpSet` lists observations that start a bin. Each has a left knot, at or before the observation, and
the curve meets the centred count there. An observation at the knot may belong to either side, so
marked partitions are included. The rate r is a number, not the size of the sample.
`UpSet.charge` bounds the number of these observations in a window of energy at most one. -/

open MeasureTheory Set OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.CLT

variable {ε Q : ℝ} {τ : Finset ℝ} {u : ℝ → ℝ} {s : Finset ℝ} {T L : ℝ → ℝ}

/-- If the path is far from the curve at the end of a gap, then the gap costs time in the tube or
variation of the curve. -/
theorem gap_exit {a t : ℝ} (he : 0 < ε) (hu : HasEnergyOn u 0 1 1) (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ 1) (hz : preState ε τ t + (t-a)/ε = u a) (hgap : ∀ x ∈ τ, x < t → x ≤ a)
    (hf : ε < |preState ε τ t - u t|) :
    ∃ y ∈ Ioc a t, ε ≤
      (∫ x in a..y, if |preState ε τ x - u x| ≤ ε then (1:ℝ) else 0) / ε + |u y - u a| := by
  have hat' : a < t := hat.lt_of_ne fun h => by
    subst h
    rw [← hz] at hf
    simp only [sub_self, zero_div, add_zero, abs_zero] at hf
    exact he.not_gt hf
  let φ (x : ℝ) := u a - (x-a)/ε
  have hline (x : ℝ) (hx : x ∈ Ioc a t) : preState ε τ x = φ x := by
    have eq (z : ℝ) (hz : z ∈ τ) : z < x ↔ z < t :=
      ⟨fun h => h.trans_le hx.2, fun h => (hgap z hz h).trans_lt hx.1⟩
    unfold φ
    rw [← hz, preState, preState]
    rw [Finset.sum_congr rfl (fun z hz => if_congr (eq z hz) rfl rfl)]
    ring
  let E := {x | x ∈ Icc a t ∧ ε ≤ |φ x - u x|}
  have hcE : IsClosed E := isClosed_Icc.isClosed_le continuousOn_const
    (((show Continuous φ by unfold φ; fun_prop).continuousOn).sub
      (hu.continuousOn.mono (Icc_subset_Icc ha ht))).abs
  obtain ⟨y, hy⟩ := (isCompact_Icc.of_isClosed_subset hcE
    (show E ⊆ Icc a t from fun _ h => h.1)).exists_isLeast
      ⟨t, ⟨hat, le_rfl⟩, by rw [← hline t ⟨hat', le_rfl⟩]; exact hf.le⟩
  have hy' : a < y := hy.1.1.1.lt_of_ne fun h => by
    have h0 := hy.1.2
    simp only [← h, φ, sub_self, zero_div, sub_zero, abs_zero] at h0
    exact he.not_ge h0
  refine ⟨y, ⟨hy', hy.1.1.2⟩, ?_⟩
  have hi : EqOn (fun x => if |preState ε τ x - u x| ≤ ε then (1:ℝ) else 0)
      (fun _ => 1) (uIoo a y) := by
    rw [uIoo_of_le hy'.le]
    intro x hx
    apply ite_eq_left
    rw [hline x ⟨hx.1, hx.2.le.trans hy.1.1.2⟩]
    exact le_of_not_gt fun h => hx.2.not_ge (hy.2
      (show x ∈ E from ⟨⟨hx.1.le, hx.2.le.trans hy.1.1.2⟩, h.le⟩))
  rw [intervalIntegral.integral_congr_uIoo hi, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]
  refine hy.1.2.trans ((abs_sub_le _ (u a) _).trans ?_)
  rw [show φ y - u a = -((y-a)/ε) by unfold φ; ring, abs_neg,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hy'.le) he.le), abs_sub_comm (u a)]

/-- `leaf_charge` for gaps that may have a jump at their left end. -/
theorem gap_charge (he : 0 < ε) (hu : HasEnergyOn u 0 1 1) (hq : tubeMass ε τ u ε ≤ Q*ε)
    (hi : InjOn T s) (hs : ∀ t ∈ s, T t ∈ τ) (hr : ∀ t ∈ s, T t ≤ 1)
    (hl : ∀ t ∈ s, 0 ≤ L t ∧ L t ≤ T t) (hd : ∀ t ∈ s, ∀ t' ∈ s, T t < T t' → T t ≤ L t')
    (hz : ∀ t ∈ s, preState ε τ (T t) + (T t - L t)/ε = u (L t))
    (hgap : ∀ t ∈ s, ∀ x ∈ τ, x < T t → x ≤ L t) : (s.card:ℝ) * ε ≤ Q + 1 := by
  let p := fun t => |preState ε τ t - u t| ≤ ε
  let far := s.filter fun t => ¬ p (T t)
  let H := fun x => if |preState ε τ x - u x| ≤ ε then (1:ℝ) else 0
  have mem (t : ↥far) : t.val ∈ s := (Finset.mem_filter.mp t.property).1
  have exits (t : ↥far) : ∃ y ∈ Ioc (L t.val) (T t.val),
      ε ≤ (∫ x in L t.val..y, H x) / ε + |u y - u (L t.val)| :=
    gap_exit he hu (hl _ (mem t)).1 (hl _ (mem t)).2 (hr _ (mem t))
      (hz _ (mem t)) (hgap _ (mem t)) (lt_of_not_ge (Finset.mem_filter.mp t.property).2)
  choose y hy hc using exits
  have dis : DisjointIntervals 0 1 (fun t : ↥far => L t.val) y := by
    refine ⟨fun t => (hl _ (mem t)).1, fun t => (hy t).1,
      fun t => (hy t).2.trans (hr _ (mem t)), ?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne (show T i.val ≠ T j.val from fun h =>
      hij (Subtype.ext (hi (mem i) (mem j) h))) with h | h
    · exact Or.inl ((hy i).2.trans (hd _ (mem i) _ (mem j) h))
    · exact Or.inr ((hy j).2.trans (hd _ (mem j) _ (mem i) h))
  have htime := dis.sum_integral_le zero_le_one (g := H) (tubeTime_integral hu ε ε τ).1
    (fun x => by unfold H; split <;> positivity)
  have hvar := hu.variation dis
  rw [Real.sqrt_one] at hvar
  have hfar : (far.card:ℝ)*ε ≤ (∫ x in (0:ℝ)..1, H x) / ε + 1 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.sum_div] at h
    exact h.trans (add_le_add (div_le_div_of_nonneg_right htime he.le) hvar)
  have hnear : ((s.filter fun t => p (T t)).card:ℝ) ≤ (τ.filter p).card := by
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn T (fun t ht => ?_) fun t ht t' ht' h =>
      hi (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht').1 h)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs _ h1, h2⟩
  have hcard : (s.card:ℝ) = (s.filter fun t => p (T t)).card + (far.card:ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) fun t => p (T t)).symm
  rw [tubeMass_formula hu] at hq
  change (∫ x in (0:ℝ)..1, H x) + ε^2 * ((τ.filter p).card:ℝ) ≤ Q * ε at hq
  rw [hcard, add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hnear he.le) hfar).trans ?_
  rw [← add_assoc, add_le_add_iff_right]
  field_simp
  linarith only [hq]

/-! ### Any time and any rate -/

/-- The configuration in the time G. -/
def mapBatch (G : ℝ → ℝ) (w : Batch) : Batch := ⟨w.1, fun i => G (w.2 i)⟩

/-- Observations t with a left knot l t, where the curve v in the time G meets the centred count.
Only the knots after time a have to be on the curve. -/
structure UpSet (G : ℝ → ℝ) (r c : ℝ) (w : Batch) (v : ℝ → ℝ) (a : ℝ) (s : Finset ℝ)
    (l : ℝ → ℝ) : Prop where
  sample : ∀ t ∈ s, ∃ i, w.2 i = t
  left : ∀ t ∈ s, l t ≤ t
  order : ∀ t ∈ s, ∀ y ∈ s, t < y → t ≤ l y
  gap : ∀ t ∈ s, ∀ i, w.2 i < t → w.2 i ≤ l t
  knot : ∀ t ∈ s, a < G (l t) → √r * v (G (l t)) = before w t - r * G (l t) + c

variable {G v l : ℝ → ℝ} {r c a a' b K : ℝ} {w : Batch}

theorem UpSet.mono (h : UpSet G r c w v a s l) (ha : a ≤ a') {s' : Finset ℝ} (hs : s' ⊆ s) :
    UpSet G r c w v a' s' l :=
  ⟨fun t ht => h.sample t (hs ht), fun t ht => h.left t (hs ht),
    fun t ht y hy => h.order t (hs ht) y (hs hy), fun t ht => h.gap t (hs ht),
    fun t ht h1 => h.knot t (hs ht) (ha.trans_lt h1)⟩

/-- The observations of s with time in S. -/
def upsIn (G : ℝ → ℝ) (s : Finset ℝ) (S : Set ℝ) : Finset ℝ := s.filter fun t => G t ∈ S

theorem mem_upsIn {G : ℝ → ℝ} {s : Finset ℝ} {S : Set ℝ} {t : ℝ} :
    t ∈ upsIn G s S ↔ t ∈ s ∧ G t ∈ S := Finset.mem_filter

theorem UpSet.injOn (h : UpSet G r c w v a s l) (hw : Function.Injective (mapBatch G w).2) :
    InjOn G s := by
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := h.sample x hx
  obtain ⟨j, rfl⟩ := h.sample y hy
  rw [hw hxy]

theorem UpSet.count_le (h : UpSet G r c w v a s l) (S : Set ℝ) :
    (upsIn G s S).card ≤ countIn S (mapBatch G w) := by
  have h1 : countIn S (mapBatch G w) = (Finset.univ.filter fun i => G (w.2 i) ∈ S).card := by
    unfold countIn mapBatch
    rw [Finset.card_filter]
  rw [h1]
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := w.2))
  intro x hx
  obtain ⟨hs, hr⟩ := Finset.mem_filter.mp hx
  obtain ⟨i, rfl⟩ := h.sample x hs
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩

/-- At most one of the observations in a window has its left knot before the window. -/
theorem UpSet.straddler (h : UpSet G r c w v a s l) (hG : Monotone G) (b : ℝ) :
    (upsIn G s (Ioc a (a+b))).card ≤
      ((upsIn G s (Ioc a (a+b))).filter fun x => a < G (l x)).card + 1 := by
  let S := upsIn G s (Ioc a (a+b))
  have hc : (S.filter fun x => ¬ a < G (l x)).card ≤ 1 := by
    have hle {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hf : ¬ a < G (l y)) : y ≤ x := by
      obtain ⟨hs, hr⟩ := mem_upsIn.mp hx
      exact le_of_not_gt fun hxy =>
        hf (hr.1.trans_le (hG (h.order _ hs _ (mem_upsIn.mp hy).1 hxy)))
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
    exact le_antisymm (hle hy hx hx') (hle hx hy hy')
  exact (Finset.card_filter_add_card_filter_not (s := S) (fun x => a < G (l x))).symm.le.trans
    (Nat.add_le_add_left hc _)

/-- The path of a window at an observation. -/
theorem window_state (hG : Monotone G) (hw : Function.Injective (mapBatch G w).2) (hb : 0 < b)
    {i : Fin w.1} (hx : G (w.2 i) ∈ Ioc a (a+b)) (ε : ℝ) :
    preState ε (windowJumps a b (mapBatch G w)) ((G (w.2 i) - a)/b) =
      ε * (before w (w.2 i) - ∑ j, if G (w.2 j) ≤ a then (1:ℝ) else 0) -
        (G (w.2 i) - a)/b/ε := by
  have hinj : Function.Injective (fun j => ((mapBatch G w).2 j - a) / b) := fun j k hjk =>
    hw (sub_left_injective ((div_left_inj₀ hb.ne').mp hjk))
  have hlt (j : Fin w.1) : G (w.2 j) < G (w.2 i) ↔ w.2 j < w.2 i :=
    ⟨fun h => lt_of_not_ge fun h' => (hG h').not_gt h, fun h =>
      (hG h.le).lt_of_ne fun h' => h.ne (by rw [hw (a₁ := j) (a₂ := i) h'])⟩
  have hcount : (∑ t ∈ windowJumps a b (mapBatch G w),
      if t < (G (w.2 i) - a)/b then (1:ℝ) else 0) =
      before w (w.2 i) - ∑ j, if G (w.2 j) ≤ a then (1:ℝ) else 0 := by
    rw [windowJumps, ite_eq_left hw, Finset.sum_image hinj.injOn, Finset.sum_filter,
      before, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if G (w.2 j) ∈ Ioc a (a+b) then
      (if (G (w.2 j) - a)/b < (G (w.2 i) - a)/b then (1:ℝ) else 0) else 0) = _
    simp only [div_lt_div_iff_of_pos_right hb, sub_lt_sub_iff_right, mem_Ioc]
    obtain ⟨hl, hr⟩ := hx
    split_ifs <;> grind
  rw [preState, hcount]

/-- A window of energy at most one, given the tube bound at radius one observation. -/
theorem UpSet.charge (h : UpSet G r c w v a s l) (hG : Monotone G)
    (hw : Function.Injective (mapBatch G w).2) (hb : 0 < b) (hn : 1 ≤ r*b)
    (hu : HasEnergyOn v a (a+b) 1)
    (hq : ∀ u, HasEnergyOn u 0 1 1 →
      tubeMass (1/√(r*b)) (windowJumps a b (mapBatch G w)) u (1/√(r*b)) + 2*(1/√(r*b)) ≤
        K * (1/√(r*b))) :
    ((upsIn G s (Ioc a (a+b))).card:ℝ) ≤ √(r*b) * K := by
  have hr0 : 0 < r := pos_of_mul_pos_left (zero_lt_one.trans_le hn) hb.le
  have hR : 1 ≤ √(r*b) := Real.one_le_sqrt.mpr hn
  have hR' : 0 < √(r*b) := zero_lt_one.trans_le hR
  let ε := 1/√(r*b)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := (div_le_one hR').mpr hR
  let C := ∑ j, if G (w.2 j) ≤ a then (1:ℝ) else 0
  have hu' := hu.rescale hb ((C - r*a + c)/√r)
  let S := (upsIn G s (Ioc a (a+b))).filter fun x => a < G (l x)
  let T (x : ℝ) := (G x - a)/b
  let L (x : ℝ) := (G (l x) - a)/b
  have mem {x} (hx : x ∈ S) : x ∈ s ∧ G x ∈ Ioc a (a+b) ∧ a < G (l x) := by
    obtain ⟨hx, hl⟩ := Finset.mem_filter.mp hx
    exact ⟨(mem_upsIn.mp hx).1, (mem_upsIn.mp hx).2, hl⟩
  have hm {x y : ℝ} (hxy : x ≤ y) : (G x - a)/b ≤ (G y - a)/b :=
    div_le_div_of_nonneg_right (sub_le_sub_right (hG hxy) a) hb.le
  have hlt {x y : ℝ} (hxy : (G x - a)/b < (G y - a)/b) : x < y :=
    lt_of_not_ge fun h' => (hm h').not_gt hxy
  have hjump {x} (hx : x ∈ S) : T x ∈ windowJumps a b (mapBatch G w) := by
    obtain ⟨i, rfl⟩ := h.sample _ (mem hx).1
    rw [windowJumps, ite_eq_left hw]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem hx).2.1⟩, rfl⟩
  have hrem : (S.card:ℝ)*ε ≤ K-2+1 := by
    refine gap_charge (T := T) (L := L) (τ := windowJumps a b (mapBatch G w)) he hu' ?_ ?_
      (fun x hx => hjump hx) (fun x hx => (windowJumps_mem hb (hjump hx)).2)
      (fun x hx => ⟨div_nonneg (sub_nonneg.mpr (mem hx).2.2.le) hb.le,
        hm (h.left _ (mem hx).1)⟩)
      (fun x hx y hy hxy => hm (h.order _ (mem hx).1 _ (mem hy).1 (hlt hxy))) ?_ ?_
    · rw [sub_mul]
      exact le_sub_iff_add_le.mpr (hq _ hu')
    · intro x hx y hy hxy
      exact h.injOn hw (mem hx).1 (mem hy).1 (sub_left_injective ((div_left_inj₀ hb.ne').mp hxy))
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := mem hx
      have h4 := h.knot x h1 h3
      obtain ⟨i, rfl⟩ := h.sample _ h1
      change preState ε _ ((G (w.2 i) - a)/b) + _ = _
      rw [window_state hG hw hb h2]
      change ε*(before w (w.2 i) - C) - _ + (T (w.2 i) - L (w.2 i))/ε =
        (v (a + b*L (w.2 i)) - (C - r*a + c)/√r)/√b
      have h5 : a + b*L (w.2 i) = G (l (w.2 i)) := by unfold L; field_simp; ring
      have h6 : v (G (l (w.2 i))) = (before w (w.2 i) - r*G (l (w.2 i)) + c)/√r := by
        rw [← h4]; field_simp
      have h7 : √(r*b) = √r*√b := Real.sqrt_mul hr0.le b
      have h8 : 0 < √r := Real.sqrt_pos.mpr hr0
      have h9 : 0 < √b := Real.sqrt_pos.mpr hb
      have e1 : √r^2 = r := Real.sq_sqrt hr0.le
      have e2 : √b^2 = b := Real.sq_sqrt hb.le
      rw [h5, h6]
      unfold ε T L
      rw [h7]
      field_simp
      rw [e1, e2]
      ring
    · intro x hx z hz hzt
      rw [windowJumps, ite_eq_left hw] at hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hm (h.gap _ (mem hx).1 i (hlt hzt))
  have hcard : ((upsIn G s (Ioc a (a+b))).card:ℝ) ≤ (S.card:ℝ)+1 := by
    exact_mod_cast h.straddler hG b
  rw [mul_comm, ← div_le_iff₀ hR', div_eq_mul_one_div]
  linarith only [mul_le_mul_of_nonneg_right hcard he.le, hrem, he']

end OracleCount.CLT

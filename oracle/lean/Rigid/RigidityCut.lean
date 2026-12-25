module

public import Rigid.RigidityPw

/-!
# Rigidity: what minimality gives

A cut at an allowed knot does not lower the loss, and the removal of an inner knot does not lower it.
The second fact bounds the variation of the heights by `4 ∫ |f'|`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {n : ℕ} {f f' : ℝ → ℝ} {A : Set Knot} {p q l z r : Knot} {s u v w : List Knot}

theorem IsSeg.form (h : IsSeg A p q s) (hpq : p.1 < q.1) : ∃ w, s = p :: (w ++ [q]) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
  obtain ⟨t', ht⟩ := List.getLast?_eq_some_iff.1 h.last
  rcases t' with _ | ⟨a, t'⟩
  · simp at ht; exact absurd hpq (by rw [ht.1]; exact lt_irrefl _)
  · simp only [List.cons_append, List.cons.injEq] at ht
    exact ⟨t', by rw [ht.2]⟩

theorem IsSeg.ord (h : IsSeg A p q (p :: (w ++ [q]))) : Ord q p w := by
  rintro l r v ⟨u, hu⟩
  have hc := h.chain
  rw [hu, List.isChain_append] at hc
  simp only [List.isChain_cons_cons] at hc
  exact hc.2.1.1.1

theorem IsSeg.insert (hA : ∀ y ∈ A, ∀ z ∈ A, y.1 < z.1 → y.2 ≤ z.2)
    (h : IsSeg A p q (u ++ l :: r :: v)) (hz : z ∈ A) (h1 : l.1 < z.1) (h2 : z.1 < r.1) :
    IsSeg A p q (u ++ l :: z :: r :: v) := by
  have hl := h.mem l (by simp)
  have hr := h.mem r (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := h.chain
    rw [List.isChain_append] at hc ⊢
    simp only [List.isChain_cons_cons] at hc ⊢
    refine ⟨hc.1, ⟨⟨h1, hA _ hl _ hz h1⟩, ⟨h2, hA _ hz _ hr h2⟩, hc.2.1.2⟩, ?_⟩
    simpa using hc.2.2
  · have := h.first; cases u <;> simpa using this
  · have := h.last; simpa using this
  · intro a ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | rfl | rfl | ha
    · exact h.mem a (by simp [ha])
    · exact hl
    · exact hz
    · exact h.mem a (by simp only [List.mem_append, List.mem_cons]; tauto)

theorem IsSeg.remove (h : IsSeg A p q (u ++ l :: z :: r :: v)) : IsSeg A p q (u ++ l :: r :: v) := by
  refine ⟨?_, ?_, ?_, fun a ha => h.mem a ?_⟩
  · have hc := h.chain
    rw [List.isChain_append] at hc ⊢
    simp only [List.isChain_cons_cons] at hc ⊢
    refine ⟨hc.1, ⟨⟨hc.2.1.1.1.trans hc.2.1.2.1.1, hc.2.1.1.2.trans hc.2.1.2.1.2⟩, hc.2.1.2.2⟩, ?_⟩
    simpa using hc.2.2
  · have := h.first; cases u <;> simpa using this
  · have := h.last; simpa using this
  · simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto

/-- A cut at an allowed place does not lower the loss. Here `d` is the distance of the count at `z`
to the chord, and `G` is the integral of `mean - f`. -/
theorem IsBest.insert_le (hn : 0 < n) (hA : ∀ y ∈ A, ∀ z ∈ A, y.1 < z.1 → y.2 ≤ z.2)
    (h : IsBest f n A p q (u ++ l :: r :: v)) (hz : z ∈ A) (h1 : l.1 < z.1) (h2 : z.1 < r.1)
    (hf : IntervalIntegrable f volume l.1 r.1) {d G : ℝ}
    (hd : d = z.2 / n - (l.2 / n + height n l r * (z.1 - l.1)))
    (hG : G = ∫ x in l.1..z.1, (mean f l r - f x)) : 0 ≤ d * (d + 2 * G) := by
  have hl := h.2 _ (h.1.insert hA hz h1 h2)
  rw [loss_insert] at hl
  have hm : z.1 ∈ uIcc l.1 r.1 := by rw [uIcc_of_le (h1.trans h2).le]; exact ⟨h1.le, h2.le⟩
  have i1 := hf.mono_set (uIcc_subset_uIcc_left hm)
  have hs := intervalIntegral.integral_add_adjacent_intervals i1
    (hf.mono_set (uIcc_subset_uIcc_right hm))
  rw [intervalIntegral.integral_sub (by simp) i1, intervalIntegral.integral_const, smul_eq_mul,
    mean, ← hs] at hG
  have a0 : 0 < z.1 - l.1 := sub_pos.2 h1
  have b0 : 0 < r.1 - z.1 := sub_pos.2 h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e4 : r.1 - l.1 = (z.1 - l.1) + (r.1 - z.1) := by ring
  have key : binLoss f n l z + binLoss f n z r - binLoss f n l r =
      ((z.1 - l.1) + (r.1 - z.1)) / ((z.1 - l.1) * (r.1 - z.1)) * (d * (d + 2 * G)) := by
    rw [hd, hG]
    unfold binLoss height
    rw [← hs, e4]
    generalize (∫ x in l.1..z.1, f x) = P
    generalize (∫ x in z.1..r.1, f x) = Q
    generalize z.1 - l.1 = a at *
    generalize r.1 - z.1 = b at *
    field_simp
    ring
  have h3 : 0 ≤ ((z.1 - l.1) + (r.1 - z.1)) / ((z.1 - l.1) * (r.1 - z.1)) * (d * (d + 2 * G)) := by
    rw [← key]; linarith
  exact nonneg_of_mul_nonneg_right h3 (by positivity)

/-- The jump of the height is at most twice the jump of the mean. -/
theorem IsBest.jump_le (hn : 0 < n) (h : IsBest f n A p q (u ++ l :: z :: r :: v)) (h1 : l.1 < z.1)
    (h2 : z.1 < r.1) (hf : IntervalIntegrable f volume l.1 r.1) :
    |height n l z - height n z r| ≤ 2 * |mean f l z - mean f z r| := by
  have hl := h.2 _ h.1.remove
  rw [loss_insert] at hl
  have e := split_identity (z := z) hn h1 h2 hf
  have a := sub_pos.2 h1
  have b := sub_pos.2 h2
  have c := sub_pos.2 (h1.trans h2)
  have h3 : 0 ≤ (height n l z - height n z r) * (2 * (mean f l z - mean f z r) -
      (height n l z - height n z r)) := by
    refine nonneg_of_mul_nonneg_right (a := (z.1 - l.1) * (r.1 - z.1) / (r.1 - l.1)) ?_
      (by positivity)
    unfold mean
    linarith
  generalize height n l z - height n z r = x at *
  generalize mean f l z - mean f z r = y at *
  have h4 : |x| * |x| ≤ |x| * (2 * |y|) := by
    have := le_abs_self (x * y)
    rw [abs_mul] at this
    rw [abs_mul_abs_self]
    linarith
  rcases (abs_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left h4 h0

/-! ## Means -/

theorem mean_near {l r : Knot} {c K : ℝ} (h : l.1 < r.1) (hf : IntervalIntegrable f volume l.1 r.1)
    (hc : ∀ x ∈ Icc l.1 r.1, |f x - c| ≤ K) : |mean f l r - c| ≤ K := by
  have h0 := sub_pos.2 h
  have e : mean f l r - c = (∫ x in l.1..r.1, (f x - c)) / (r.1 - l.1) := by
    rw [intervalIntegral.integral_sub hf (by simp), intervalIntegral.integral_const, smul_eq_mul,
      mean]
    field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l.1) (b := r.1) (C := K)
    (f := fun x => f x - c) fun x hx => by
      rw [uIoc_of_le h.le] at hx; exact hc x (Ioc_subset_Icc_self hx)
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  rwa [abs_of_pos h0, Real.norm_eq_abs] at this

theorem mean_jump {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Icc a b))
    (ha : a ≤ l.1) (h1 : l.1 < z.1) (h2 : z.1 < r.1) (hb : r.1 ≤ b) :
    |mean f l z - mean f z r| ≤ ∫ x in l.1..r.1, |f' x| := by
  have ii {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      IntervalIntegrable f' volume x y ∧ IntervalIntegrable (fun x => |f' x|) volume x y :=
    ⟨(hc.mono (uIcc_subset_Icc hx hy)).intervalIntegrable,
      (hc.abs.mono (uIcc_subset_Icc hx hy)).intervalIntegrable⟩
  have near {x y x' y' : ℝ} (h0 : a ≤ x') (h1 : x' ≤ x) (h2 : x ≤ y) (h3 : y ≤ y') (h4 : y' ≤ b) :
      |f y - f x| ≤ ∫ t in x'..y', |f' t| := by
    have hx : x ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hy : y ∈ Icc a b := ⟨by linarith, by linarith⟩
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2
      (hf.mono (Icc_subset_Icc hx.1 hy.2)) (fun t ht => hd t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩)
      (ii hx hy).1
    rw [← e]
    refine (intervalIntegral.abs_integral_le_integral_abs h2).trans ?_
    exact intervalIntegral.integral_mono_interval h1 h2 h3 (.of_forall fun _ => abs_nonneg _)
      (ii ⟨h0, by linarith⟩ ⟨by linarith, h4⟩).2
  have hl : l.1 ∈ Icc a b := ⟨ha, by linarith⟩
  have hz : z.1 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hr : r.1 ∈ Icc a b := ⟨by linarith, hb⟩
  have m1 := mean_near (f := f) (c := f z.1) h1
    (hf.mono (uIcc_subset_Icc hl hz)).intervalIntegrable fun x hx => by
      rw [abs_sub_comm]; exact near ha hx.1 hx.2 le_rfl hz.2
  have m2 := mean_near (f := f) (c := f z.1) h2
    (hf.mono (uIcc_subset_Icc hz hr)).intervalIntegrable fun x hx => near hz.1 le_rfl hx.1 hx.2 hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii hl hz).2 (ii hz hr).2]
  rw [abs_sub_comm] at m2
  exact (abs_sub_le _ (f z.1) _).trans (add_le_add m1 m2)

/-- The variation of the heights. -/
theorem var_le {a : ℝ} (hf : ContinuousOn f (Icc a q.1))
    (hd : ∀ x ∈ Ioo a q.1, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Icc a q.1))
    (ho : Ord q p w) (ha : a ≤ p.1)
    (hj : ∀ l z r v, Bin q p w l z (r :: v) →
      |height n l z - height n z r| ≤ 2 * |mean f l z - mean f z r|) :
    var n q p w ≤ 2 * ((∫ x in p.1..q.1, |f' x|) + ∫ x in (nx q w).1..q.1, |f' x|) := by
  have ii {x y : ℝ} (hx : x ∈ Icc a q.1) (hy : y ∈ Icc a q.1) :
      IntervalIntegrable (fun x => |f' x|) volume x y :=
    (hc.abs.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  induction w generalizing p with
  | nil =>
    have := intervalIntegral.integral_nonneg (μ := volume) (f := fun x => |f' x|) ho.lt.le
      fun _ _ => abs_nonneg _
    simp [var, nx]
    exact this
  | cons z w ih =>
    have h1 := ho _ _ _ (bin_head z)
    have hb := bin_nx q z w
    have h2 := ho.tail _ _ _ hb
    have h3 := (hb.mem ho.tail).2
    have i := ih ho.tail (ha.trans h1.le) fun l z r v h => hj l z r v h.cons
    have j : |height n p z - height n z (nx q w)| ≤ 2 * |mean f p z - mean f z (nx q w)| := by
      cases w with
      | nil => exact hj _ _ _ _ (bin_head z)
      | cons y w => exact hj _ _ _ _ (bin_head z)
    have k := mean_jump hf hd hc ha h1 h2 h3
    have e := intervalIntegral.integral_add_adjacent_intervals
      (ii ⟨ha, ho.lt.le⟩ ⟨by linarith, h3⟩) (ii ⟨by linarith, h3⟩ (y := q.1) ⟨by linarith, le_rfl⟩)
    simp only [var, nx, List.headD_cons] at i j k e ⊢
    linarith

/-- Inside a bin the integral of `mean - f` is not zero if `f` is strictly monotone. -/
theorem gap_ne (h1 : l.1 < z.1) (h2 : z.1 < r.1) (hc : ContinuousOn f (Icc l.1 r.1))
    (hm : StrictMonoOn f (Icc l.1 r.1) ∨ StrictAntiOn f (Icc l.1 r.1)) :
    ∫ x in l.1..z.1, (mean f l r - f x) ≠ 0 := by
  have s1 : Icc l.1 z.1 ⊆ Icc l.1 r.1 := Icc_subset_Icc_right h2.le
  have s2 : Icc z.1 r.1 ⊆ Icc l.1 r.1 := Icc_subset_Icc_left h1.le
  have c1 := hc.mono s1
  have c2 := hc.mono s2
  have i1 : IntervalIntegrable f volume l.1 z.1 :=
    (c1.mono (by rw [uIcc_of_le h1.le])).intervalIntegrable
  have i2 : IntervalIntegrable f volume z.1 r.1 :=
    (c2.mono (by rw [uIcc_of_le h2.le])).intervalIntegrable
  have hs := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have a := sub_pos.2 h1
  have b := sub_pos.2 h2
  have c := sub_pos.2 (h1.trans h2)
  have hz : z.1 ∈ Icc l.1 r.1 := ⟨h1.le, h2.le⟩
  have k (y : ℝ) : ∫ _ in l.1..z.1, y = (z.1 - l.1) * y := by simp
  have k' (y : ℝ) : ∫ _ in z.1..r.1, y = (r.1 - z.1) * y := by simp
  rw [intervalIntegral.integral_sub (by simp) i1, k, mean, ← hs]
  intro h0
  have h0 : (z.1 - l.1) * (∫ x in z.1..r.1, f x) = (r.1 - z.1) * ∫ x in l.1..z.1, f x := by
    field_simp at h0; linarith
  rcases hm with hm | hm
  · have t1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h1 c1
      continuousOn_const (g := fun _ => f z.1)
      (fun x hx => hm.monotoneOn (s1 (Ioc_subset_Icc_self hx)) hz hx.2)
      ⟨l.1, ⟨le_rfl, h1.le⟩, hm ⟨le_rfl, by linarith⟩ hz h1⟩
    have t2 := intervalIntegral.integral_mono_on h2.le (by simp) i2 (f := fun _ => f z.1)
      fun x hx => hm.monotoneOn hz (s2 hx) hx.1
    rw [k] at t1
    rw [k'] at t2
    nlinarith
  · have t1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h1
      continuousOn_const c1 (f := fun _ => f z.1)
      (fun x hx => hm.antitoneOn (s1 (Ioc_subset_Icc_self hx)) hz hx.2)
      ⟨l.1, ⟨le_rfl, h1.le⟩, hm ⟨le_rfl, by linarith⟩ hz h1⟩
    have t2 := intervalIntegral.integral_mono_on h2.le i2 (by simp) (g := fun _ => f z.1)
      fun x hx => hm.antitoneOn hz (s2 hx) hx.1
    rw [k] at t1
    rw [k'] at t2
    nlinarith

end Rigid

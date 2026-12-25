module

public import Rigid.Interface
public import FreeCuts.NotchList

/-!
# The part of a best histogram between two of its knots

It is best among all lists between these two knots (`isBest_part`). If `f` is monotone and varies
little there, and there are enough observations, then all its bins are high (`highBins_part`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {p q a b z : Knot} {u v m : List Knot}

/-- One may exchange the part between two knots. -/
theorem isBest_part (h : IsOptimal f X (u ++ p :: (m ++ q :: v))) :
    IsBest f n (allowed X) p q (p :: (m ++ [q])) := by
  have hpq := (Notch.places h.1).1
  refine ⟨⟨Notch.middle_chain h.1, rfl,
    by rw [← List.cons_append]; exact List.getLast?_concat .., fun z hz => ?_⟩,
    fun s' hs' => ?_⟩
  · refine h.1.count z ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hs'.first
    obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.1 hs'.last
    cases w with
    | nil => simp at hw; rw [hw.1] at hpq; exact (lt_irrefl _ hpq).elim
    | cons c w =>
      rw [List.cons_append, List.cons.injEq] at hw
      obtain ⟨-, rfl⟩ := hw
      have := h.2 _ (Notch.replace h.1 hs'.chain fun x hx => hs'.mem x (by simp [hx]))
      rw [Notch.loss_middle, Notch.loss_middle] at this
      linarith

theorem allowed_mono (X : Fin n → ℝ) : ∀ y ∈ allowed X, ∀ z ∈ allowed X, y.1 < z.1 → y.2 ≤ z.2 :=
  fun _ hy _ hz h => hy.2.trans ((upto_le_below X h).trans hz.1)

/-- All places of the part lie between its ends. -/
theorem inside_part (h : IsPartition X (u ++ p :: (m ++ q :: v))) :
    ∀ x ∈ p :: (m ++ [q]), p.1 ≤ x.1 ∧ x.1 ≤ q.1 := by
  obtain ⟨hpq, -, hm, -⟩ := Notch.places h
  intro x hx
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl
  · exact ⟨le_rfl, hpq.le⟩
  · exact ⟨(hm x hx).1.le, (hm x hx).2.le⟩
  · exact ⟨hpq.le, le_rfl⟩

/-- Two neighbouring heights are ordered as the means, and their distance is at most twice the
distance of the means. -/
theorem neighbours (hf : Integrable f) (hn : 0 < n) (h : IsOptimal f X (u ++ a :: z :: b :: v)) :
    0 ≤ (height n z b - height n a z) *
      (2 * (mean f z b - mean f a z) - (height n z b - height n a z)) := by
  have hc := h.1.chain
  rw [List.isChain_append] at hc
  simp only [List.isChain_cons_cons] at hc
  have h1 := hc.2.1.1.1
  have h2 := hc.2.1.2.1.1
  have h3 := h.2 _ h.1.remove
  rw [loss_insert] at h3
  have h4 := split_identity (f := f) hn h1 h2 hf.intervalIntegrable
  have a0 := sub_pos.2 h1
  have b0 := sub_pos.2 h2
  have c0 := sub_pos.2 (h1.trans h2)
  have h5 : 0 < (z.1 - a.1) * (b.1 - z.1) / (b.1 - a.1) := by positivity
  have h6 : 0 ≤ binLoss f n a b - (binLoss f n a z + binLoss f n z b) := by linarith
  rw [h4, mul_nonneg_iff_of_pos_left h5] at h6
  unfold mean
  linarith

/-- A mean lies between bounds of `f`. -/
theorem mean_mem (hf : Integrable f) (h : a.1 < b.1) {l r : ℝ}
    (hb : ∀ x ∈ Icc a.1 b.1, l ≤ f x ∧ f x ≤ r) : l ≤ mean f a b ∧ mean f a b ≤ r := by
  have h0 := sub_pos.2 h
  have h1 := intervalIntegral.integral_mono_on h.le intervalIntegrable_const
    (hf.intervalIntegrable (a := a.1) (b := b.1)) fun x hx => (hb x hx).1
  have h2 := intervalIntegral.integral_mono_on h.le (hf.intervalIntegrable (a := a.1) (b := b.1))
    intervalIntegrable_const fun x hx => (hb x hx).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  unfold mean
  exact ⟨by rw [le_div_iff₀ h0]; linarith, by rw [div_le_iff₀ h0]; linarith⟩

/-- A transitive relation between neighbouring bins holds between the first bin and each bin. -/
theorem first_bin {R : Knot × Knot → Knot × Knot → Prop} (refl : ∀ x, R x x)
    (trans : ∀ x y z, R x y → R y z → R x z) : ∀ (t : List Knot) (p q : Knot),
    (∀ u a z b v, p :: q :: t = u ++ a :: z :: b :: v → R (a, z) (z, b)) →
      ∀ u a b v, p :: q :: t = u ++ a :: b :: v → R (p, q) (a, b)
  | t, p, q, h, [], a, b, v, e => by
    simp only [List.nil_append, List.cons.injEq] at e
    rw [e.1, e.2.1]; exact refl _
  | [], p, q, h, c :: u, a, b, v, e => by
    have := congrArg List.length e
    simp at this; omega
  | r :: t, p, q, h, c :: u, a, b, v, e => by
    simp only [List.cons_append, List.cons.injEq] at e
    refine trans _ _ _ (h [] p q r t rfl) (first_bin refl trans t q r
      (fun u a z b v e' => h (p :: u) a z b v (by rw [e']; rfl)) u a b v e.2)

/-- If all heights are at most `C`, the number of observations is at most `C n` times the
length. -/
theorem count_le {C : ℝ} (hn : 0 < n) : ∀ (t : List Knot) (p : Knot),
    (p :: (t ++ [q])).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) →
    (∀ u a b v, p :: (t ++ [q]) = u ++ a :: b :: v → height n a b ≤ C) →
      (q.2 : ℝ) - p.2 ≤ C * (n * (q.1 - p.1))
  | [], p, hc, h => by
    have h1 := h [] p q [] rfl
    simp only [List.nil_append, List.isChain_cons_cons] at hc
    have h2 := sub_pos.2 hc.1.1
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold height at h1
    rwa [div_le_iff₀ (by positivity)] at h1
  | r :: t, p, hc, h => by
    have h1 := h [] p r (t ++ [q]) rfl
    simp only [List.cons_append, List.isChain_cons_cons] at hc
    have h2 := sub_pos.2 hc.1.1
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold height at h1
    rw [div_le_iff₀ (by positivity)] at h1
    have h3 := count_le hn t r hc.2 fun u a b v e =>
      h (p :: u) a b v (by rw [List.cons_append, e]; rfl)
    linarith

/-- **All bins are high** between two knots of a best histogram, if `f` is monotone and nearly
constant there and there are enough observations. -/
theorem highBins_part (hf : IsDensity f) (hn : 0 < n)
    (h : IsOptimal f X (u ++ p :: (m ++ q :: v))) {l : ℝ} (hl : 0 < l)
    (hm : MonotoneOn f (Icc p.1 q.1) ∨ AntitoneOn f (Icc p.1 q.1))
    (hfl : ∀ x ∈ Icc p.1 q.1, l ≤ f x) (ho : ∀ x ∈ Icc p.1 q.1, |f x - f p.1| ≤ l / 32)
    (hc : 3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2) :
    HighBins n (l / 2) (p :: (m ++ [q])) := by
  have hpq := (Notch.places h.1).1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have chain := Notch.middle_chain h.1
  have pw := Notch.chain_iff.1 chain
  -- places in the part
  have inside := inside_part h.1
  have bin : ∀ u' a b v', p :: (m ++ [q]) = u' ++ a :: b :: v' →
      a.1 < b.1 ∧ Icc a.1 b.1 ⊆ Icc p.1 q.1 := by
    intro u' a b v' e
    rw [e] at pw
    have h1 := (List.pairwise_cons.1 (List.pairwise_append.1 pw).2.1).1 b (by simp)
    exact ⟨h1.1, Icc_subset_Icc (inside a (by rw [e]; simp)).1 (inside b (by rw [e]; simp)).2⟩
  have bmean : ∀ u' a b v', p :: (m ++ [q]) = u' ++ a :: b :: v' →
      |mean f a b - f p.1| ≤ l / 32 := by
    intro u' a b v' e
    obtain ⟨h1, h2⟩ := bin u' a b v' e
    have := mean_mem (l := f p.1 - l / 32) (r := f p.1 + l / 32) hf.integrable h1 fun x hx => by
      have := abs_le.1 (ho x (h2 hx)); constructor <;> linarith
    rw [abs_le]; constructor <;> linarith
  -- neighbours
  have nb : ∀ u' a z b v', p :: (m ++ [q]) = u' ++ a :: z :: b :: v' →
      0 ≤ (height n z b - height n a z) *
        (2 * (mean f z b - mean f a z) - (height n z b - height n a z)) := by
    intro u' a z b v' e
    refine neighbours (u := u ++ u') (v := v' ++ v) hf.integrable hn (X := X) ?_
    have : u ++ p :: (m ++ q :: v) = u ++ (p :: (m ++ [q])) ++ v := by simp
    rw [this, e] at h; simpa using h
  obtain ⟨r, t, hrt⟩ : ∃ r t, m ++ [q] = r :: t := by cases m <;> simp
  have key : ∀ u' a b v', p :: (m ++ [q]) = u' ++ a :: b :: v' →
      |height n a b - height n p r| ≤ l / 8 := by
    intro u' a b v' e
    have b1 := abs_le.1 (bmean [] p r t (by rw [hrt]; rfl))
    have b2 := abs_le.1 (bmean u' a b v' e)
    rcases hm with hm | hm
    · have := first_bin (R := fun x y => height n x.1 x.2 ≤ height n y.1 y.2 ∧
          height n y.1 y.2 - 2 * mean f y.1 y.2 ≤ height n x.1 x.2 - 2 * mean f x.1 x.2)
        (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩) t p r
        (fun u' a z b v' e' => by
          rw [← hrt] at e'
          have k := nb u' a z b v' e'
          obtain ⟨k1, k2⟩ := bin u' a z (b :: v') e'
          obtain ⟨k3, k4⟩ := bin (u' ++ [a]) z b v' (by simpa using e')
          have j1 := (mean_mem hf.integrable k1 fun x hx => ⟨hfl x (k2 hx),
            hm (k2 hx) (k2 ⟨k1.le, le_rfl⟩) hx.2⟩).2
          have j2 := (mean_mem hf.integrable k3 fun x hx => ⟨hm (k4 ⟨le_rfl, k3.le⟩) (k4 hx) hx.1,
            (sub_le_iff_le_add'.1 (abs_le.1 (ho x (k4 hx))).2)⟩).1
          dsimp only
          constructor <;> nlinarith) u' a b v' (by rw [← hrt]; exact e)
      dsimp only at this
      rw [abs_le]; constructor <;> linarith
    · have := first_bin (R := fun x y => height n y.1 y.2 ≤ height n x.1 x.2 ∧
          height n x.1 x.2 - 2 * mean f x.1 x.2 ≤ height n y.1 y.2 - 2 * mean f y.1 y.2)
        (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ h h' => ⟨h'.1.trans h.1, h.2.trans h'.2⟩) t p r
        (fun u' a z b v' e' => by
          rw [← hrt] at e'
          have k := nb u' a z b v' e'
          obtain ⟨k1, k2⟩ := bin u' a z (b :: v') e'
          obtain ⟨k3, k4⟩ := bin (u' ++ [a]) z b v' (by simpa using e')
          have j1 := (mean_mem hf.integrable k1 fun x hx => ⟨hm (k2 hx) (k2 ⟨k1.le, le_rfl⟩) hx.2,
            (sub_le_iff_le_add'.1 (abs_le.1 (ho x (k2 hx))).2)⟩).1
          have j2 := (mean_mem hf.integrable k3 fun x hx => ⟨hfl x (k4 hx),
            hm (k4 ⟨le_rfl, k3.le⟩) (k4 hx) hx.1⟩).2
          dsimp only
          constructor <;> nlinarith) u' a b v' (by rw [← hrt]; exact e)
      dsimp only at this
      rw [abs_le]; constructor <;> linarith
  -- the mean height
  have h1 := count_le (C := height n p r + l / 8) hn m p chain fun u' a b v' e => by
    linarith [(abs_le.1 (key u' a b v' e)).2]
  have h2 := (mean_mem hf.integrable hpq fun x hx => ⟨hfl x hx,
    (sub_le_iff_le_add'.1 (abs_le.1 (ho x hx)).2)⟩).1
  have h0 := sub_pos.2 hpq
  rw [mean, le_div_iff₀ h0] at h2
  have h3 : (3 / 4 * l) * (n * (q.1 - p.1)) ≤ (height n p r + l / 8) * (n * (q.1 - p.1)) := by
    have : n * (l * (q.1 - p.1)) ≤ n * ∫ x in p.1..q.1, f x := by gcongr
    linarith
  have h4 := le_of_mul_le_mul_right h3 (by positivity)
  intro u' a b v' e
  linarith [(abs_le.1 (key u' a b v' e)).1]

end Rigid

module

public import Rigid.AgreePart
public import FreeCuts.TurningDraw

/-!
# Agreement between two shared knots

Cut at the knots with a force: they are shared by `CommonKnots`. In between all knots are
stationary, and `Rigidity` applies.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {n : ℕ} {f f' f'' : ℝ → ℝ} {X : Fin n → ℝ} {p q z : Knot} {u v u' v' m m' : List Knot}

/-- On short intervals `f` is nearly constant and `Rigidity` applies. The constants do not depend
on the interval. -/
theorem rigid_short (hB : Rigidity) (hf : Smooth2 f f' f'') : ∃ δ l : ℝ, 0 < δ ∧ 0 < l ∧
    (∀ x ∈ Icc (0 : ℝ) 1, l ≤ f x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ δ → |f x - f y| ≤ l / 32) ∧
    ∀ (n : ℕ) (A : Set Knot) (p q : Knot) (s s' : List Knot), 0 < n → 0 ≤ p.1 → p.1 < q.1 →
      q.1 ≤ 1 → q.1 ≤ p.1 + δ → (StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1)) →
      (∀ y ∈ A, ∀ z ∈ A, y.1 < z.1 → y.2 ≤ z.2) → IsBest f n A p q s → IsBest f n A p q s' →
      Stationary f n s → Stationary f n s' → HighBins n (l / 2) s → HighBins n (l / 2) s' →
      s = s' := by
  obtain ⟨c, hc, hB⟩ := hB
  have c0 : ContinuousOn f (Icc 0 1) := fun x hx => (hf.one x hx).continuousWithinAt
  have c1 : ContinuousOn f' (Icc 0 1) := fun x hx => (hf.two x hx).continuousWithinAt
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) c0
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.cont
  have l0 := hf.pos x0 hx0
  set l := f x0
  have p1 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 (by simp))
  have p2 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0 (by simp))
  refine ⟨min (c * l / (M1 + M2 + 1)) (l / (32 * (M1 + 1))), l, by positivity, l0,
    fun x hx => hmin hx, fun x hx y hy hxy => ?_, ?_⟩
  · have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hf.one hM1 hy hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    calc |f x - f y| ≤ M1 * |x - y| := h1
      _ ≤ (M1 + 1) * (l / (32 * (M1 + 1))) := by
          gcongr
          · linarith
          · exact hxy.trans (min_le_right _ _)
      _ = l / 32 := by field_simp
  · intro n A p q s s' hn h0 hpq h1 hd hm hA b b' st st' hb hb'
    have sub : Icc p.1 q.1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
    refine hB f f' f'' n A p q s s' l p.1 hn hpq l0 (.inl rfl)
      (fun x hx => (hf.one x (sub hx)).mono sub) (fun x hx => (hf.two x (sub hx)).mono sub)
      (hf.cont.mono sub) hm (fun x hx => hmin (sub hx)) ?_ hA b b' st st' hb hb'
    have k1 : ∀ x ∈ uIoc p.1 q.1, ‖|f' x| + abs (∫ t in p.1..x, |f'' t|)‖ ≤ M1 + M2 := by
      intro x hx
      rw [uIoc_of_le hpq.le] at hx
      have k2 : ‖∫ t in p.1..x, |f'' t|‖ ≤ M2 * |x - p.1| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
          rw [uIoc_of_le hx.1.le] at ht
          rw [Real.norm_eq_abs, abs_abs]
          exact hM2 t (sub ⟨ht.1.le, ht.2.trans hx.2⟩)
      have k3 : |x - p.1| ≤ 1 := by rw [abs_of_pos (sub_pos.2 hx.1)]; linarith [hx.2]
      have k4 := hM1 x (sub ⟨hx.1.le, hx.2⟩)
      rw [Real.norm_eq_abs] at k2 k4 ⊢
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have k5 := (le_abs_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const k1)
    rw [abs_of_pos (sub_pos.2 hpq)] at k5
    have k6 : q.1 - p.1 ≤ c * l / (M1 + M2 + 1) := by linarith [hd.trans (add_le_add_right
      (min_le_left (c * l / (M1 + M2 + 1)) (l / (32 * (M1 + 1)))) p.1)]
    calc _ ≤ (M1 + M2) * (q.1 - p.1) := k5
      _ ≤ (M1 + M2 + 1) * (c * l / (M1 + M2 + 1)) :=
          mul_le_mul (by linarith) k6 (sub_pos.2 hpq).le (by positivity)
      _ = c * l := by field_simp

/-- The knots of a list at places from `p` to `q` are those of the part between `p` and `q`. -/
theorem mem_part (h : IsPartition X (u ++ p :: (m ++ q :: v))) (h1 : p.1 ≤ z.1) (h2 : z.1 ≤ q.1) :
    z ∈ u ++ p :: (m ++ q :: v) ↔ z ∈ p :: (m ++ [q]) := by
  obtain ⟨-, a, -, b⟩ := Notch.places h
  have ha : z ∉ u := fun hz => (a z hz).not_ge h1
  have hb : z ∉ v := fun hz => (b z hz).not_ge h2
  simp [ha, hb]

/-- The same for the inner knots. -/
theorem mem_middle (h : IsPartition X (u ++ p :: (m ++ q :: v))) (h1 : p.1 < z.1) (h2 : z.1 < q.1) :
    z ∈ u ++ p :: (m ++ q :: v) ↔ z ∈ m := by
  have ha : z ≠ p := by rintro rfl; exact lt_irrefl _ h1
  have hb : z ≠ q := by rintro rfl; exact lt_irrefl _ h2
  rw [mem_part h h1.le h2.le]
  simp [ha, hb]

/-- If a part is not stationary, it has an inner knot that all best histograms share. -/
theorem exists_common (h : IsOptimal f X (u ++ p :: (m ++ q :: v)))
    (hA : ∀ u₁ a z b v₁, u ++ p :: (m ++ q :: v) = u₁ ++ a :: z :: b :: v₁ →
      force f n a z b ≠ 0 → z ∈ u' ++ p :: (m' ++ q :: v'))
    (h' : IsPartition X (u' ++ p :: (m' ++ q :: v')))
    (hs : ¬ Stationary f n (p :: (m ++ [q]))) : ∃ z, z ∈ m ∧ z ∈ m' := by
  unfold Stationary at hs
  push Not at hs
  obtain ⟨u₁, a, z, b, v₁, e, hz⟩ := hs
  have e' : u ++ p :: (m ++ q :: v) = (u ++ u₁) ++ a :: z :: b :: (v₁ ++ v) := by
    have : u ++ p :: (m ++ q :: v) = u ++ (p :: (m ++ [q])) ++ v := by simp
    rw [this, e]; simp
  have hc := Notch.chain_iff.1 (Notch.middle_chain h.1)
  rw [e] at hc
  have h1 := (List.pairwise_append.1 hc).2.1
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h1
  have ha := (inside_part h.1 a (by rw [e]; simp)).1
  have hb := (inside_part h.1 b (by rw [e]; simp)).2
  have hzm : z ∈ m := (mem_middle h.1 (ha.trans_lt h1.1.1.1) (h1.2.1.1.1.trans_le hb)).1
    (by rw [e']; simp)
  have hi := (Notch.places h.1).2.2.1 z hzm
  exact ⟨z, hzm, (mem_middle h' hi.1 hi.2).1 (hA _ a z b _ e' hz)⟩

theorem HighBins.left {l : ℝ} {w : List Knot} (h : HighBins n l (p :: ((m ++ z :: w) ++ [q]))) :
    HighBins n l (p :: (m ++ [z])) := fun u a b v e => h u a b (v ++ (w ++ [q])) (by
  have : p :: ((m ++ z :: w) ++ [q]) = (p :: (m ++ [z])) ++ (w ++ [q]) := by simp
  rw [this, e]; simp)

theorem HighBins.right {l : ℝ} {w : List Knot} (h : HighBins n l (p :: ((m ++ z :: w) ++ [q]))) :
    HighBins n l (z :: (w ++ [q])) := fun u a b v e => h (p :: m ++ u) a b v (by
  have : p :: ((m ++ z :: w) ++ [q]) = (p :: m) ++ (z :: (w ++ [q])) := by simp
  rw [this, e]; simp)

/-- Agreement of two best histograms between two of their common knots, by induction on the number
of knots. `Rig` is `Rigidity` on short intervals. -/
theorem middle_eq {l δ : ℝ} (hA : ∀ s s', IsOptimal f X s → IsOptimal f X s' →
      ∀ u p z q v, s = u ++ p :: z :: q :: v → force f n p z q ≠ 0 → z ∈ s')
    (Rig : ∀ (p q : Knot) (s s' : List Knot), 0 ≤ p.1 → p.1 < q.1 → q.1 ≤ 1 → q.1 ≤ p.1 + δ →
      (StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1)) →
      IsBest f n (allowed X) p q s → IsBest f n (allowed X) p q s' →
      Stationary f n s → Stationary f n s' → HighBins n l s → HighBins n l s' → s = s') :
    ∀ (N : ℕ) (p q : Knot) (u m v u' m' v' : List Knot), m.length + m'.length ≤ N →
      0 ≤ p.1 → q.1 ≤ 1 → q.1 ≤ p.1 + δ →
      (StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1)) →
      IsOptimal f X (u ++ p :: (m ++ q :: v)) → IsOptimal f X (u' ++ p :: (m' ++ q :: v')) →
      HighBins n l (p :: (m ++ [q])) → HighBins n l (p :: (m' ++ [q])) → m = m' := by
  intro N
  induction N with
  | zero =>
    intro p q u m v u' m' v' hN _ _ _ _ _ _ _ _
    rw [List.length_eq_zero_iff.1 (by omega : m.length = 0),
      List.length_eq_zero_iff.1 (by omega : m'.length = 0)]
  | succ N ih =>
    intro p q u m v u' m' v' hN h0 h1 hd hm h h' hb hb'
    have hpq := (Notch.places h.1).1
    by_cases hs : Stationary f n (p :: (m ++ [q])) ∧ Stationary f n (p :: (m' ++ [q]))
    · have := Rig p q _ _ h0 hpq h1 hd hm (isBest_part h) (isBest_part h') hs.1 hs.2 hb hb'
      simpa using this
    · have : ∃ z, z ∈ m ∧ z ∈ m' := by
        rcases not_and_or.1 hs with hs | hs
        · exact exists_common h (fun u₁ a z b v₁ e k => hA _ _ h h' u₁ a z b v₁ e k) h'.1 hs
        · obtain ⟨z, hz, hz'⟩ :=
            exists_common h' (fun u₁ a z b v₁ e k => hA _ _ h' h u₁ a z b v₁ e k) h.1 hs
          exact ⟨z, hz', hz⟩
      obtain ⟨z, hz, hz'⟩ := this
      obtain ⟨z1, z2⟩ := (Notch.places h.1).2.2.1 z hz
      obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hz
      obtain ⟨m₁', m₂', rfl⟩ := List.append_of_mem hz'
      simp only [List.length_append, List.length_cons] at hN
      have i1 : Icc p.1 z.1 ⊆ Icc p.1 q.1 := Icc_subset_Icc_right z2.le
      have i2 : Icc z.1 q.1 ⊆ Icc p.1 q.1 := Icc_subset_Icc_left z1.le
      have e1 := ih p z u m₁ (m₂ ++ q :: v) u' m₁' (m₂' ++ q :: v') (by omega) h0
        (z2.le.trans h1) (by linarith) (hm.imp (·.mono i1) (·.mono i1)) (by simpa using h)
        (by simpa using h') hb.left hb'.left
      have e2 := ih z q (u ++ p :: m₁) m₂ v (u' ++ p :: m₁') m₂' v' (by omega) (h0.trans z1.le) h1
        (by linarith) (hm.imp (·.mono i2) (·.mono i2)) (by simpa using h) (by simpa using h')
        hb.right hb'.right
      rw [e1, e2]

/-- **Agreement** from parts A and B. -/
theorem agreement_of (hA : CommonKnots) (hB : Rigidity) : Agreement := by
  intro f f' f'' hf
  obtain ⟨δ, l, hδ, l0, hl, ho, Rig⟩ := rigid_short hB hf
  refine ⟨δ, hδ, fun n hn => ?_⟩
  have c0 : ContinuousOn f (Icc 0 1) := fun x hx => (hf.one x hx).continuousWithinAt
  filter_upwards [hA f hf.density c0 n] with X hX p q hpq hd hm hc hK s s' h h' z z1 z2
  obtain ⟨u, m, v, rfl⟩ := Notch.exists_split h.1 (hK s h).1 (hK s h).2 hpq
  obtain ⟨u', m', v', rfl⟩ := Notch.exists_split h'.1 (hK s' h').1 (hK s' h').2 hpq
  have p0 : 0 ≤ p.1 := (h.1.mem_Icc p (by simp)).1
  have q1 : q.1 ≤ 1 := (h.1.mem_Icc q (by simp)).2
  have sub : Icc p.1 q.1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc p0 q1
  have hm' : MonotoneOn f (Icc p.1 q.1) ∨ AntitoneOn f (Icc p.1 q.1) :=
    hm.imp (·.monotoneOn) (·.antitoneOn)
  have ho' : ∀ x ∈ Icc p.1 q.1, |f x - f p.1| ≤ l / 32 := fun x hx =>
    ho x (sub hx) p.1 (sub ⟨le_rfl, hpq.le⟩) (by
      rw [abs_of_nonneg (sub_nonneg.2 hx.1)]; linarith [hx.2])
  have hl' : ∀ x ∈ Icc p.1 q.1, l ≤ f x := fun x hx => hl x (sub hx)
  have e : m = m' := middle_eq hX
    (fun p q s s' a b c d e i j k k' o o' => Rig n _ p q s s' hn a b c d e (allowed_mono X) i j
      k k' o o') _ p q u m v u' m' v' le_rfl p0 q1 hd hm h h'
    (highBins_part hf.density hn h l0 hm' hl' ho' hc)
    (highBins_part hf.density hn h' l0 hm' hl' ho' hc)
  subst e
  rw [mem_part h.1 z1 z2, mem_part h'.1 z1 z2]

end Rigid

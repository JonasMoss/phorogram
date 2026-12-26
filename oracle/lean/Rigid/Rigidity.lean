module

public import Rigid.RigidityCut
public import Rigid.RigidityProfile

/-!
# Rigidity: the theorem

Let `C` be the largest distance of the two curves of counts. Minimality and the estimate of
`RigidityCore` show that the distance is at most `C / 2` at all knots. Between knots the distance is
affine, so `C = 0` (`curves_agree`). If `f` is strictly monotone, a knot of one list cannot lie
inside a bin of the other (`rigidity`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {n : ℕ} {f f' f'' : ℝ → ℝ} {A : Set Knot} {p q l z r : Knot} {v w w₁ w₂ : List Knot}
  {C I m : ℝ}

/-- The heights of a best list vary by at most `4 ∫ |f'|`. -/
theorem IsBest.var_le (h : IsBest f n A p q (p :: (w ++ [q]))) (hn : 0 < n)
    (hf : ContinuousOn f (Icc p.1 q.1)) (hd : ∀ x ∈ Ioo p.1 q.1, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Icc p.1 q.1)) : var n q p w ≤ 4 * ∫ x in p.1..q.1, |f' x| := by
  have ho := h.1.ord
  have a := Rigid.var_le (n := n) hf hd hc ho le_rfl fun l z r v hb => by
    have h1 := ho _ _ _ hb
    have hl := knot_mem ho hb.left_mem
    obtain ⟨u, hu⟩ := hb
    have hb' : Bin q p w z r v := ⟨u ++ [l], by simp [hu]⟩
    rw [hu] at h
    exact h.jump_le hn h1 (ho _ _ _ hb')
      (hf.mono (uIcc_subset_Icc hl (knot_mem ho hb'.right_mem))).intervalIntegrable
  have hb := bin_nx q p w
  have b := intervalIntegral.integral_mono_interval (μ := volume) (f := fun x => |f' x|)
    (ho _ _ _ hb).le (hb.mem ho).2 le_rfl (.of_forall fun _ => abs_nonneg _)
    (hc.abs.mono (by rw [uIcc_of_le ho.lt.le])).intervalIntegrable
  linarith

/-- The numbers: `d` is the distance of a knot to a chord, `G` the gap there, `h` the height. -/
theorem numbers {K h G d : ℝ} (hm : 0 < m) (hI : 1000 * I ≤ m) (I0 : 0 ≤ I) (C0 : 0 ≤ C)
    (hK : m / 2 ≤ K) (hh : |h - K| ≤ 8 * I) (hR : |2 * K * d + 2 * (h * G)| ≤ 52 * (C * I))
    (hd : 0 ≤ d * (d + 2 * G)) : |d| ≤ C / 2 := by
  have h1 : |G| ≤ |d + G| := sq_le_sq.1 (by nlinarith)
  have h2 : |d| ≤ |d + G| + |G| := by
    have := abs_sub (d + G) G
    rwa [add_sub_cancel_right] at this
  have h3 : 2 * K * |d + G| ≤ 52 * (C * I) + 16 * (I * |d + G|) := by
    have e : 2 * K * (d + G) = (2 * K * d + 2 * (h * G)) - 2 * ((h - K) * G) := by ring
    have a := abs_sub (2 * K * d + 2 * (h * G)) (2 * ((h - K) * G))
    rw [← e, abs_mul (2 * K), abs_of_nonneg (by linarith : 0 ≤ 2 * K), abs_mul 2, abs_two,
      abs_mul (h - K)] at a
    have b := mul_le_mul hh h1 (abs_nonneg _) (by positivity)
    linarith
  generalize |d + G| = y at *
  have y0 : 0 ≤ y := (abs_nonneg _).trans h1
  have h4 := mul_le_mul_of_nonneg_right hK y0
  have h5 := mul_le_mul_of_nonneg_right hI y0
  have h6 := mul_le_mul_of_nonneg_right hI C0
  have h7 : m * y ≤ m * (C / 4) := by linarith [mul_nonneg hm.le C0]
  have := le_of_mul_le_mul_left h7 hm
  linarith

/-- At a knot of the second list the distance of the curves is at most `C / 2`. -/
theorem knot_close (hn : 0 < n) (hA : ∀ y ∈ A, ∀ z ∈ A, y.1 < z.1 → y.2 ≤ z.2)
    (h₁ : IsBest f n A p q (p :: (w₁ ++ [q]))) (h₂ : IsSeg A p q (p :: (w₂ ++ [q])))
    (hf : ContinuousOn f (Icc p.1 q.1)) (hm : 0 < m) (hI : 1000 * I ≤ m) (I0 : 0 ≤ I)
    (C0 : 0 ≤ C) (hK : m / 2 ≤ height n p q)
    (hh : ∀ x ∈ Icc p.1 q.1, |hgt n q p w₁ x - height n p q| ≤ 8 * I)
    (hR : ∀ t ∈ Icc p.1 q.1, |2 * height n p q * (cum n q p w₁ t - cum n q p w₂ t) -
      2 * gap f n q p w₁ t + 2 * gap f n q p w₂ t| ≤ 52 * (C * I))
    (hz : z ∈ p :: (w₂ ++ [q])) : |cum n q p w₁ z.1 - cum n q p w₂ z.1| ≤ C / 2 := by
  have ho := h₁.1.ord
  have hzm := knot_mem h₂.ord hz
  have R := hR _ hzm
  rw [gap_knot h₂.ord hf hz, mul_zero, add_zero] at R
  have done (g0 : gap f n q p w₁ z.1 = 0) : |cum n q p w₁ z.1 - cum n q p w₂ z.1| ≤ C / 2 := by
    refine numbers (h := height n p q) (G := 0) (K := height n p q) hm hI I0 C0 hK
      (by simpa using I0) ?_
      (by rw [mul_zero, add_zero]; exact mul_self_nonneg _)
    rw [g0] at R
    simpa using R
  rcases hzm.2.lt_or_eq with h3 | h3
  swap
  · exact done (by rw [h3]; exact gap_knot ho hf (by simp))
  obtain ⟨l, r, v, hb, h1, h2⟩ := exists_bin_lt ho hzm.1 h3
  rcases h1.lt_or_eq with h1 | h1
  swap
  · exact done (by rw [← h1]; exact gap_knot ho hf hb.left_mem)
  have hH := hh _ hzm
  rw [hgt, hb.eq ho h1.le (.inl h2)] at hH
  rw [gap, hb.eq ho h1.le (.inl h2)] at R
  have hi : IntervalIntegrable f volume l.1 r.1 := (hf.mono (uIcc_subset_Icc
    (knot_mem ho hb.left_mem) (knot_mem ho hb.right_mem))).intervalIntegrable
  have e1 := cum_bin (n := n) ho hb h1.le h2.le
  obtain ⟨u, hu⟩ := hb
  rw [hu] at h₁
  have hins := h₁.insert_le hn hA (h₂.mem z hz) h1 h2 hi rfl rfl
  rw [← e1, ← cum_knot h₂.ord hz] at hins
  rw [abs_sub_comm]
  refine numbers hm hI I0 C0 hK hH ?_ hins
  rw [← abs_neg]
  convert R using 2
  ring

/-- If the curves agree, a knot of the second list is not inside a bin of the first list. -/
theorem knot_shared (hn : 0 < n) (h₁ : Ord q p w₁) (h₂ : Ord q p w₂)
    (hf : ContinuousOn f (Icc p.1 q.1))
    (hm : StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1))
    (hh : ∀ l r v, Bin q p w₁ l r v → 0 < height n l r)
    (hD : ∀ t ∈ Icc p.1 q.1, cum n q p w₁ t = cum n q p w₂ t)
    (hR : ∀ t ∈ Icc p.1 q.1, gap f n q p w₁ t = gap f n q p w₂ t)
    (hz : z ∈ p :: (w₂ ++ [q])) : z ∈ p :: (w₁ ++ [q]) := by
  have hzm := knot_mem h₂ hz
  have same {y : Knot} (hy : y ∈ p :: (w₁ ++ [q])) (h : y.1 = z.1) : z ∈ p :: (w₁ ++ [q]) := by
    have a := hD _ hzm
    rw [cum_knot h₂ hz, ← h, cum_knot h₁ hy] at a
    have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (y.2 : ℝ) = z.2 := by field_simp at a; exact a
    have : y = z := Prod.ext h (by exact_mod_cast this)
    rwa [← this]
  rcases hzm.2.lt_or_eq with h3 | h3
  swap
  · exact same (y := q) (by simp) h3.symm
  obtain ⟨l, r, v, hb, h1, h2⟩ := exists_bin_lt h₁ hzm.1 h3
  rcases h1.lt_or_eq with h1 | h1
  swap
  · exact same hb.left_mem h1
  have s : Icc l.1 r.1 ⊆ Icc p.1 q.1 :=
    Icc_subset_Icc (knot_mem h₁ hb.left_mem).1 (knot_mem h₁ hb.right_mem).2
  have g := hR _ hzm
  rw [gap_knot h₂ hf hz, gap, hb.eq h₁ h1.le (.inl h2)] at g
  exact absurd g (mul_ne_zero (hh _ _ _ hb).ne'
    (gap_ne h1 h2 (hf.mono s) (hm.imp (·.mono s) (·.mono s))))

/-- An affine function on an interval is bounded by its values at the ends. -/
theorem affine_le {a b x α β B : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (ha : |α + β * a| ≤ B)
    (hb : |α + β * b| ≤ B) : |α + β * x| ≤ B := by
  rw [abs_le] at *
  rcases le_total 0 β with h | h
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 h, mul_le_mul_of_nonneg_left h2 h]
  · constructor <;> nlinarith [mul_le_mul_of_nonpos_left h1 h, mul_le_mul_of_nonpos_left h2 h]

/-- The distance of the curves is largest at a knot. -/
theorem all_close (h₁ : Ord q p w₁) (h₂ : Ord q p w₂) {B x : ℝ}
    (k₁ : ∀ z ∈ p :: (w₁ ++ [q]), |cum n q p w₁ z.1 - cum n q p w₂ z.1| ≤ B)
    (k₂ : ∀ z ∈ p :: (w₂ ++ [q]), |cum n q p w₁ z.1 - cum n q p w₂ z.1| ≤ B)
    (hx : x ∈ Icc p.1 q.1) : |cum n q p w₁ x - cum n q p w₂ x| ≤ B := by
  obtain ⟨l, r, v, hb, a1, a2, -⟩ := exists_bin h₁ hx.1 hx.2
  obtain ⟨l', r', v', hb', a1', a2', -⟩ := exists_bin h₂ hx.1 hx.2
  have e (y : ℝ) (y1 : max l.1 l'.1 ≤ y) (y2 : y ≤ min r.1 r'.1) :
      cum n q p w₁ y - cum n q p w₂ y =
        (l.2 / n - height n l r * l.1 - (l'.2 / n - height n l' r' * l'.1)) +
          (height n l r - height n l' r') * y := by
    rw [cum_bin h₁ hb ((le_max_left _ _).trans y1) (y2.trans (min_le_left _ _)),
      cum_bin h₂ hb' ((le_max_right _ _).trans y1) (y2.trans (min_le_right _ _))]
    ring
  have hl := max_le a1 a1'
  have hr := le_min a2 a2'
  rw [e x hl hr]
  refine affine_le hl hr ?_ ?_
  · rw [← e _ le_rfl (hl.trans hr)]
    rcases max_choice l.1 l'.1 with h | h <;> rw [h]
    · exact k₁ _ hb.left_mem
    · exact k₂ _ hb'.left_mem
  · rw [← e _ (hl.trans hr) le_rfl]
    rcases min_choice r.1 r'.1 with h | h <;> rw [h]
    · exact k₁ _ hb.right_mem
    · exact k₂ _ hb'.right_mem

theorem eq_of_mem_iff {s s' : List Knot} (h : s.Pairwise fun p q => p.1 < q.1)
    (h' : s'.Pairwise fun p q => p.1 < q.1) (hs : ∀ z, z ∈ s ↔ z ∈ s') : s = s' := by
  have nd {s : List Knot} (h : s.Pairwise fun p q : Knot => p.1 < q.1) : s.Nodup :=
    h.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  exact ((List.perm_ext_iff_of_nodup (nd h) (nd h')).2 hs).eq_of_pairwise
    (fun a b _ _ h1 h2 => absurd h1 h2.not_gt) h h'

theorem IsSeg.pairwise {s : List Knot} (h : IsSeg A p q s) : s.Pairwise fun p q => p.1 < q.1 := by
  have : (s.map Prod.fst).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.1 ((List.isChain_map _).2 (h.chain.imp fun _ _ h => h.1))
  exact List.pairwise_map.1 this

/-- **Rigidity of the curves.** Two best lists between the same ends, without force at the inner
knots and with high bins, have the same curve of counts, if `f` and `f'` vary little. Here `f` need
not be monotone. The lists can still differ by knots between bins of equal height. -/
theorem curves_agree {e : ℝ} (hn : 0 < n) (hpq : p.1 < q.1) (hm : 0 < m)
    (he : e = p.1 ∨ e = q.1)
    (hd1 : ∀ x ∈ Icc p.1 q.1, HasDerivWithinAt f (f' x) (Icc p.1 q.1) x)
    (hd2 : ∀ x ∈ Icc p.1 q.1, HasDerivWithinAt f' (f'' x) (Icc p.1 q.1) x)
    (hc2 : ContinuousOn f'' (Icc p.1 q.1))
    (hint : ∫ x in p.1..q.1, (|f' x| + abs (∫ t in e..x, |f'' t|)) ≤ 1 / 1000 * m)
    (hA : ∀ y ∈ A, ∀ z ∈ A, y.1 < z.1 → y.2 ≤ z.2)
    (hs : IsBest f n A p q (p :: (w₁ ++ [q]))) (hs' : IsBest f n A p q (p :: (w₂ ++ [q])))
    (hst : Stationary f n (p :: (w₁ ++ [q]))) (hst' : Stationary f n (p :: (w₂ ++ [q])))
    (hh : HighBins n (m / 2) (p :: (w₁ ++ [q]))) (hh' : HighBins n (m / 2) (p :: (w₂ ++ [q]))) :
    (∀ t ∈ Icc p.1 q.1, cum n q p w₁ t = cum n q p w₂ t) ∧
      ∀ t ∈ Icc p.1 q.1, gap f n q p w₁ t = gap f n q p w₂ t := by
  have o₁ := hs.1.ord
  have o₂ := hs'.1.ord
  have hf : ContinuousOn f (Icc p.1 q.1) := fun x hx => (hd1 x hx).continuousWithinAt
  have hc : ContinuousOn f' (Icc p.1 q.1) := fun x hx => (hd2 x hx).continuousWithinAt
  have d1 : ∀ x ∈ Ioo p.1 q.1, HasDerivAt f (f' x) x := fun x hx =>
    (hd1 x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have d2 : ∀ x ∈ Ioo p.1 q.1, HasDerivAt f' (f'' x) x := fun x hx =>
    (hd2 x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  set I := ∫ x in p.1..q.1, (|f' x| + abs (∫ t in e..x, |f'' t|)) with hIdef
  have iF : IntervalIntegrable (fun x => |f' x|) volume p.1 q.1 :=
    (hc.abs.mono (by rw [uIcc_of_le hpq.le])).intervalIntegrable
  have iJ : IntervalIntegrable (fun x => |f' x| + abs (∫ t in e..x, |f'' t|)) volume p.1 q.1 := by
    refine iF.add (ContinuousOn.intervalIntegrable (ContinuousOn.abs ?_))
    refine intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (hc2.abs.mono (by rw [uIcc_of_le hpq.le])).intervalIntegrable ?_
    rcases he with rfl | rfl <;> simp
  have hI : ∫ x in p.1..q.1, |f' x| ≤ I :=
    intervalIntegral.integral_mono_on hpq.le iF iJ fun x _ => le_add_of_nonneg_right (abs_nonneg _)
  have I0 : 0 ≤ I :=
    (intervalIntegral.integral_nonneg hpq.le fun _ _ => abs_nonneg _).trans hI
  have hI' : 1000 * I ≤ m := by linarith
  have v₁ : var n q p w₁ ≤ 4 * I := (hs.var_le hn hf d1 hc).trans (by linarith)
  have v₂ : var n q p w₂ ≤ 4 * I := (hs'.var_le hn hf d1 hc).trans (by linarith)
  have P₁ := profile o₁ v₁ hf d1 fun l z r v ⟨u, hu⟩ => hst u l z r v hu
  have P₂ := profile o₂ v₂ hf d1 fun l z r v ⟨u, hu⟩ => hst' u l z r v hu
  have b₁ : ∀ l r v, Bin q p w₁ l r v → m / 2 ≤ height n l r := fun l r v ⟨u, hu⟩ => hh u l r v hu
  have b₂ : ∀ l r v, Bin q p w₂ l r v → m / 2 ≤ height n l r := fun l r v ⟨u, hu⟩ => hh' u l r v hu
  have hK : m / 2 ≤ height n p q := le_mean o₁ fun x hx => by
    obtain ⟨l, r, v, hb, h1, -, h2⟩ := exists_bin o₁ hx.1 hx.2
    rw [hgt, hb.eq o₁ h1 h2]
    exact b₁ _ _ _ hb
  have mp : p.1 ∈ Icc p.1 q.1 := ⟨le_rfl, hpq.le⟩
  have start : cum n q p w₁ p.1 - cum n q p w₂ p.1 = 0 := by
    rw [cum_knot o₁ (by simp), cum_knot o₂ (by simp), sub_self]
  have stop : cum n q p w₁ q.1 - cum n q p w₂ q.1 = 0 := by
    rw [cum_knot o₁ (by simp), cum_knot o₂ (by simp), sub_self]
  -- the largest distance is zero
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨p.1, mp⟩ (P₁.contA.sub P₂.contA).abs
  have hC : ∀ x ∈ Icc p.1 q.1, |cum n q p w₁ x - cum n q p w₂ x| ≤
      |cum n q p w₁ x₀ - cum n q p w₂ x₀| := fun x hx => hmax hx
  set C := |cum n q p w₁ x₀ - cum n q p w₂ x₀| with hCdef
  have C0 : 0 ≤ C := abs_nonneg _
  have R₁ : ∀ t ∈ Icc p.1 q.1, |2 * height n p q * (cum n q p w₁ t - cum n q p w₂ t) -
      2 * gap f n q p w₁ t + 2 * gap f n q p w₂ t| ≤ 52 * (C * I) := fun t ht =>
    (core P₁ P₂ he hpq d2 hc hc2 start stop hC ht).trans (by rw [← hIdef]; linarith)
  have R₂ : ∀ t ∈ Icc p.1 q.1, |2 * height n p q * (cum n q p w₂ t - cum n q p w₁ t) -
      2 * gap f n q p w₂ t + 2 * gap f n q p w₁ t| ≤ 52 * (C * I) := fun t ht => by
    have := R₁ t ht
    rw [← abs_neg] at this
    convert this using 2
    ring
  have k₂ : ∀ z ∈ p :: (w₂ ++ [q]), |cum n q p w₁ z.1 - cum n q p w₂ z.1| ≤ C / 2 := fun z hz =>
    knot_close hn hA hs hs'.1 hf hm hI' I0 C0 hK (fun x hx => (P₁.near x hx).trans (by linarith))
      R₁ hz
  have k₁ : ∀ z ∈ p :: (w₁ ++ [q]), |cum n q p w₁ z.1 - cum n q p w₂ z.1| ≤ C / 2 := fun z hz => by
    rw [abs_sub_comm]
    exact knot_close hn hA hs' hs.1 hf hm hI' I0 C0 hK
      (fun x hx => (P₂.near x hx).trans (by linarith)) R₂ hz
  have C1 : C = 0 := by have : C ≤ C / 2 := all_close o₁ o₂ k₁ k₂ hx₀; linarith
  -- so the curves agree
  have hD : ∀ t ∈ Icc p.1 q.1, cum n q p w₁ t = cum n q p w₂ t := fun t ht =>
    sub_eq_zero.1 (abs_nonpos_iff.1 (C1 ▸ hC t ht))
  have hG : ∀ t ∈ Icc p.1 q.1, gap f n q p w₁ t = gap f n q p w₂ t := fun t ht => by
    have := R₁ t ht
    rw [C1, hD t ht, zero_mul, mul_zero] at this
    linarith [abs_nonpos_iff.1 this]
  exact ⟨hD, hG⟩

/-- **Rigidity.** If `f` is strictly monotone, the knots agree too. -/
theorem rigidity : Rigidity := by
  refine ⟨1 / 1000, by norm_num, ?_⟩
  intro f f' f'' n A p q s s' m e hn hpq hm he hd1 hd2 hc2 hmono _ hint hA hs hs' hst hst' hh hh'
  obtain ⟨w₁, rfl⟩ := hs.1.form hpq
  obtain ⟨w₂, rfl⟩ := hs'.1.form hpq
  obtain ⟨hD, hG⟩ := curves_agree hn hpq hm he hd1 hd2 hc2 hint hA hs hs' hst hst' hh hh'
  have hf : ContinuousOn f (Icc p.1 q.1) := fun x hx => (hd1 x hx).continuousWithinAt
  exact eq_of_mem_iff hs.1.pairwise hs'.1.pairwise fun z =>
    ⟨knot_shared hn hs'.1.ord hs.1.ord hf hmono
      (fun l r v ⟨u, hu⟩ => (half_pos hm).trans_le (hh' u l r v hu))
      (fun t ht => (hD t ht).symm) fun t ht => (hG t ht).symm,
    knot_shared hn hs.1.ord hs'.1.ord hf hmono
      (fun l r v ⟨u, hu⟩ => (half_pos hm).trans_le (hh u l r v hu)) hD hG⟩

end Rigid

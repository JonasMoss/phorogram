module

public import OneCount.Reduce
public import OneCount.Free

/-!
# One number of bins

`noFreeCut`: with a probability that tends to one no best core has a free cut. If `f` is strictly
monotone on the two bins at the cut, then the two means of `f` are different. Else there is a
turning point `t` in one of these bins. Take two shared knots at observations close to `t` on each
side. They enclose the two bins, and all bins between them are high. So `free_null` applies.

`oneNumber` follows with `oneNumber_of`.
-/

open MeasureTheory Set Filter TameBins
open scoped Topology
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below mean)
open Rigid (mean_mem)
open Gap (IsBest IsCore)
open OracleCount.LineCount (LWHP)
open UniqueKnots (High Peak)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {p k q : Knot} {u v : List Knot} {t : ℝ}

/-! ## The means of a strictly monotone function -/

theorem mean_lt (hf : Integrable f) (h1 : p.1 < k.1) (h2 : k.1 < q.1)
    (hm : StrictMonoOn f (Icc p.1 q.1)) : mean f p k < mean f k q := by
  obtain ⟨x, hx⟩ := exists_between h1
  have hk : k.1 ∈ Icc p.1 q.1 := ⟨h1.le, h2.le⟩
  have hxI : x ∈ Icc p.1 q.1 := ⟨hx.1.le, (hx.2.trans h2).le⟩
  have a1 := (mean_mem (a := p) (b := (x, 0)) (l := f p.1) (r := f x) hf hx.1 fun y hy =>
    ⟨hm.monotoneOn ⟨le_rfl, (h1.trans h2).le⟩ ⟨hy.1, hy.2.trans hxI.2⟩ hy.1,
      hm.monotoneOn ⟨hy.1, hy.2.trans hxI.2⟩ hxI hy.2⟩).2
  have a2 := (mean_mem (a := (x, 0)) (b := k) (l := f x) (r := f k.1) hf hx.2 fun y hy =>
    ⟨hm.monotoneOn hxI ⟨hxI.1.trans hy.1, hy.2.trans h2.le⟩ hy.1,
      hm.monotoneOn ⟨hxI.1.trans hy.1, hy.2.trans h2.le⟩ hk hy.2⟩).2
  have a3 := (mean_mem (a := k) (b := q) (l := f k.1) (r := f q.1) hf h2 fun y hy =>
    ⟨hm.monotoneOn hk ⟨h1.le.trans hy.1, hy.2⟩ hy.1,
      hm.monotoneOn ⟨h1.le.trans hy.1, hy.2⟩ ⟨(h1.trans h2).le, le_rfl⟩ hy.2⟩).1
  have a4 := hm hxI hk hx.2
  have l1 := sub_pos.2 hx.1
  have l2 := sub_pos.2 hx.2
  have l3 := sub_pos.2 h1
  refine lt_of_lt_of_le ?_ a3
  simp only [mean] at a1 a2 ⊢
  rw [div_le_iff₀ l1] at a1
  rw [div_le_iff₀ l2] at a2
  rw [div_lt_iff₀ l3, ← intervalIntegral.integral_add_adjacent_intervals (b := x)
    hf.intervalIntegrable hf.intervalIntegrable]
  nlinarith

theorem mean_ne (hf : Integrable f) (h1 : p.1 < k.1) (h2 : k.1 < q.1)
    (hm : StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1)) :
    mean f p k ≠ mean f k q := by
  rcases hm with hm | hm
  · exact (mean_lt hf h1 h2 hm).ne
  · have := mean_lt hf.neg h1 h2 hm.neg
    simp only [mean, Pi.neg_apply, intervalIntegral.integral_neg, neg_div] at this
    exact (neg_lt_neg_iff.1 this).ne'

/-! ## The bins around a turning point -/

/-- The part of a best core between two observations that enclose a free cut. -/
theorem freePart_of {ω A B : ℝ} {a b : Fin n} (h : IsBest f D X (u ++ p :: k :: q :: v))
    (ha : (X a, below X (X a)) ∈ u ++ p :: k :: q :: v) (ha' : X a ≤ p.1)
    (hb : (X b, below X (X b)) ∈ u ++ p :: k :: q :: v) (hb' : q.1 ≤ X b)
    (hA : A ≤ X a) (hB : X b ≤ B)
    (hH : ∀ u' p' z' v', IsBest f D X (u' ++ p' :: z' :: v') → X a ≤ p'.1 → z'.1 ≤ X b →
      High f n ω p' z')
    (c1 : p.2 < k.2) (c2 : k.2 < q.2) (ht : t ∈ Ioo p.1 q.1)
    (h1 : FreeCuts.height n p k = FreeCuts.height n k q) (h2 : mean f p k = mean f k q) :
    ∃ P Q s, FreePart f D ω A B t X P Q s := by
  obtain ⟨u₀, m, v₀, u₁, v₁, e, e'⟩ :=
    enclose (r := [k]) (FlatPiece.core_iff.1 h.1).2.1 ha hb ha' hb'
  simp only [List.singleton_append] at e e'
  have hs := Gap.isBest_part (e ▸ h)
  have mem := Gap.inside hs.1.chain
  refine ⟨_, _, _, hs, fun u' p' z' v' e1 => ?_, ⟨a, rfl⟩, ⟨b, rfl⟩, fun y hy => ?_,
    u₁, p, k, q, v₁, e', c1, c2, ht, h1, h2⟩
  · refine hH (u₀ ++ u') p' z' (v' ++ v₀) ?_ (mem p' (by rw [e1]; simp)).1
      (mem z' (by rw [e1]; simp)).2
    have : (u₀ ++ u') ++ p' :: z' :: (v' ++ v₀) = u₀ ++ (u' ++ p' :: z' :: v') ++ v₀ := by simp
    rw [this, ← e1]
    simpa using e ▸ h
  · exact ⟨hA.trans (mem y hy).1, (mem y hy).2.trans hB⟩

/-- No free cut in two bins around `t`. -/
def NoFreeAt (f : ℝ → ℝ) (D : Set ℝ) (t : ℝ) (X : Fin n → ℝ) : Prop := ∀ u p k q v,
  IsBest f D X (u ++ p :: k :: q :: v) → t ∈ Ioo p.1 q.1 → p.2 < k.2 →
    FreeCuts.height n p k = FreeCuts.height n k q → mean f p k ≠ mean f k q

theorem noFreeAt (h : Plain f D) (ht : t ∈ interior D) : LWHP f fun _ X => NoFreeAt f D t X := by
  have hf := h.shape.density
  have hD := h.domain.interval
  obtain ⟨Z, hZ⟩ := exists_parts h
  -- a small interval around `t`
  obtain ⟨δ, hδ, hI, hz⟩ : ∃ δ > 0, Icc (t - 4 * δ) (t + 4 * δ) ⊆ interior D ∧
      ∀ z ∈ Z, z ∈ Icc (t - 4 * δ) (t + 4 * δ) → z = t := by
    have e : ∀ᶠ x in 𝓝 t, x ∈ interior D ∧ ∀ z ∈ Z, x = z → z = t := by
      refine Filter.Eventually.and (isOpen_interior.mem_nhds ht)
        ((Filter.eventually_all_finset Z).2 fun z _ => ?_)
      by_cases hzt : z = t
      · exact .of_forall fun _ _ => hzt
      · filter_upwards [isOpen_ne.mem_nhds (Ne.symm hzt)] with x hx h' using absurd h' hx
    obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff_ball.1 e
    have key {x : ℝ} (hx : x ∈ Icc (t - 4 * (ε / 8)) (t + 4 * (ε / 8))) := hs x (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact ⟨ε / 8, by positivity, fun x hx => (key hx).1, fun z hz hx => (key hx).2 z hz rfl⟩
  set A := t - 4 * δ with hA
  set B := t + 4 * δ with hB
  have hID := hI.trans interior_subset
  have s1 := hZ.strict h.cont (show A < t by linarith)
    ((Icc_subset_Icc_right (by linarith)).trans hID) fun z hz' hx =>
      hx.2.ne (hz z hz' ⟨hx.1.le, by linarith [hx.2]⟩)
  have s2 := hZ.strict h.cont (show t < B by linarith)
    ((Icc_subset_Icc_left (by linarith)).trans hID) fun z hz' hx =>
      hx.1.ne' (hz z hz' ⟨by linarith [hx.1], hx.2.le⟩)
  -- a continuous function on the line
  have hAB : A ≤ B := by linarith
  set g : ℝ → ℝ := IccExtend hAB ((Icc A B).domRestrict f) with hg
  have cg : Continuous g := (h.cont.mono hID).domRestrict.Icc_extend'
  have eg : ∀ x ∈ Icc A B, f x = g x := fun x hx => by rw [hg, IccExtend_of_mem _ _ hx]; rfl
  have eL {x : ℝ} (hx : x ∈ Icc A t) := eg x ⟨hx.1, by linarith [hx.2]⟩
  have eR {x : ℝ} (hx : x ∈ Icc t B) := eg x ⟨by linarith [hx.1], hx.2⟩
  have cases : (StrictMonoOn f (Icc A B) ∨ StrictAntiOn f (Icc A B)) ∨
      (Peak g A t B ∨ Peak (fun x => -g x) A t B) := by
    have un : Icc A t ∪ Icc t B = Icc A B := Icc_union_Icc_eq_Icc (by linarith) (by linarith)
    have g1 : IsGreatest (Icc A t) t := isGreatest_Icc (by linarith)
    have g2 : IsLeast (Icc t B) t := isLeast_Icc (by linarith)
    rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
    · exact .inl (.inl (un ▸ s1.union s2 g1 g2))
    · exact .inr (.inl ⟨s1.congr fun x hx => eL hx, s2.congr fun x hx => eR hx⟩)
    · exact .inr (.inr ⟨(s1.congr fun x hx => eL hx).neg, (s2.congr fun x hx => eR hx).neg⟩)
    · exact .inl (.inr (un ▸ s1.union s2 g1 g2))
  -- the shared knots
  obtain ⟨ω, hω⟩ := high_likely h (show A < B by linarith) hID
    (fun x hx => h.pos x (hI hx)) (show 0 < 2 * δ by positivity)
  have obs {a b : ℝ} (hab : a < b) (ha : A ≤ a) (hb : b ≤ B) :
      LWHP f fun _ X => ∃ i, X i ∈ Ioo a b ∧ ∀ s, IsBest f D X s → (X i, below X (X i)) ∈ s := by
    obtain ⟨p, q, h1, h2, h3, hcv⟩ := hZ.exists_curved hab
      (Ioo_subset_Icc_self.trans ((Icc_subset_Icc ha hb).trans hID))
    exact (obs_likely hf h.domain hcv le_rfl h2 le_rfl).transfer
      (.of_forall fun n X ⟨i, hi, hs⟩ => ⟨i, Ioo_subset_Ioo h1 h3 hi, hs⟩)
  have mono : (StrictMonoOn f (Icc A B) ∨ StrictAntiOn f (Icc A B)) ∨
      LWHP f fun n X => ∀ P Q s, ¬ FreePart (n := n) f D ω A B t X P Q s :=
    cases.imp_right fun hP => LWHP.of_ae fun n => free_null hf hD h.cont cg eg hP
  have knots := ((obs (show A + 2 * δ < A + 3 * δ by linarith) (by linarith) (by linarith)).and
    (obs (show A + 3 * δ < t by linarith) (by linarith) (by linarith))).and
    ((obs (show t < B - 3 * δ by linarith) (by linarith) (by linarith)).and
    (obs (show B - 3 * δ < B - 2 * δ by linarith) (by linarith) (by linarith)))
  -- the two bins at the cut lie between the outer shared knots
  have enc {n : ℕ} {X : Fin n → ℝ} {a a' b' b : Fin n} (l1 : X a < X a') (l2 : X a' < t)
      (l3 : t < X b') (l4 : X b' < X b)
      (ha : ∀ s, IsBest f D X s → (X a, below X (X a)) ∈ s)
      (ha' : ∀ s, IsBest f D X s → (X a', below X (X a')) ∈ s)
      (hb' : ∀ s, IsBest f D X s → (X b', below X (X b')) ∈ s)
      (hb : ∀ s, IsBest f D X s → (X b, below X (X b)) ∈ s) {u v : List Knot} {p k q : Knot}
      (hs : IsBest f D X (u ++ p :: k :: q :: v)) (ht : t ∈ Ioo p.1 q.1) :
      X a ≤ p.1 ∧ q.1 ≤ X b := by
    have e : u ++ p :: k :: q :: v = (u ++ [p]) ++ k :: q :: v := by simp
    have k1 := le_prev (e ▸ hs.1) (e ▸ ha' _ hs) (l2.trans ht.2)
    have k2 := next_le hs.1 (hb' _ hs) (ht.1.trans l3)
    exact ⟨le_prev hs.1 (ha _ hs) (l1.trans_le k1),
      next_le (e ▸ hs.1) (e ▸ hb _ hs) (k2.trans_lt l4)⟩
  rcases mono with hm | hnull
  · refine knots.transfer (.of_forall fun n X => ?_)
    rintro ⟨⟨⟨a, ha, ha1⟩, a', ha', ha1'⟩, ⟨b', hb', hb1'⟩, b, hb, hb1⟩ u p k q v hs ht - -
    obtain ⟨h1, h2⟩ := enc (ha.2.trans ha'.1) ha'.2 hb'.1 (hb'.2.trans hb.1) ha1 ha1' hb1' hb1 hs ht
    have sub : Icc p.1 q.1 ⊆ Icc A B := Icc_subset_Icc (by linarith [ha.1]) (by linarith [hb.2])
    exact mean_ne hf.integrable (step hs.1).1
      (step (u := u ++ [p]) (by simpa using hs.1)).1 (hm.imp (·.mono sub) (·.mono sub))
  · refine (knots.and (hω.and hnull)).transfer ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X
    rintro ⟨⟨⟨⟨a, ha, ha1⟩, a', ha', ha1'⟩, ⟨b', hb', hb1'⟩, b, hb, hb1⟩, hH, hN⟩ u p k q v hs ht
      c1 hh hm
    obtain ⟨h1, h2⟩ := enc (ha.2.trans ha'.1) ha'.2 hb'.1 (hb'.2.trans hb.1) ha1 ha1' hb1' hb1 hs ht
    have l1 := (step hs.1).1
    have l2 := (step (u := u ++ [p]) (by simpa using hs.1)).1
    have c2 : k.2 < q.2 := lt_of_height hn l2 (hh ▸ height_pos hn l1 c1)
    obtain ⟨P, Q, s, hF⟩ := freePart_of (ω := ω) (A := A) (B := B) hs (ha1 _ hs) h1 (hb1 _ hs) h2
      (by linarith [ha.1]) (by linarith [hb.2]) (fun u' p' z' v' hs' k1 k2 =>
        (hH u' p' z' v' hs' (by linarith [ha.1]) (by linarith [hb.2, (step hs'.1).1])
          (.inl (by linarith [ha.1]))).2) c1 c2 ht hh hm
    exact hN P Q s hF

/-- **No free cuts.** -/
theorem noFreeCut : NoFreeCut := by
  classical
  intro f D h
  have hf := h.shape.density
  obtain ⟨Z, hZ⟩ := exists_parts h
  refine (LWHP.ball (Z.filter (· ∈ interior D)) fun t ht =>
    noFreeAt h (Finset.mem_filter.1 ht).2).transfer (.of_forall fun n X hX => ?_)
  intro u p k q v hs c1 hh
  have l1 := (step hs.1).1
  have l2 := (step (u := u ++ [p]) (by simpa using hs.1)).1
  have hI : Icc p.1 q.1 ⊆ D :=
    h.domain.interval.out (hs.1.place p (by simp)) (hs.1.place q (by simp))
  by_cases ht : ∃ t ∈ Z, t ∈ Ioo p.1 q.1
  · obtain ⟨t, htZ, ht⟩ := ht
    have hi := interior_maximal (Ioo_subset_Icc_self.trans hI) isOpen_Ioo ht
    exact hX t (Finset.mem_filter.2 ⟨htZ, hi⟩) u p k q v hs ht c1 hh
  · push Not at ht
    exact mean_ne hf.integrable l1 l2 (hZ.strict h.cont (l1.trans l2) hI ht)

/-- **One number of bins.** -/
theorem oneNumber : OneNumber := oneNumber_of noFreeCut

end OneCount

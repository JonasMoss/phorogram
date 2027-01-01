import MenuOrder.Place
import GridH1.GoodSpot
import GridH1.GridForce

/-! # Blocks where the slope is close to a, and the knots in them

Most blocks of a small interval are kept: f' is close to a in mean square, and most points are
calm (`few_dropped`). A histogram with least loss among those with knots in S has a knot in every long
stretch of a kept block, if the noise grows at most linearly (`Best.force`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {P : Bins} {S O : Set ℝ}
  {a A B hi lo T L d κ p l r q H c x : ℝ}

/-- A kept block. -/
structure Kept (f g : ℝ → ℝ) (a A B hi : ℝ) (O : Set ℝ) (T L d κ p : ℝ) : Prop where
  small : T*hi*volume.real (O ∩ win f T A B L d p) ≤ 1
  slope : T*(∫ x in win f T A B L d p, (g x - a)^2) ≤ κ

theorem few_dropped (hD : Dens f g) (hAB : A ≤ B) (hT : 0 < T) (hhi : 0 < hi) (hκ : 0 < κ)
    (hO : MeasurableSet O) (I : Finset ℝ) (hI : ∀ p ∈ I, ¬ Kept f g a A B hi O T L d κ p)
    (hdis : (I : Set ℝ).PairwiseDisjoint (fun p => Ioc (p-4*L) (p+2*d+4*L))) :
    (I.card:ℝ) ≤ T*(hi*volume.real (O ∩ Icc A B) + 1/κ*∫ x in A..B, (g x - a)^2) := by
  have hi1 := win_int (a := a) hD hAB
  let W := win f T A B L d
  have hW (p) : MeasurableSet (W p) := win_meas hD.cont
  have hWd : (I : Set ℝ).PairwiseDisjoint W := by
    intro p hp q hq hpq
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp (hdis hp hq hpq) hx.2 hy.2
  have hfin : volume (O ∩ Icc A B) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right (by simp)
  have h1 : ∑ p ∈ I, volume.real (O ∩ W p) ≤ volume.real (O ∩ Icc A B) := by
    rw [← measureReal_biUnion_finset (fun p hp q hq hpq => (hWd hp hq hpq).mono inter_subset_right
      inter_subset_right) (fun p _ => hO.inter (hW p))
      (fun p _ => measure_ne_top_of_subset (inter_subset_inter_right _ inter_subset_left) hfin)]
    exact measureReal_mono (iUnion₂_subset fun p _ => inter_subset_inter_right _ inter_subset_left)
      hfin
  have h2 : ∑ p ∈ I, ∫ x in W p, (g x - a)^2 ≤ ∫ x in A..B, (g x - a)^2 := by
    rw [← integral_biUnion_finset I (fun p _ => hW p) hWd
      (fun p _ => hi1.mono_set inter_subset_left), intervalIntegral.integral_of_le hAB,
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hi1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (iUnion₂_subset fun p _ => inter_subset_left))
  have h3 : ∀ p ∈ I, (1:ℝ) ≤ T*hi*volume.real (O ∩ W p) + T/κ*∫ x in W p, (g x - a)^2 := by
    intro p hp
    have n1 : 0 ≤ T*hi*volume.real (O ∩ W p) := by positivity
    have n0 : 0 ≤ ∫ x in W p, (g x - a)^2 := setIntegral_nonneg (hW p) fun _ _ => sq_nonneg _
    have n2 : 0 ≤ T/κ*∫ x in W p, (g x - a)^2 := by positivity
    by_contra! hlt
    refine hI p hp ⟨by linarith, ?_⟩
    have : T/κ*(∫ x in W p, (g x - a)^2) ≤ 1 := by linarith
    rwa [div_mul_eq_mul_div, div_le_one hκ] at this
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at h4
  refine h4.trans ?_
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T*hi)
  have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ T/κ)
  refine (add_le_add h5 h6).trans (le_of_eq (by ring))

/-- A bin over a stretch of length 2q' of a kept block has slope close to a. -/
theorem Kept.near (hk : Kept f g a A B hi O T L d κ p) (hD : Dens f g) (s : Spot f lo hi A B)
    (hc : Calm g a A B O) (hT : 0 < T) {w : ℝ} (hw1 : 1 ≤ w) (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B)
    (h1 : T*prim f l ≤ q) (h2 : q+2*w ≤ T*prim f r)
    (hq : p-4*L ≤ q) (hq' : q+2*w ≤ p+2*d+4*L) : NearSlope g a l r := by
  have hhi := s.hi_pos
  obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := q) hD.cont hlr.le ⟨h1, by linarith⟩
  obtain ⟨y, hy, hyt⟩ := time_onto (T := T) (t := q+2*w) hD.cont hlr.le ⟨by linarith, h2⟩
  have hxy : x < y := lt_of_not_ge fun hle => by
    have := mul_le_mul_of_nonneg_left (hD.mono hle) hT.le; linarith
  have hw := (s.time hD.cont hT.le (hl.trans hx.1) hxy.le (hy.2.trans hr)).2
  obtain ⟨z, hz, hzO⟩ : ∃ z ∈ Ioc x y, z ∉ O := by
    by_contra! hall
    have hsub : Ioc x y ⊆ O ∩ win f T A B L d p := by
      intro z hz
      refine ⟨hall z hz, ⟨(hl.trans hx.1).trans hz.1.le, hz.2.trans (hy.2.trans hr)⟩, ?_⟩
      have e1 := mul_lt_mul_of_pos_left (hD.prim_lt hz.1 (.inl (s.fpos
        ⟨hl.trans hx.1, hxy.le.trans (hy.2.trans hr)⟩))) hT
      have e2 := mul_le_mul_of_nonneg_left (hD.mono hz.2) hT.le
      exact ⟨by linarith, by linarith⟩
    have h3 : volume.real (Ioc x y) ≤ volume.real (O ∩ win f T A B L d p) :=
      measureReal_mono hsub (measure_ne_top_of_subset
        (inter_subset_right.trans inter_subset_left) (by simp : volume (Icc A B) ≠ ⊤))
    rw [Real.volume_real_Ioc_of_le hxy.le] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ T*hi)
    have h5 := hk.small
    linarith
  exact hc.near hD hl hlr hr ⟨(hl.trans hx.1).trans hz.1.le, hz.2.trans (hy.2.trans hr)⟩ hzO
    (by linarith [hx.1, hz.1]) (by linarith [hy.2, hz.2])

/-- The mean deviation of the slope over a piece of a kept block. -/
theorem Kept.dev (hk : Kept f g a A B hi O T L d κ p) (hD : Dens f g) (s : Spot f lo hi A B)
    (hT : 0 < T) (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B) (h1 : p-4*L ≤ T*prim f l)
    (h2 : T*prim f r ≤ p+2*d+4*L) : (T*∫ x in l..r, |g x - a|)^2 ≤ (8*L+2*d)/lo*κ := by
  have hlo := s.pos
  have hi1 := win_int (a := a) hD s.lt.le
  have hsub : Ioc l r ⊆ win f T A B L d p := by
    intro z hz
    refine ⟨⟨hl.trans hz.1.le, hz.2.trans hr⟩, ?_⟩
    have e1 := mul_lt_mul_of_pos_left (hD.prim_lt hz.1 (.inl (s.fpos ⟨hl, hlr.le.trans hr⟩))) hT
    have e2 := mul_le_mul_of_nonneg_left (hD.mono hz.2) hT.le
    exact ⟨by linarith, by linarith⟩
  have h3 : (∫ x in l..r, (g x - a)^2) ≤ ∫ x in win f T A B L d p, (g x - a)^2 := by
    rw [intervalIntegral.integral_of_le hlr.le]
    exact setIntegral_mono_set (hi1.mono_set inter_subset_left)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have h4 := integral_cauchy hlr (hD.dev_int a l r) (by
    simp only [sq_abs]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr.le).mpr
      (hi1.mono_set (hsub.trans inter_subset_left)))
  simp only [sq_abs] at h4
  have h5 := (s.time hD.cont hT.le hl hlr.le hr).1
  have h6 : T*(r-l) ≤ (8*L+2*d)/lo := by rw [le_div_iff₀ hlo]; linarith
  have h7 := (mul_le_mul_of_nonneg_left h3 hT.le).trans hk.slope
  have h8 : 0 ≤ T*∫ x in l..r, (g x - a)^2 :=
    mul_nonneg hT.le (intervalIntegral.integral_nonneg_of_forall hlr.le fun _ => sq_nonneg _)
  have h9 : 0 ≤ T*(r-l) := mul_nonneg hT.le (by linarith)
  calc _ = T^2*(∫ x in l..r, |g x - a|)^2 := by ring
    _ ≤ T^2*((r-l)*∫ x in l..r, (g x - a)^2) := by gcongr
    _ = (T*(r-l))*(T*∫ x in l..r, (g x - a)^2) := by ring
    _ ≤ _ := mul_le_mul h6 h7 h8 (h9.trans h6)

/-! ### Knots -/

theorem Best.split (h : Best f X S P) (he : (l,r) ∈ P) (hlx : l < x) (hxr : x < r) (hx : x ∈ S) :
    binLossOf f X l r ≤ binLossOf f X l x + binLossOf f X x r := by
  have h₁ : (l,x) ∉ P := by
    intro hm
    have hsep := h.valid.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have h₂ : (x,r) ∉ P := by
    intro hm
    have hsep := h.valid.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have hn : (l,x) ∉ insert (x,r) (P.erase (l,r)) := by simp [h₁, hlx.ne]
  have hm : (x,r) ∉ P.erase (l,r) := by simp [h₂]
  have hb := h.bound _ (h.valid.split he hlx hxr hx)
  unfold lossOf splitBin at hb
  rw [← Finset.add_sum_erase P _ he, Finset.sum_insert hn, Finset.sum_insert hm] at hb
  linarith

/-- There is a knot with time between q and q + 2w. -/
theorem Best.force (h : Best f X S P) (hD : Dens f g) (s : Spot f lo hi A B) {w : ℝ}
    (hw : Wide a hi H (w/2)) (hT : 0 < T) (hx : x ∈ S) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (h1 : q + w/2 ≤ T*prim f x) (h2 : T*prim f x ≤ q + 3/2*w)
    (hin : ∀ e ∈ P, x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (hs : ∀ l r, A ≤ l → l < r → r ≤ B → T*prim f l ≤ q → q+2*w ≤ T*prim f r → NearSlope g a l r)
    (hz : ∀ y ∈ Icc A B, |discr f X T y - c| ≤ H + |T*prim f y - T*prim f x|) :
    ∃ z, SharpRisk.IsKnot P z ∧ q < T*prim f z ∧ T*prim f z < q+2*w := by
  have hw1 := hw.one
  obtain ⟨⟨l,r⟩, he, hlx, hxr⟩ := h.valid.covers x ⟨hx0, hx1⟩
  obtain ⟨hAl, hrB⟩ := hin _ he ⟨hlx, hxr⟩
  obtain ⟨-, hlr, -⟩ := h.valid.proper _ he
  simp only at hlx hxr hAl hrB hlr
  have hm {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  by_contra! hno
  have hl : T*prim f l ≤ q := by
    by_contra! hc
    have := hno l ⟨_, he, .inl rfl⟩ hc
    linarith [hm hlx]
  have hr : q+2*w ≤ T*prim f r := by
    refine hno r ⟨_, he, .inr rfl⟩ ?_
    linarith [hm hxr.le]
  have hlx' : l < x := hlx.lt_of_ne fun e => by rw [e] at hl; linarith
  have := GridH1.wide_gain hD s hw hT hAl hlx' hxr hrB (by linarith) (by linarith)
    (hs l r hAl hlr hrB hl hr) hz
  linarith [h.split he hlx' hxr hx]

end OracleCount.MenuOrder

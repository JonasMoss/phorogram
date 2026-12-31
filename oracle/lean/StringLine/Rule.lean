module

public import StringLine.Ends
public import TautString.Measurable

/-! # The string on [l,u] exists, is unique and is measurable

`exists_line_rule`: let l and u be measurable functions of the sample, at most the least and at least
the greatest observation. For distinct observations and ε ≥ 1/n there is a string of radius ε on
[l,u], and the slope and the histogram of every such string equal two fixed functions that are
measurable in the sample and x. The interval is mapped to [0,1], and observations at 0 and 1 are
moved inside. Then the result for [0,1] applies. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {n m : ℕ} {X Y : Fin n → ℝ} {ε l u x y g δ : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ}

/-! ### Affine maps -/

/-- The image of a bin under y ↦ o + W y. -/
def aff (o W : ℝ) (e : ℝ × ℝ) : ℝ × ℝ := (o+W*e.1, o+W*e.2)
def unaff (o W : ℝ) (e : ℝ × ℝ) : ℝ × ℝ := ((e.1-o)/W, (e.2-o)/W)

theorem unaff_aff {W : ℝ} (hW : 0 < W) (o : ℝ) (e : ℝ × ℝ) : unaff o W (aff o W e) = e := by
  simp only [unaff, aff, add_sub_cancel_left, mul_div_cancel_left₀ _ hW.ne', Prod.mk.eta]

theorem aff_inj {W : ℝ} (hW : 0 < W) (o : ℝ) : Function.Injective (aff o W) := fun a b h => by
  rw [← unaff_aff hW o a, h, unaff_aff hW]

theorem stepFn_aff {W : ℝ} (hW : 0 < W) (o : ℝ) (B : Bins) (v v' : ℝ × ℝ → ℝ)
    (hv : ∀ e ∈ B, v' (aff o W e) = v e / W) (x : ℝ) :
    stepFn (B.image (aff o W)) v' x = stepFn B v ((x-o)/W) / W := by
  classical
  unfold stepFn
  rw [Finset.sum_image fun a _ b _ h => aff_inj hW o h, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 : x ∈ Ico (aff o W e).1 (aff o W e).2 ↔ (x-o)/W ∈ Ico e.1 e.2 := by
    simp only [aff, mem_Ico, le_div_iff₀ hW, div_lt_iff₀ hW]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h2 : (x-o)/W ∈ Ico e.1 e.2
  · rw [indicator_of_mem h2, indicator_of_mem (h1.mpr h2), hv e he]
  · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 (h1.mp h3), zero_div]

theorem count_aff {W : ℝ} (hW : 0 < W) (o : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    upCdf (fun i => o+W*X i) (o+W*x) = upCdf X x ∧ loCdf (fun i => o+W*X i) (o+W*x) = loCdf X x := by
  simp [upCdf, loCdf, hW]

theorem tallMass_aff {W : ℝ} (hW : 0 < W) (o : ℝ) (X : Fin n → ℝ) (B : Bins) (v v' : ℝ × ℝ → ℝ)
    (hv : ∀ e ∈ B, v' (aff o W e) = v e / W) {e : ℝ × ℝ} (he : e ∈ B) :
    tallMass (fun i => o+W*X i) (B.image (aff o W)) v' (aff o W e) = tallMass X B v e := by
  classical
  have h1 (i) (e : ℝ × ℝ) : o+W*X i ∈ Icc (aff o W e).1 (aff o W e).2 ↔ X i ∈ Icc e.1 e.2 := by
    simp [aff, mem_Icc, hW]
  have h2 (i) : (∀ e' ∈ B.image (aff o W), o+W*X i ∈ Icc e'.1 e'.2 → v' e' ≤ v' (aff o W e)) ↔
      ∀ e' ∈ B, X i ∈ Icc e'.1 e'.2 → v e' ≤ v e := by
    rw [Finset.forall_mem_image]
    refine forall₂_congr fun d hd => ?_
    rw [h1, hv d hd, hv e he, div_le_div_iff_of_pos_right hW]
  unfold tallMass
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [h1, h2]

/-- **Strings are carried by affine maps.** -/
theorem IsStringOn.map (h : IsStringOn X ε l u B v) {W : ℝ} (hW : 0 < W) (o : ℝ) :
    IsStringOn (fun i => o+W*X i) ε (o+W*l) (o+W*u) (B.image (aff o W))
      (fun e => v (unaff o W e) / W) ∧
    (∀ x, stepFn (B.image (aff o W)) (fun e => v (unaff o W e) / W) x = stepFn B v ((x-o)/W)/W) ∧
    ∀ x, tautHist (fun i => o+W*X i) (B.image (aff o W)) (fun e => v (unaff o W e) / W) x =
      tautHist X B v ((x-o)/W)/W := by
  classical
  have hv : ∀ e ∈ B, (fun e => v (unaff o W e) / W) (aff o W e) = v e / W := fun e _ => by
    simp only [unaff_aff hW]
  have hs := stepFn_aff hW o B v (fun e => v (unaff o W e) / W) hv
  have hp (x : ℝ) : pathOn (o+W*l) (B.image (aff o W)) (fun e => v (unaff o W e) / W) (o+W*x) =
      pathOn l B v x := by
    unfold pathOn
    have h1 := intervalIntegral.mul_integral_comp_add_mul (a := l) (b := x) (f :=
        fun y => stepFn (B.image (aff o W)) (fun e => v (unaff o W e) / W) y) W o
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hs, add_sub_cancel_left, mul_div_cancel_left₀ _ hW.ne']
    field_simp
  have hx (x : ℝ) (hx : x ∈ Ioo (o+W*l) (o+W*u)) : ∃ y ∈ Ioo l u, x = o+W*y :=
    ⟨(x-o)/W, ⟨by rw [lt_div_iff₀ hW]; linarith [hx.1], by rw [div_lt_iff₀ hW]; linarith [hx.2]⟩,
      by field_simp; ring⟩
  refine ⟨⟨⟨fun e he => ?_, fun e he d hd => ?_, fun x hx' => ?_⟩, by rw [hp]; exact h.last,
    fun x hx' => ?_, fun x hx' => ?_, fun e he e' he' hee => ?_⟩, hs, fun x => ?_⟩
  · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1, h2, h3⟩ := h.part.proper e he'
    simp only [aff]
    exact ⟨by gcongr, by gcongr, by gcongr⟩
  · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d, hd', rfl⟩ := Finset.mem_image.mp hd
    rcases h.part.sep e he' d hd' with h1 | h1 | h1
    · exact .inl (by rw [h1])
    · exact .inr (.inl (by simp only [aff]; gcongr))
    · exact .inr (.inr (by simp only [aff]; gcongr))
  · obtain ⟨e, he, h1⟩ := h.part.covers ((x-o)/W)
      ⟨by rw [le_div_iff₀ hW]; linarith [hx'.1], by rw [div_lt_iff₀ hW]; linarith [hx'.2]⟩
    refine ⟨_, Finset.mem_image_of_mem _ he, ?_⟩
    rw [mem_Ico, le_div_iff₀ hW, div_lt_iff₀ hW] at h1
    simp only [aff]
    constructor <;> linarith [h1.1, h1.2]
  · obtain ⟨y, hy, rfl⟩ := hx x hx'
    rw [hp, (count_aff hW o X y).1]; exact h.low y hy
  · obtain ⟨y, hy, rfl⟩ := hx x hx'
    rw [hp, (count_aff hW o X y).2]; exact h.high y hy
  · obtain ⟨e, he1, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨e', he2, rfl⟩ := Finset.mem_image.mp he'
    have h1 : e.2 = e'.1 := by
      simp only [aff] at hee
      exact mul_left_cancel₀ hW.ne' (add_left_cancel hee)
    have h2 := h.turn e he1 e' he2 h1
    simp only [unaff_aff hW, div_lt_div_iff_of_pos_right hW]
    simp only [aff]
    rwa [hp, (count_aff hW o X _).1, (count_aff hW o X _).2]
  · unfold tautHist
    refine stepFn_aff hW o B _ _ (fun e he => ?_) x
    rw [tallMass_aff hW o X B v _ hv he]
    simp only [aff]
    rw [show o+W*e.2-(o+W*e.1) = (e.2-e.1)*W by ring, div_div]

/-! ### Two samples with the same string -/

/-- If B, v is a string for X and for Y, then both histograms agree. -/
theorem hist_same (hX : IsStringOn X ε l u B v) (hY : IsStringOn Y ε l u B v) (hlu : l < u)
    (wX : Within X l u) (wY : Within Y l u) (iX : Function.Injective X) (iY : Function.Injective Y)
    (hn : 0 < n) (hε : 1/n ≤ ε) : tautHist X B v = tautHist Y B v := by
  obtain ⟨m, t, hT, h1, h2⟩ := hX.taut hlu wX iX hn hε
  obtain ⟨m', t', hT', -, -⟩ := hY.taut hlu wY iY hn hε
  have hTY : LTaut (upCdf Y) (loCdf Y) (pathOn l B v) ε l u m t (fun i => v (t i, t (i+1))) :=
    ⟨hT.pos, hT.mono, hT.lt, hT.zero, hT.one, hT.lin, hT'.low, hT'.high,
      fun i hi => hY.turn _ (h1 i (by omega)) _ (h1 (i+1) hi) rfl⟩
  unfold tautHist
  funext x
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨i, hi, rfl⟩ := h2 e he
  beta_reduce
  rw [hT.tallMass_eq (by rw [pathOn_left, loCdf_low fun i => (wX i).1])
      (by rw [hX.last, upCdf_high hn fun i => (wX i).2]) h1 h2 hi,
    hTY.tallMass_eq (by rw [pathOn_left, loCdf_low fun i => (wY i).1])
      (by rw [hY.last, upCdf_high hn fun i => (wY i).2]) h1 h2 hi]

/-! ### Moving the observations at 0 and 1 inside -/

/-- The distance of y from 0 and 1, where a zero distance is replaced by 1. -/
def room (y : ℝ) : ℝ := (if y = 0 then 1 else y) * (if y = 1 then 1 else 1-y)

theorem room_mem (hy : y ∈ Icc (0:ℝ) 1) : 0 < room y ∧ room y ≤ 1 ∧ (y ≠ 0 → room y ≤ y) ∧
    (y ≠ 1 → room y ≤ 1-y) := by
  unfold room
  by_cases h0 : y = 0
  · subst h0; simp
  by_cases h1 : y = 1
  · subst h1; simp
  have h2 : 0 < y := hy.1.lt_of_ne (Ne.symm h0)
  have h3 : y < 1 := hy.2.lt_of_ne h1
  simp only [h0, h1, ite_false]
  exact ⟨mul_pos h2 (by linarith), by nlinarith, fun _ => by nlinarith, fun _ => by nlinarith⟩

/-- The smallest gap, up to a factor. -/
def gapOf (X : Fin n → ℝ) : ℝ := (∏ i, room (X i)) / 2

theorem gapOf_facts (hX : Within X 0 1) : 0 < gapOf X ∧ gapOf X ≤ 1/2 ∧
    ∀ i, (X i ≠ 0 → 2*gapOf X ≤ X i) ∧ (X i ≠ 1 → 2*gapOf X ≤ 1-X i) := by
  have h1 : 0 < ∏ i, room (X i) := Finset.prod_pos fun i _ => (room_mem (hX i)).1
  have h2 (i) : ∏ i, room (X i) ≤ room (X i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_of_le_one_right (room_mem (hX i)).1.le ?_
    exact Finset.prod_le_one₀ (fun j _ => (room_mem (hX j)).1.le) fun j _ => (room_mem (hX j)).2.1
  have h3 : ∏ i, room (X i) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (room_mem (hX j)).1.le) fun j _ => (room_mem (hX j)).2.1
  unfold gapOf
  refine ⟨by linarith, by linarith, fun i => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩
  · linarith [h2 i, (room_mem (hX i)).2.2.1 h4]
  · linarith [h2 i, (room_mem (hX i)).2.2.2 h4]

/-- How far the observations are moved. -/
def nudge (ε : ℝ) (X : Fin n → ℝ) : ℝ := gapOf X * ε / (4*(1+ε))

/-- The sample with observations at 0 and 1 moved inside. -/
def inner (ε : ℝ) (X : Fin n → ℝ) (i : Fin n) : ℝ := max (nudge ε X) (min (1 - nudge ε X) (X i))

theorem nudge_facts (hX : Within X 0 1) (hε : 0 < ε) : 0 < nudge ε X ∧ nudge ε X < gapOf X ∧
    (1+ε) * nudge ε X < ε * (gapOf X - nudge ε X) := by
  obtain ⟨h1, -, -⟩ := gapOf_facts hX
  have h2 : nudge ε X * (4*(1+ε)) = gapOf X * ε := div_mul_cancel₀ _ (by positivity)
  have h3 : 0 < nudge ε X := by unfold nudge; positivity
  refine ⟨h3, by nlinarith, by nlinarith⟩

theorem inner_cases (hX : Within X 0 1) (hε : 0 < ε) (i : Fin n) :
    (X i = 0 ∧ inner ε X i = nudge ε X) ∨ (X i = 1 ∧ inner ε X i = 1 - nudge ε X) ∨
    (2*gapOf X ≤ X i ∧ X i ≤ 1-2*gapOf X ∧ inner ε X i = X i) := by
  obtain ⟨h1, h2, h3⟩ := gapOf_facts hX
  obtain ⟨h4, h5, -⟩ := nudge_facts hX hε
  unfold inner
  by_cases h6 : X i = 0
  · left; rw [h6, min_eq_right (by linarith), max_eq_left h4.le]; simp
  by_cases h7 : X i = 1
  · right; left; rw [h7, min_eq_left (by linarith), max_eq_right (by linarith)]; simp
  have h8 := (h3 i).1 h6
  have h9 := (h3 i).2 h7
  exact .inr (.inr ⟨h8, by linarith, by rw [min_eq_right (by linarith), max_eq_right (by linarith)]⟩)

/-- At most one observation of V is near each end if this holds for X. -/
theorem sparse_of {V : Fin n → ℝ} (hn : 0 < n) (hi : Function.Injective X) (hV : Within V 0 1)
    (iV : Function.Injective V) (h0 : ∀ i, V i < g → X i = 0) (h1 : ∀ i, 1-g < V i → X i = 1) :
    Sparse V 0 1 g := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨hV, iV, fun x hx => ?_, fun x hx => ?_⟩
  · unfold upCdf
    gcongr
    rw [Finset.sum_boole]
    norm_cast
    refine Finset.card_le_one.mpr fun a ha b hb => hi ?_
    rw [h0 a ((Finset.mem_filter.mp ha).2.trans_lt (by linarith [hx.2])),
      h0 b ((Finset.mem_filter.mp hb).2.trans_lt (by linarith [hx.2]))]
  · have h2 : (∑ i, if V i < x then (1:ℝ) else 0) + ∑ i, (if V i < x then (0:ℝ) else 1) = n := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => (1:ℝ))
        fun i _ => by split_ifs <;> simp]
      simp
    have h3 : ∑ i, (if V i < x then (0:ℝ) else 1) ≤ 1 := by
      rw [Finset.sum_congr rfl (g := fun i => if ¬ V i < x then (1:ℝ) else 0)
        fun i _ => by split_ifs <;> simp_all, Finset.sum_boole]
      norm_cast
      refine Finset.card_le_one.mpr fun a ha b hb => hi ?_
      rw [h1 a (hx.1.trans_le (not_lt.mp (Finset.mem_filter.mp ha).2)),
        h1 b (hx.1.trans_le (not_lt.mp (Finset.mem_filter.mp hb).2))]
    unfold loCdf
    rw [show 1 - 1/(n:ℝ) = (n-1)/n by field_simp]
    gcongr
    linarith

/-- **The moved sample** is good, and it has the same strings and histograms. -/
theorem inner_string (hX : Within X 0 1) (hi : Function.Injective X) (hn : 0 < n) (hε : 1/n ≤ ε) :
    Good (inner ε X) ∧ (∀ B v, IsStringOn X ε 0 1 B v ↔ IsString (inner ε X) ε B v) ∧
    ∀ B v, IsStringOn X ε 0 1 B v → tautHist X B v = tautHist (inner ε X) B v := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  obtain ⟨g1, g2, g3⟩ := gapOf_facts hX
  obtain ⟨d1, d2, d3⟩ := nudge_facts hX hε0
  have hc := inner_cases hX hε0
  have hin (i) : inner ε X i ∈ Ioo (0:ℝ) 1 := by
    rcases hc i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [h2]; constructor <;> linarith
    · rw [h2]; constructor <;> linarith
    · rw [h3]; constructor <;> linarith
  have hinj : Function.Injective (inner ε X) := fun i j hij => hi (by
    rcases hc i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hc j with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩ <;> linarith)
  have hY : Within (inner ε X) 0 1 := fun i => Ioo_subset_Icc_self (hin i)
  have sX : Sparse X 0 1 (gapOf X) := sparse_of hn hi hX hi
    (fun i h => by by_contra h1; linarith [(g3 i).1 h1])
    (fun i h => by by_contra h1; linarith [(g3 i).2 h1])
  have sY : Sparse (inner ε X) 0 1 (gapOf X) := sparse_of hn hi hY hinj
    (fun i h => by rcases hc i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> linarith)
    (fun i h => by rcases hc i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> linarith)
  have hcd : ∀ x ∈ Ioo (0+nudge ε X) (1-nudge ε X), upCdf X x = upCdf (inner ε X) x ∧
      loCdf X x = loCdf (inner ε X) x := fun x hx => by
    unfold upCdf loCdf
    constructor <;> congr 1 <;> refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl <;>
    rcases hc i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> first
      | rw [h3]
      | (rw [h1, h2]; constructor <;> intro <;> linarith [hx.1, hx.2])
  have hto (B v) (h : IsStringOn X ε 0 1 B v) : IsStringOn (inner ε X) ε 0 1 B v :=
    h.move one_pos sX sY hn hε d1 d2 d3 (by linarith) hcd
  refine ⟨⟨hinj, hin⟩, fun B v => ⟨fun h => unit_isString (hto B v h), fun h =>
    (isStringOn_unit h).move one_pos sY sX hn hε d1 d2 d3 (by linarith) fun x hx =>
      ⟨(hcd x hx).1.symm, (hcd x hx).2.symm⟩⟩, fun B v h =>
    hist_same h (hto B v h) one_pos hX hY hi hinj hn hε⟩

theorem inner_measurable (ε : ℝ) : Measurable fun X : Fin n → ℝ => inner ε X := by
  have h1 : Measurable room := (Measurable.ite (measurableSet_singleton 0) measurable_const
    measurable_id).mul (Measurable.ite (measurableSet_singleton 1) measurable_const
      (measurable_const.sub measurable_id))
  have h2 : Measurable fun X : Fin n → ℝ => nudge ε X := by unfold nudge gapOf; fun_prop
  refine Measurable.of_eval fun i => ?_
  unfold inner; fun_prop

/-- **The string on [l,u] exists, and its slope and histogram are measurable functions of the sample
and x.** They do not depend on the choice of the string. -/
theorem exists_line_rule (hn : 0 < n) (hε : 1/n ≤ ε) {l u : (Fin n → ℝ) → ℝ} (hl : Measurable l)
    (hu : Measurable u) : ∃ s H : (Fin n → ℝ) → ℝ → ℝ,
    Measurable (fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) ∧
    Measurable (fun p : (Fin n → ℝ) × ℝ => H p.1 p.2) ∧
    ∀ X, Function.Injective X → l X < u X → Within X (l X) (u X) →
      (∃ B v, IsStringOn X ε (l X) (u X) B v) ∧ ∀ B v, IsStringOn X ε (l X) (u X) B v →
        stepFn B v = s X ∧ tautHist X B v = H X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  obtain ⟨s, H, m1, m2, h1⟩ := measurable_rule (n := n) (r := fun _ => ε) hn measurable_const
    (fun _ => by linarith)
  let W (X : Fin n → ℝ) : ℝ := (u X - l X)⁻¹
  let o (X : Fin n → ℝ) : ℝ := -l X * W X
  let Z (X : Fin n → ℝ) : Fin n → ℝ := fun i => o X + W X * X i
  have hW : Measurable W := (hu.sub hl).inv
  have ho : Measurable o := hl.neg.mul hW
  have hZ : Measurable Z := Measurable.of_eval fun i => ho.add (hW.mul (measurable_pi_apply i))
  have hq : Measurable fun p : (Fin n → ℝ) × ℝ => (inner ε (Z p.1), o p.1 + W p.1 * p.2) :=
    ((inner_measurable ε).comp (hZ.comp measurable_fst)).prodMk
      ((ho.comp measurable_fst).add ((hW.comp measurable_fst).mul measurable_snd))
  refine ⟨fun X x => s (inner ε (Z X)) (o X + W X * x) * W X,
    fun X x => H (inner ε (Z X)) (o X + W X * x) * W X, (m1.comp hq).mul (hW.comp measurable_fst),
    (m2.comp hq).mul (hW.comp measurable_fst), fun X hi hlu hX => ?_⟩
  have h0 : 0 < u X - l X := sub_pos.mpr hlu
  have hW0 : 0 < W X := inv_pos.mpr h0
  have e0 : o X + W X * l X = 0 := by simp only [o]; ring
  have e1 : o X + W X * u X = 1 := by
    simp only [o, W]; field_simp; ring
  have hZX : Within (Z X) 0 1 := fun i => by
    rw [← e0, ← e1]
    exact ⟨by simp only [Z]; gcongr; exact (hX i).1, by simp only [Z]; gcongr; exact (hX i).2⟩
  have hZi : Function.Injective (Z X) := fun i j hij =>
    hi (mul_left_cancel₀ hW0.ne' (add_left_cancel hij))
  obtain ⟨g1, g2, g3⟩ := inner_string hZX hZi hn hε
  constructor
  · obtain ⟨B, v, h2⟩ := string_exists' hn g1.1 g1.2 (ε := ε) (by linarith)
    have h3 := ((g2 B v).mpr h2).map h0 (l X)
    have e2 : (fun i => l X + (u X - l X) * Z X i) = X := by
      funext i; simp only [Z, o, W]; field_simp; ring
    rw [e2, mul_zero, add_zero, mul_one, add_sub_cancel] at h3
    exact ⟨_, _, h3.1⟩
  · intro B v h2
    obtain ⟨h3, h4, h5⟩ := h2.map hW0 (o X)
    rw [e0, e1] at h3
    obtain ⟨h6, h7⟩ := h1 _ g1 _ _ ((g2 _ _).mp h3)
    have h8 := g3 _ _ h3
    have e3 (x : ℝ) : (o X + W X * x - o X)/W X = x := by field_simp; ring
    constructor
    · funext x
      beta_reduce; rw [← h6, h4, e3]; field_simp
    · funext x
      beta_reduce; rw [← h7, ← congrFun h8, h5, e3]; field_simp

end OracleCount.StringLine

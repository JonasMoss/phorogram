module

public import GridH1.Counts
public import GridH1.Level
public import H1Counts.Block

/-! # A minimizer on the grid has a knot in every buffer

`H1Counts/Force` splits a long bin at a fixed point. Here the split is at the next grid point. This
moves the point by at most one unit of time, so L is replaced by L/2 and H by H + 1. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {P C : Bins}
  {l t r x T c H L q lo hi a A B u v : ℝ}

/-- No split at a grid point gains. -/
theorem fit_split (h : GridFit f X G P) (hf : Continuous f) (he : (l,r) ∈ P) (hx : OnGrid G x)
    (hlx : l < x) (hxr : x < r) :
    binLossOf f X l r - binLossOf f X l x - binLossOf f X x r ≤ 0 := by
  have h₁ : (l,x) ∉ P := by
    intro hm
    have hsep := h.1.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have h₂ : (x,r) ∉ P := by
    intro hm
    have hsep := h.1.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have hn : (l,x) ∉ insert (x,r) (P.erase (l,r)) := by simp [h₁, hlx.ne]
  have hm : (x,r) ∉ P.erase (l,r) := by simp [h₂]
  have hb := gridFit_lossOf hf h (h.1.split he hlx hxr hx)
  unfold lossOf splitBin at hb
  rw [← Finset.add_sum_erase P _ he, Finset.sum_insert hn, Finset.sum_insert hm] at hb
  linarith

/-- No replacement between two knots gains. -/
theorem fit_replace (h : GridFit f X G P) (hf : Continuous f) (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) (hk : OracleCount.IsKnot P l) (hk' : OracleCount.IsKnot P r)
    (hp : Patch (OnGrid G) l r C) : lossOf f X (insideBins P l r) ≤ lossOf f X C := by
  let L := insideBins P 0 l
  let M := insideBins P l r
  let R := insideBins P r 1
  have h0 : OracleCount.IsKnot P 0 := fun e he ht => (ht.not_ge (h.1.proper _ he).1).elim
  have h1 : OracleCount.IsKnot P 1 := fun e he _ => (h.1.proper _ he).2.2
  have hL := h.1.inside_patch le_rfl (hlr.le.trans hr) h0 hk
  have hM := h.1.inside_patch hl hr hk hk'
  have hR := h.1.inside_patch (hl.trans hlr.le) le_rfl hk' h1
  have heq : L ∪ M ∪ R = P := by
    ext e
    simp only [L, M, R, insideBins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h'|h')|h') <;> exact h'.1
    · intro he
      rcases lt_or_ge e.1 l with ht | ht
      · exact Or.inl (Or.inl ⟨he, (h.1.proper _ he).1, hk e he ht⟩)
      rcases lt_or_ge e.1 r with ht' | ht'
      · exact Or.inl (Or.inr ⟨he, ht, hk' e he ht'⟩)
      · exact Or.inr ⟨he, ht', (h.1.proper _ he).2.2⟩
  have hLM := hL.append hM hl hlr.le
  have hLC := hL.append hp hl hlr.le
  have hnew := hLC.append hR (hl.trans hlr.le) hr
  have hb := gridFit_lossOf hf h (C := L ∪ C ∪ R) ⟨hnew.proper, hnew.knots, hnew.sep, hnew.covers⟩
  rw [← heq, hLM.lossOf_append hR, hLC.lossOf_append hR, hL.lossOf_append hM,
    hL.lossOf_append hp] at hb
  change lossOf f X M ≤ _
  linarith only [hb]

private theorem chord_error (s : Spot f lo hi A B) (hf : Continuous f) (hT : 0 < T)
    (hA : A ≤ l) (hlt : l < t) (htr : t < r) (hB : r ≤ B)
    (hz : ∀ x ∈ Icc A B, |discr f X T x - c| ≤ H + |T*prim f x - T*prim f t|) :
    T^2*|fittedCDF X l r t - leftCDF X t - chordDev f l t r| ≤
      2*H + 2*hi*(T*((t-l)*(r-t)))/(r-l) := by
  have ha := sub_pos.mpr hlt
  have hb := sub_pos.mpr htr
  have hw := sub_pos.mpr (hlt.trans htr)
  have h1 := hz l ⟨hA, by linarith⟩
  have h2 := hz r ⟨by linarith, hB⟩
  have h3 := hz t ⟨by linarith, by linarith⟩
  rw [sub_self, abs_zero, add_zero] at h3
  have t1 := s.time hf hT.le hA hlt.le (by linarith)
  have t2 := s.time hf hT.le (by linarith) htr.le hB
  have p1 : 0 ≤ lo*(T*(t-l)) := by have := s.pos; positivity
  have p2 : 0 ≤ lo*(T*(r-t)) := by have := s.pos; positivity
  rw [abs_sub_comm (T*prim f l), abs_of_nonneg (p1.trans t1.1)] at h1
  rw [abs_of_nonneg (p2.trans t2.1)] at h2
  have he : T^2*(fittedCDF X l r t - leftCDF X t - chordDev f l t r) =
      ((r-t)*(discr f X T l - c) + (t-l)*(discr f X T r - c))/(r-l) - (discr f X T t - c) := by
    unfold fittedCDF chordDev sampleHeight discr
    rw [sampleMass_eq X (hlt.trans htr).le]
    field_simp
    ring
  rw [← abs_of_nonneg (sq_nonneg T), ← abs_mul, he]
  refine (abs_sub _ _).trans ?_
  have h4 : |((r-t)*(discr f X T l - c) + (t-l)*(discr f X T r - c))/(r-l)| ≤
      H + 2*hi*(T*((t-l)*(r-t)))/(r-l) := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right t1.2 H)) hb.le
    have h6 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right t2.2 H)) ha.le
    have h7 : (H + 2*hi*(T*((t-l)*(r-t)))/(r-l))*(r-l) = H*(r-l) + 2*hi*(T*((t-l)*(r-t))) := by
      field_simp
    rw [h7]
    linarith
  linarith

/-- A split at distance at least L in time from both ends of a bin is profitable. -/
theorem wide_gain (hD : Dens f g) (s : Spot f lo hi A B) (w : Wide a hi H L) (hT : 0 < T)
    (hAl : A ≤ l) (hlx : l < x) (hxr : x < r) (hrB : r ≤ B)
    (h1 : L ≤ T*prim f x - T*prim f l) (h2 : L ≤ T*prim f r - T*prim f x)
    (hsl : NearSlope g a l r)
    (hz : ∀ y ∈ Icc A B, |discr f X T y - c| ≤ H + |T*prim f y - T*prim f x|) :
    0 < binLossOf f X l r - binLossOf f X l x - binLossOf f X x r := by
  have hL := w.one
  have ha := sub_pos.mpr hlx
  have hb := sub_pos.mpr hxr
  have hw := sub_pos.mpr (hlx.trans hxr)
  have hhi := s.hi_pos
  have t1 := (s.time hD.cont hT.le hAl hlx.le (by linarith)).2
  have t2 := (s.time hD.cont hT.le (by linarith) hxr.le hrB).2
  have a1 : L ≤ hi*(T*(x-l)) := by linarith
  have a2 : L ≤ hi*(T*(r-x)) := by linarith
  have hw2 : 2*L ≤ hi*(T*(r-l)) := by linarith
  have hP : L^2 ≤ hi^2*(T^2*((x-l)*(r-x))) := by
    have := mul_le_mul a1 a2 (by linarith) (by positivity)
    nlinarith
  have hap := abs_pos.mpr w.slope
  have hch := chord_error (H := H) (c := c) s hD.cont hT hAl hlx hxr hrB hz
  have hsmall : |fittedCDF X l r x - leftCDF X x - chordDev f l x r| ≤
      |a| * ((x-l)*(r-x))/8 := by
    refine le_of_mul_le_mul_left (hch.trans ?_) (by positivity : 0 < T^2)
    set Q := (x-l)*(r-x)
    have hQ : 0 < Q := mul_pos ha hb
    have b1 : 2*H ≤ T^2*(|a| * Q)/16 := by
      have h1 := mul_le_mul_of_nonneg_left hP hap.le
      have h2 := w.second
      have : 32*H*hi^2 ≤ (|a| * (T^2*Q))*hi^2 := by linarith
      have := le_of_mul_le_mul_right this (by positivity)
      linarith
    have b2 : 2*hi*(T*Q)/(r-l) ≤ T^2*(|a| * Q)/16 := by
      rw [div_le_iff₀ hw]
      have h1 := w.first
      have h2 := mul_le_mul_of_nonneg_left hw2 hap.le
      have h3 : 32*hi*hi ≤ (|a| * (T*(r-l)))*hi := by nlinarith
      have h4 := le_of_mul_le_mul_right h3 hhi
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos hT hQ).le
      nlinarith
    linarith
  refine lt_of_lt_of_le ?_ (hD.gain_large hsl hlx hxr hsmall)
  have := sq_pos_of_pos hap
  rw [sq_abs] at this
  positivity

/-- A minimizer has a knot with time in every interval (q, q + 2 L) inside the spot. -/
theorem fit_force (h : GridFit f X G P) (hD : Dens f g) (s : Spot f lo hi A B)
    (w : Wide a hi (H+1) (L/2)) (hL2 : 2 ≤ L) (hG : 0 < G) (hT : 0 < T)
    (hGT : hi*(T/G) ≤ 1) (hu : A ≤ u) (huv : u ≤ v) (hv : v ≤ B)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc u v, x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (hq : T*prim f u ≤ q) (hq' : q+2*L ≤ T*prim f v)
    (hs : ∀ l r, A ≤ l → l < r → r ≤ B → T*prim f l ≤ q → q+2*L ≤ T*prim f r → NearSlope g a l r)
    (hz : ∀ x ∈ Icc A B, |discr f X T x - c| ≤ H + |T*prim f x - (q+L)|) :
    ∃ b : ℕ, b ≤ G ∧ (b:ℝ)/G ∈ Ioo A B ∧ OracleCount.IsKnot P ((b:ℝ)/G) ∧
      T*prim f ((b:ℝ)/G) ∈ Ioo q (q+2*L) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := q+L) hD.cont huv ⟨by linarith, by linarith⟩
  have hxv : x < v := hx.2.lt_of_ne fun e => by rw [e] at hxt; linarith
  have hx0 : 0 ≤ x := s.left.trans (hu.trans hx.1)
  obtain ⟨⟨l,r⟩, he, hlx, hxr⟩ := h.1.covers x ⟨hx0, hxv.trans_le (hv.trans s.right)⟩
  obtain ⟨hAl, hrB⟩ := hin _ he x hx ⟨hlx, hxr⟩
  obtain ⟨hl0, hlr, hr1⟩ := h.1.proper _ he
  obtain ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩ := h.1.knots _ he
  simp only at hlx hxr hAl hrB hlr hl0 hr1 hi2 hj2
  have kl : OracleCount.IsKnot P l := by
    intro e he' hlt
    rcases h.1.sep _ he' _ he with h' | h' | h'
    · rw [h'] at hlt; exact (lt_irrefl _ hlt).elim
    · exact h'
    · exact (hlt.not_ge (hlr.le.trans h')).elim
  have kr : OracleCount.IsKnot P r := by
    intro e he' hlt
    rcases h.1.sep _ he' _ he with h' | h' | h'
    · rw [h']
    · exact h'.trans hlr.le
    · exact (hlt.not_ge h').elim
  have hm {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have hmA := hm hu
  have hmB := hm hv
  by_contra hex
  have hno (z : ℝ) (hz : z ∈ Icc A B) (hk : OracleCount.IsKnot P z)
      (hg : ∃ b : ℕ, b ≤ G ∧ z = (b:ℝ)/G) (ht : T*prim f z ∈ Ioo q (q+2*L)) : False := by
    obtain ⟨b, hb, rfl⟩ := hg
    refine hex ⟨b, hb, ⟨hz.1.lt_of_ne fun e => ?_, hz.2.lt_of_ne fun e => ?_⟩, hk, ht⟩
    · rw [← e] at ht; linarith [ht.1]
    · rw [e] at ht; linarith [ht.2]
  have hleft : T*prim f l ≤ q := by
    by_contra! hlt
    exact hno l ⟨hAl, by linarith⟩ kl ⟨i, hi1, hi2⟩ ⟨hlt, by linarith [hm hlx]⟩
  have hright : q+2*L ≤ T*prim f r := by
    by_contra! hlt
    exact hno r ⟨by linarith, hrB⟩ kr ⟨j, hj1, hj2⟩ ⟨by linarith [hm hxr.le], hlt⟩
  -- the next grid point
  let b := ⌈x*G⌉₊
  have hb1 : x ≤ (b:ℝ)/G := (le_div_iff₀ hG').mpr (Nat.le_ceil _)
  have hb2 : (b:ℝ)/G ≤ x+1/G := by
    rw [div_le_iff₀ hG', add_mul, one_div_mul_cancel hG'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hx0 hG'.le)).le
  have hbr : (b:ℝ)/G ≤ r := by
    rw [hj2]
    refine div_le_div_of_nonneg_right ?_ hG'.le
    have : b ≤ j := Nat.ceil_le.mpr (by
      rw [hj2] at hxr; exact ((lt_div_iff₀ hG').mp hxr).le)
    exact_mod_cast this
  have ht := (s.time hD.cont hT.le (by linarith [hx.1]) hb1 (hbr.trans hrB)).2
  have ht' : T*prim f ((b:ℝ)/G) - T*prim f x ≤ 1 := by
    refine ht.trans (le_trans ?_ hGT)
    have h1 : (b:ℝ)/G - x ≤ 1/G := by linarith
    have h2 := s.hi_pos
    calc hi*(T*((b:ℝ)/G-x)) ≤ hi*(T*(1/G)) := by gcongr
      _ = _ := by ring
  have ht0 := hm hb1
  have hbr' : (b:ℝ)/G < r := hbr.lt_of_ne fun e => by rw [e] at ht'; linarith
  have hlb : l < (b:ℝ)/G := lt_of_lt_of_le (hlx.lt_of_ne fun e => by
    rw [e] at hleft; linarith) hb1
  have hbG : b ≤ G := by
    have : (b:ℝ)/G ≤ 1 := hbr.trans hr1
    exact_mod_cast (div_le_one hG').mp this
  have h1 := wide_gain (X := X) (c := c) hD s w hT hAl hlb hbr' hrB (by linarith) (by linarith)
    (hs l r hAl hlr hrB hleft hright) (fun y hy => by
      have h2 := hz y hy
      have h3 := abs_sub_le (T*prim f y) (T*prim f ((b:ℝ)/G)) (T*prim f x)
      rw [abs_of_nonneg (show 0 ≤ T*prim f ((b:ℝ)/G) - T*prim f x by linarith)] at h3
      rw [← hxt] at h2
      linarith)
  linarith [fit_split h hD.cont he ⟨b, hbG, rfl⟩ hlb hbr']

end OracleCount.GridH1

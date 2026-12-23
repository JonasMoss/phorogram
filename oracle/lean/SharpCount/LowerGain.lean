module

public import SharpCount.LowerReplace

/-! # The gain of a split in a long bin

A bin that covers a whole buffer of a block is long, and a split at the middle of the buffer gains
at least the number of buffers that the bin can cover. The estimate is that of `Near.force`, with
the size of the gain kept. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {P : Bins}
  {l t r x T c H L q lo hi a A B u v : ℝ}

/-- The empirical chord is close to the chord of F. -/
theorem chord_error (s : Spot f lo hi A B) (hf : Continuous f) (hT : 0 < T)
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

/-- A split at distance at least L in time from both ends gains at least the length of the bin in
units of 2L, and at most L points with this distance fit into the bin. -/
theorem cover_gain (hD : Dens f g) (s : Spot f lo hi A B) (w : Wide a hi H L) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hAl : A ≤ l) (hlx : l < x) (hxr : x < r) (hrB : r ≤ B)
    (hs : NearSlope g a l r)
    (hz : ∀ y ∈ Icc A B, |discr f X T y - c| ≤ H + |T*prim f y - T*prim f x|)
    (h1 : L ≤ T*prim f x - T*prim f l) (h2 : L ≤ T*prim f r - T*prim f x) :
    (T*prim f r - T*prim f l)/(2*L) ≤
      n*(binLossOf f X l r - binLossOf f X l x - binLossOf f X x r) := by
  have hL := w.one
  have ha := sub_pos.mpr hlx
  have hb := sub_pos.mpr hxr
  have hlr := hlx.trans hxr
  have hw := sub_pos.mpr hlr
  have hhi := s.hi_pos
  have hap := abs_pos.mpr w.slope
  have t1 := (s.time hD.cont hT.le hAl hlx.le (by linarith)).2
  have t2 := (s.time hD.cont hT.le (by linarith) hxr.le hrB).2
  have a1 : L ≤ hi*(T*(x-l)) := by linarith
  have a2 : L ≤ hi*(T*(r-x)) := by linarith
  have hw2 : 2*L ≤ hi*(T*(r-l)) := by linarith
  have hP : L^2 ≤ hi^2*(T^2*((x-l)*(r-x))) := by
    have := mul_le_mul a1 a2 (by linarith) (by positivity)
    nlinarith
  have hch := chord_error s hD.cont hT hAl hlx hxr hrB hz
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
  have hg := mul_le_mul_of_nonneg_left (hD.gain_large hs hlx hxr hsmall)
    (by positivity : 0 ≤ (n:ℝ))
  refine le_trans ?_ hg
  -- the product of the distances is large
  have c1 : 16*hi ≤ a^2*L*(T^2*((x-l)*(r-x))) := by
    have c2 := pow_le_pow_left₀ (by positivity) w.first 2
    rw [mul_pow, mul_pow, sq_abs] at c2
    have c3 : a^2*L*L^2 ≤ a^2*L*(hi^2*(T^2*((x-l)*(r-x)))) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    have c4 : 16*hi*hi^2 ≤ a^2*L^2*L := by
      have hi1 := w.hi_one
      calc 16*hi*hi^2 ≤ 16^2*(hi^2)^2*1 := by nlinarith [pow_pos hhi 3]
        _ ≤ 16^2*(hi^2)^2*L := by gcongr
        _ ≤ a^2*L^2*L := by gcongr
    have c5 : (16*hi)*hi^2 ≤ (a^2*L*(T^2*((x-l)*(r-x))))*hi^2 := by linarith
    exact le_of_mul_le_mul_right c5 (by positivity)
  rw [div_le_iff₀ (by positivity), hn]
  have c6 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ T*(r-l)/16)
  calc T*prim f r - T*prim f l ≤ hi*(T*(r-l)) := by linarith
    _ = T*(r-l)/16*(16*hi) := by ring
    _ ≤ _ := c6
    _ = _ := by ring

/-- Either there is a knot in the buffer, or a bin covers the buffer. -/
theorem knot_or_bin (h : FreePartition P) (hD : Dens f g) (s : Spot f lo hi A B) (hT : 0 < T)
    (hL : 0 < L) (hu : A ≤ u) (huv : u ≤ v) (hv : v ≤ B)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc u v, x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (hq : T*prim f u ≤ q) (hq' : q+2*L ≤ T*prim f v) :
    (∃ x ∈ Ioo A B, OracleCount.IsKnot P x ∧ T*prim f x ∈ Ioo q (q+2*L)) ∨
      ∃ e ∈ P, ∃ x ∈ Ioo e.1 e.2, A ≤ e.1 ∧ e.2 ≤ B ∧ T*prim f x = q+L ∧
        T*prim f e.1 ≤ q ∧ q+2*L ≤ T*prim f e.2 := by
  obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := q+L) hD.cont huv ⟨by linarith, by linarith⟩
  have hxv : x < v := hx.2.lt_of_ne fun e => by rw [e] at hxt; linarith
  obtain ⟨⟨l,r⟩, he, hlx, hxr⟩ := h.covers x
    ⟨s.left.trans (hu.trans hx.1), hxv.trans_le (hv.trans s.right)⟩
  obtain ⟨hAl, hrB⟩ := hin _ he x hx ⟨hlx, hxr⟩
  simp only at hlx hxr hAl hrB
  have hm {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have hmA := hm hu
  have hmB := hm hv
  by_cases hex : ∃ x ∈ Ioo A B, OracleCount.IsKnot P x ∧ T*prim f x ∈ Ioo q (q+2*L)
  · exact Or.inl hex
  have hno (z : ℝ) (hz : z ∈ Icc A B) (hk : OracleCount.IsKnot P z)
      (ht : T*prim f z ∈ Ioo q (q+2*L)) : False := by
    refine hex ⟨z, ⟨hz.1.lt_of_ne fun e => ?_, hz.2.lt_of_ne fun e => ?_⟩, hk, ht⟩
    · rw [← e] at ht; linarith [ht.1]
    · rw [e] at ht; linarith [ht.2]
  obtain ⟨kl, kr, -⟩ := bin_knots h he
  have hleft : T*prim f l ≤ q := by
    by_contra! hlt
    exact hno l ⟨hAl, by linarith⟩ kl ⟨hlt, by linarith [hm hlx]⟩
  have hright : q+2*L ≤ T*prim f r := by
    by_contra! hlt
    exact hno r ⟨by linarith, hrB⟩ kr ⟨by linarith [hm hxr.le], hlt⟩
  exact Or.inr ⟨(l,r), he, x, ⟨hlx.lt_of_ne fun e => by rw [e] at hleft; linarith, hxr⟩,
    hAl, hrB, hxt, hleft, hright⟩

end OracleCount.SharpCount

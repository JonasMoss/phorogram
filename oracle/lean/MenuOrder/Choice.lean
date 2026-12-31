import MenuOrder.Outcome

/-! # One more knot gains, or a menu point is a nearly lowest place

`Good.outcome`: the main statement about one good block. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {P : Bins} {S O : Set ℝ}
  {a lo hi A B w R H K ζ μ ε η κ L d T Q c s m z h : ℝ}

/-- The constants of the nearly lowest places. -/
def tol (a lo : ℝ) : ℝ := 10^12*(|a|/lo^2+1)
def slo (a lo hi : ℝ) : ℝ := |a|/lo^2*10^19*(hi/lo)
def rise (a lo H : ℝ) : ℝ := |a|/lo^2*H+3

theorem Good.lowest (F : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (C : Consts a lo hi w R H K ζ μ ε η κ L d) (hD : Dens f g)
    (hn : (n:ℝ) = T^3) (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S)
    (hh : 0 < h) {s : ℝ} (hs : |s| ≤ 1/10^8) (hno : ∀ i, X i ≠ c + len f T c*s)
    (h1 : ∀ r ∈ Icc (0:ℝ) (1/4), noise f X T c (f c) a (len f T c) s - 10^12*(h+0) - 10^19*r ≤
      noise f X T c (f c) a (len f T c) (s+r))
    (h2 : ∀ r ∈ Icc (0:ℝ) (1/4), noise f X T c (f c) a (len f T c) s -
      10^12*(h+(f c)^2/|a|/T) - 10^19*r ≤ noise f X T c (f c) a (len f T c) (s-r)) :
    NearLow (batchZ n T (times f X)) (T*prim f (c + len f T c*s)) (tol a lo*h)
      (tol a lo*(h+1/T)) (slo a lo hi) (lo/(4*hi)) (rise a lo H) := by
  obtain ⟨hT, hcm, hv1, hv2, hv, hk, hk'⟩ := F.basic sp N
  obtain ⟨hw, hR⟩ := C.R2
  have hlo := sp.pos
  have hhi := sp.hi_pos
  have ha : 0 < |a| := abs_pos.2 C.wide.slope
  set k := len f T c with hkd
  set v := f c with hvd
  set y := c + k*s with hyd
  have hμ := C.sizes.μ1
  norm_num at hμ hs
  have hs' := abs_le.1 hs
  have iny {r : ℝ} (hr : |r| ≤ 2) : c + k*r ∈ Icc A B := F.inside sp N (hr.trans (by linarith))
  have hy : y ∈ Icc A B := iny (by linarith)
  have pos {r : ℝ} (hr : |r| ≤ 2) : 0 < f (c+k*r) := sp.fpos (iny hr)
  have key : batchZ n T (times f X) (T*prim f y) = discr f X T y := (batch_ge hD hT hn (sp.fpos hy)).2 hno
  -- from the noise in units to the noise in time
  have back {r e : ℝ} (hr : |r| ≤ 2)
      (hh : noise f X T c v a k s - e ≤ noise f X T c v a k r) :
      batchZ n T (times f X) (T*prim f y) - |a|/v^2*e ≤
        batchZ n T (times f X) (T*prim f (c+k*r)) := by
    refine le_trans ?_ (batch_ge hD hT hn (pos hr)).1
    rw [key]
    have h3 := mul_le_mul_of_nonneg_left hh (show 0 ≤ |a|/v^2 by positivity)
    unfold noise at h3
    have e1 (q : ℝ) : |a|/v^2*(v^2/|a| *q) = q := by field_simp
    rw [mul_sub, e1, e1] at h3
    exact h3
  have c1 : |a|/v^2 ≤ |a|/lo^2 := by gcongr
  have c0 : 0 ≤ |a|/lo^2 := by positivity
  have hle : |a|/v^2*(10^12*h) ≤ tol a lo*h := by
    unfold tol
    have := mul_le_mul_of_nonneg_right c1 (show 0 ≤ 10^12*h by positivity)
    linarith
  have hle' : |a|/v^2*(10^12*(h+v^2/|a|/T)) ≤ tol a lo*(h+1/T) := by
    have e1 : |a|/v^2*(10^12*(h+v^2/|a|/T)) = |a|/v^2*(10^12*h) + 10^12*(1/T) := by field_simp
    have h3 : 0 ≤ 1/T := by positivity
    have h4 : 10^12*(1/T) ≤ tol a lo*(1/T) := by
      refine mul_le_mul_of_nonneg_right ?_ h3
      unfold tol; linarith
    rw [e1]; linarith
  -- a short way in time is a short way in place
  have short {r t : ℝ} (ht : 0 ≤ t) (hr : lo*(T*(k*r)) ≤ t) :
      |a|/v^2*(10^19*r) ≤ slo a lo hi*t := by
    have e : lo*(T*(k*r)) = lo/v*r := by rw [hkd, len, ← hvd]; field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ hv] at hr
    have h3 : r ≤ hi/lo*t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlo]
      nlinarith
    calc |a|/v^2*(10^19*r) ≤ |a|/v^2*(10^19*(hi/lo*t)) := by gcongr
      _ ≤ |a|/lo^2*(10^19*(hi/lo*t)) := by gcongr
      _ = _ := by unfold slo; ring
  have quarter : lo/(4*hi) ≤ lo*(T*(k*(1/4))) := by
    have e : lo*(T*(k*(1/4))) = lo/(4*v) := by rw [hkd, len, ← hvd]; field_simp
    rw [e]; gcongr
  have mon {r r' : ℝ} (h : r ≤ r') : c+k*r ≤ c+k*r' := by
    have := mul_le_mul_of_nonneg_left h hk.le; linarith
  have at' (y : ℝ) : c + k*((y-c)/k) = y := by field_simp; ring
  have right {t : ℝ} (ht : t ∈ Icc 0 (lo/(4*hi))) : ∃ r ∈ Icc (0:ℝ) (1/4),
      T*prim f (c+k*(s+r)) = T*prim f y + t ∧ lo*(T*(k*r)) ≤ t := by
    have b2 : |s+1/4| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have h3 := (sp.time hD.cont hT.le hy.1 (mon (show s ≤ s+1/4 by linarith)) (iny b2).2).1
    rw [show c+k*(s+1/4)-(c+k*s) = k*(1/4) by ring] at h3
    obtain ⟨u, hu, hut⟩ := time_onto (T := T) (t := T*prim f y + t) hD.cont
      (mon (show s ≤ s+1/4 by linarith)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h4 := (sp.time hD.cont hT.le hy.1 hu.1 (hu.2.trans (iny b2).2)).1
    have e1 : c+k*(s+((u-c)/k-s)) = u := by rw [add_sub_cancel, at']
    refine ⟨(u-c)/k-s, ⟨?_, ?_⟩, by rw [e1]; exact hut, ?_⟩
    · rw [sub_nonneg, le_div_iff₀ hk]; linarith [hu.1]
    · rw [sub_le_iff_le_add, div_le_iff₀ hk]; linarith [hu.2]
    · have : k*((u-c)/k-s) = u-(c+k*s) := by field_simp; ring
      rw [this]; linarith
  have left {t : ℝ} (ht : t ∈ Icc 0 (lo/(4*hi))) : ∃ r ∈ Icc (0:ℝ) (1/4),
      T*prim f (c+k*(s-r)) = T*prim f y - t ∧ lo*(T*(k*r)) ≤ t := by
    have b2 : |s-1/4| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have h3 := (sp.time hD.cont hT.le (iny b2).1 (mon (show s-1/4 ≤ s by linarith)) hy.2).1
    rw [show c+k*s-(c+k*(s-1/4)) = k*(1/4) by ring] at h3
    obtain ⟨u, hu, hut⟩ := time_onto (T := T) (t := T*prim f y - t) hD.cont
      (mon (show s-1/4 ≤ s by linarith)) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h4 := (sp.time hD.cont hT.le ((iny b2).1.trans hu.1) hu.2 hy.2).1
    have e1 : c+k*(s-(s-(u-c)/k)) = u := by rw [sub_sub_cancel, at']
    refine ⟨s-(u-c)/k, ⟨?_, ?_⟩, by rw [e1]; exact hut, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hk]; linarith [hu.2]
    · rw [sub_le_comm, le_div_iff₀ hk]; linarith [hu.1]
    · have : k*(s-(u-c)/k) = (c+k*s)-u := by field_simp; ring
      rw [this]; linarith
  have hω : 0 ≤ lo/(4*hi) := by positivity
  -- the noise is bounded on the block
  obtain ⟨m0, m1⟩ := F.height C sp N
  have bd {r : ℝ} (hr : |r| ≤ 2) : batchZ n T (times f X) (T*prim f (c+k*r)) ≤
      batchZ n T (times f X) (T*prim f y) + rise a lo H := by
    have q (r : ℝ) (hr : |r| ≤ 2) : T*prim f (c+k*r) - T*prim f c ∈
        Icc (-(d/2+4*L)) (3*d/2+4*L) := by
      have h3 := abs_le.1 (F.time C hD sp N (hr.trans (by linarith : (2:ℝ) ≤ R)))
      have h4 := abs_le.1 hr
      have := C.d_eq
      have := C.L1
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have b1 := F.calmed.bump.top _ (q r hr)
    have b2 := F.calmed.bump.floor _ (q s (by linarith))
    rw [add_sub_cancel] at b1 b2
    have := C.ε1
    unfold rise
    linarith
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨r, hr, e1, e2⟩ := right ht
    have h3 := back (r := s+r) (e := 10^12*h + 10^19*r)
      (by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]) (by have := h1 r hr; linarith)
    rw [e1, mul_add] at h3
    have := short ht.1 e2
    linarith
  · obtain ⟨r, hr, e1, e2⟩ := left ht
    have h3 := back (r := s-r) (e := 10^12*(h+v^2/|a|/T) + 10^19*r)
      (by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]) (by have := h2 r hr; linarith)
    rw [e1, mul_add] at h3
    have := short ht.1 e2
    linarith
  · obtain ⟨r, hr, e1, -⟩ := right (right_mem_Icc.2 hω)
    rw [← e1]
    exact bd (by rw [abs_le]; constructor <;> linarith [hr.1, hr.2])
  · obtain ⟨r, hr, e1, -⟩ := left (right_mem_Icc.2 hω)
    rw [← e1]
    exact bd (by rw [abs_le]; constructor <;> linarith [hr.1, hr.2])

/-- **One good block.** -/
theorem Good.outcome (F : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (C : Consts a lo hi w R H K ζ μ ε η κ L d) (hD : Dens f g) (hX : Reg f X)
    (hn : (n:ℝ) = T^3) (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S)
    (hc : Calm g a A B O) (hP : Best f X S P)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (hno : ∀ i, X i ∉ S) (hh : 0 < h) :
    (∃ l r x, SharpRisk.IsKnot P l ∧ SharpRisk.IsKnot P r ∧ l < x ∧ x < r ∧ A ≤ l ∧ r ≤ B ∧
      T*prim f c - d/2 ≤ T*prim f l ∧ T*prim f r ≤ T*prim f c + d/2 ∧
      n*(binLossOf f X l x + binLossOf f X x r) + a^2/hi^3*(h/10^4) ≤ n*SharpRisk.sqErr f X P l r) ∨
    ∃ y ∈ S, y ∈ Icc A B ∧ |T*prim f y - T*prim f c| ≤ 1 ∧
      NearLow (batchZ n T (times f X)) (T*prim f y) (tol a lo*h) (tol a lo*(h+1/T))
        (slo a lo hi) (lo/(4*hi)) (rise a lo H) := by
  obtain ⟨hT, hcm, hv1, hv2, hv, hk, hk'⟩ := F.basic sp N
  obtain ⟨hw, hR⟩ := C.R2
  have ha0 : a ≠ 0 := C.wide.slope
  have ha : 0 < |a| := abs_pos.2 ha0
  have hd := C.d_eq
  have hL := C.L1
  have hμ := C.sizes.μ1
  norm_num at hμ
  have aR : |R| ≤ R := by rw [abs_of_nonneg (by linarith)]
  have aR' : |-R| ≤ R := by rw [abs_neg]; exact aR
  obtain ⟨G, hG⟩ := block_bias hD ha0 hk (by linarith : 0 ≤ R) C.η0
    (by have := C.sizes.ε1; norm_num at this; linarith) (F.dev C hD sp N)
  have hinj : Function.Injective X := by
    have : (times f X).2 = prim f ∘ X := rfl
    have h1 := hX.inj
    rw [this] at h1
    exact h1.of_comp
  have hcross := noise_cross (c := c) (v := f c) (β := a) hD hinj hT hn hv ha0 hk
    (fun s hs => sp.upper _ (F.inside sp N (hs.trans (by linarith)))) hh
  have hfit := F.fit C hD hX hn sp N hc hP hin
  have htent := block_tent (X := X) (c := c) (T := T) (k := len f T c) (ζ := ζ) F.calmed.bump ha0 hv
    C.sizes.two (by linarith) (by linarith) C.H_eq.ge C.sizes.μ0 C.sizes.μ1
    (C.sizes.ζ1.trans (by norm_num))
    (le_trans (by have := C.ε0; gcongr) C.noise) (fun s hs => F.time C hD sp N hs)
    fun s hs => (hD.discr_close hT hn hX (sp.fpos (F.inside sp N hs))).trans N.jump
  rcases (hfit.shift _).gain hG htent C.sizes hh le_rfl (by positivity) (hcross.shift _) with
    ⟨u, hu, w', hw', x, hux, hxw, hgain⟩ | ⟨s, hs, hs1, h1, h2⟩
  · left
    have mon {r r' : ℝ} (h : r < r') : c+len f T c*r < c+len f T c*r' := by
      have := mul_lt_mul_of_pos_left h hk; linarith
    have hu' : |u| ≤ R := abs_le.2 hu.1
    have hw'' : |w'| ≤ R := abs_le.2 hw'.1
    have t1 := abs_le.1 (F.time C hD sp N hu')
    have t2 := abs_le.1 (F.time C hD sp N hw'')
    refine ⟨_, _, c+len f T c*x, hu.2, hw'.2, mon hux, mon hxw, (F.inside sp N hu').1,
      (F.inside sp N hw'').2, by linarith [hu.1.1], by linarith [hw'.1.2], ?_⟩
    rw [cost_shift] at hgain
    have hb : 0 < a^2/f c^3 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hgain hb.le
    rw [mul_add, mul_add, ← loss_place (k := len f T c) hD.cont hT hn hv ha0 rfl hux,
      ← loss_place (k := len f T c) hD.cont hT hn hv ha0 rfl hxw, costAt] at h3
    have e1 (q : ℝ) : a^2/f c^3*(f c^3/a^2*q) = q := by field_simp
    rw [e1] at h3
    have h4 : a^2/hi^3*(h/10^4) ≤ a^2/f c^3*(h/10^4) := by gcongr
    linarith
  · right
    have hs2 : |s| ≤ R := by norm_num at hs1; linarith
    have t1 := abs_le.1 (F.time C hD sp N hs2)
    have t2 := abs_le.1 hs1
    norm_num at t2
    have hsS := knot_menu hP.valid hs.2
    refine ⟨_, hsS, F.inside sp N hs2, by rw [abs_le]; constructor <;> linarith,
      F.lowest C hD hn sp N hh hs1 (fun i hi => hno i (hi ▸ hsS)) (fun r hr => ?_)
        fun r hr => ?_⟩
    · have := h1 r hr; linarith
    · have := h2 r hr; linarith

end OracleCount.MenuOrder

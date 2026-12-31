import MenuOrder.Block

/-! # The constants of a block, and the knots near its ends

`Consts` lists the constants, which are fixed before n. `Good` says that a block is kept and that the
noise has a bump there. Then the histogram has knots near both ends of the block (`Good.fit`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {P : Bins} {S O : Set ℝ}
  {a lo hi A B w R H K ζ μ ε η κ L d T Q c s m : ℝ}

structure Consts (a lo hi w R H K ζ μ ε η κ L d : ℝ) : Prop where
  R_eq : R = 2*w+4
  d_eq : d = 2*R+2
  H_eq : H = 2*R+2
  K0 : 0 ≤ K
  L1 : 1 ≤ L
  long : hi/lo*R ≤ 4*L
  wide : Wide a hi (K+|a|/lo^2*H+3) (w/2)
  sizes : Sizes R ζ μ (5*η)
  η0 : 0 ≤ η
  ε0 : 0 < ε
  ε1 : ε ≤ 1
  noise : hi^2/|a| *(2*ε) ≤ ζ
  κ0 : 0 < κ
  dev : hi^2*((8*L+2*d)/lo*κ) ≤ (η*|a|)^2

/-- n is large and the menu is fine. -/
structure Large (f : ℝ → ℝ) (a lo hi A B R μ ε T m : ℝ) (S : Set ℝ) : Prop where
  T1 : 1 ≤ T
  jump : 1/T ≤ ε
  bend : |a| *(R*(R+1))/lo^2 ≤ μ*T
  room : 4*(R/lo) ≤ (B-A)*T
  m0 : 0 ≤ m
  fine : hi*T*m ≤ μ
  mesh : ∀ x, 0 ≤ x → x+m ≤ 1 → ∃ t ∈ S, x ≤ t ∧ t ≤ x+m

/-- A kept block around c with a bump. -/
structure Good (f g : ℝ → ℝ) (X : Fin n → ℝ) (a A B hi : ℝ) (O : Set ℝ) (H K μ ε κ L d T Q c z : ℝ) :
    Prop where
  mem : c ∈ Icc (A+(B-A)/4) (B-(B-A)/4)
  start : T*prim f (A+(B-A)/4) ≤ T*prim f c - d/2 - 4*L
  stop : T*prim f c + 3*d/2 + 4*L ≤ T*prim f (B-(B-A)/4)
  kept : Kept f g a A B hi O T L d κ (T*prim f c - d/2)
  calmed : Calmed (batchZ n T (times f X)) (T*prim f c) (d/2+4*L) (3*d/2+4*L) H (|a|/f c^2) ε μ K Q z
  osc : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
    |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ Q

variable {z : ℝ}

theorem Consts.R2 (C : Consts a lo hi w R H K ζ μ ε η κ L d) : 2 ≤ w ∧ 8 ≤ R := by
  have := C.wide.one; have := C.R_eq; constructor <;> linarith

/-- The unit of length. -/
def len (f : ℝ → ℝ) (T c : ℝ) : ℝ := 1/(f c*T)

theorem Good.basic (h : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S) :
    0 < T ∧ c ∈ Icc A B ∧ lo ≤ f c ∧ f c ≤ hi ∧ 0 < f c ∧ 0 < len f T c ∧
      len f T c ≤ 1/(lo*T) := by
  have hT : 0 < T := by linarith [N.T1]
  have hAB := sp.lt
  have hc : c ∈ Icc A B := ⟨by linarith [h.mem.1], by linarith [h.mem.2]⟩
  have hlo := sp.pos
  have h1 := sp.lower c hc
  have hv : 0 < f c := by linarith
  refine ⟨hT, hc, h1, sp.upper c hc, hv, by unfold len; positivity, ?_⟩
  unfold len; gcongr

/-- The block lies in [A,B]. -/
theorem Good.inside (h : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S) (hs : |s| ≤ R) :
    c + len f T c*s ∈ Icc A B := by
  obtain ⟨hT, hc, -, -, -, hk, hk'⟩ := h.basic sp N
  have hlo := sp.pos
  have h1 : len f T c*R ≤ (B-A)/4 := by
    have hR : 0 ≤ R := (abs_nonneg s).trans hs
    refine (mul_le_mul_of_nonneg_right hk' hR).trans ?_
    have := N.room
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have e : R = R/lo*lo := by field_simp
    rw [e]; nlinarith
  have h2 : |len f T c*s| ≤ (B-A)/4 := by
    rw [abs_mul, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left hs hk.le).trans h1
  have h3 := abs_le.1 h2
  exact ⟨by linarith [h.mem.1], by linarith [h.mem.2]⟩

theorem Good.dev (h : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (C : Consts a lo hi w R H K ζ μ ε η κ L d) (hD : Dens f g)
    (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S) :
    (∫ x in c-len f T c*R..c+len f T c*R, |g x - a|) ≤ η*(|a| *len f T c) := by
  obtain ⟨hT, hc, hv1, hv2, hv, hk, hk'⟩ := h.basic sp N
  have hlo := sp.pos
  have hR := C.R2.2
  have i1 := h.inside sp N (s := -R) (by rw [abs_neg, abs_of_nonneg (by linarith)])
  have i2 := h.inside sp N (s := R) (by rw [abs_of_nonneg (by linarith)])
  rw [mul_neg, ← sub_eq_add_neg] at i1
  have hkR : 0 < len f T c*R := mul_pos hk (by linarith)
  have t1 := (sp.time hD.cont hT.le i1.1 (by linarith) hc.2).2
  have t2 := (sp.time hD.cont hT.le hc.1 (by linarith) i2.2).2
  have t3 : hi*(T*(len f T c*R)) ≤ 4*L := by
    refine le_trans ?_ C.long
    have : hi*(T*(len f T c*R)) ≤ hi*(T*(1/(lo*T)*R)) := by
      have := sp.hi_pos; gcongr
    refine this.trans_eq ?_
    field_simp
  rw [sub_sub_cancel] at t1
  rw [add_sub_cancel_left] at t2
  have hd0 := C.d_eq
  have h1 := h.kept.dev hD sp hT i1.1 (by linarith) i2.2 (by linarith) (by linarith)
  have hd := C.dev
  have h2 : (f c*(T*∫ x in c-len f T c*R..c+len f T c*R, |g x - a|))^2 ≤ (η*|a|)^2 := by
    rw [mul_pow]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ hv.le hv2 2) h1 (sq_nonneg _) (by positivity)) hd
  have h3 := abs_le_of_sq_le_sq h2 (mul_nonneg C.η0 (abs_nonneg _))
  have h4 := (abs_le.1 h3).2
  have e : η*(|a| *len f T c) = η*|a|/(f c*T) := by unfold len; ring
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- The density near c. -/
theorem Good.flat (h : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (C : Consts a lo hi w R H K ζ μ ε η κ L d) (hD : Dens f g)
    (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S) (hs : |s| ≤ R) :
    |f (c+len f T c*s) - f c| ≤ |a| *len f T c*(R+1) := by
  obtain ⟨hT, hc, hv1, hv2, hv, hk, hk'⟩ := h.basic sp N
  have hR := C.R2.2
  have ha : a ≠ 0 := C.wide.slope
  have hak : 0 < |a| *len f T c := mul_pos (abs_pos.2 ha) hk
  have hη : η ≤ 1/2 := by have := C.sizes.ε1; norm_num at this; linarith
  obtain ⟨G, hG⟩ := block_bias hD ha hk (by linarith : 0 ≤ R) C.η0 hη (h.dev C hD sp N)
  have e : f (c+len f T c*s) - f c = a*len f T c*shape f c (f c) a (len f T c) s := by
    unfold shape; field_simp
  have near : |shape f c (f c) a (len f T c) s - s| ≤ 1 := by
    rw [place_int hD ha hk, abs_div, abs_mul, abs_of_pos hk, div_le_one hak]
    have hn := intervalIntegral.norm_integral_le_abs_integral_norm (μ := volume)
      (f := fun x => g x - a) (a := c) (b := c+len f T c*s)
    simp only [Real.norm_eq_abs] at hn
    refine hn.trans ((intervalIntegral.abs_integral_mono_interval ?_
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hD.dev_int _ _ _)).trans
      (((abs_of_nonneg ?_).trans_le (h.dev C hD sp N)).trans ?_))
    · have hs := abs_le.1 hs
      have h1 := mul_le_mul_of_nonneg_left hs.1 hk.le
      have h2 := mul_le_mul_of_nonneg_left hs.2 hk.le
      have h3 : 0 ≤ len f T c*R := by positivity
      rw [uIoc_of_le (show c-len f T c*R ≤ c+len f T c*R by linarith)]
      refine Ioc_subset_Ioc (le_min (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    · refine intervalIntegral.integral_nonneg_of_forall ?_ fun _ => abs_nonneg _
      have h3 : 0 ≤ len f T c*R := by positivity
      linarith
    · nlinarith
  rw [e, abs_mul, abs_mul, abs_of_pos hk]
  refine mul_le_mul_of_nonneg_left ?_ hak.le
  have := abs_sub_abs_le_abs_sub (shape f c (f c) a (len f T c) s) s
  linarith

theorem Good.time (h : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (C : Consts a lo hi w R H K ζ μ ε η κ L d) (hD : Dens f g)
    (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S) (hs : |s| ≤ R) :
    |T*prim f (c+len f T c*s) - T*prim f c - s| ≤ μ := by
  obtain ⟨hT, hc, hv1, hv2, hv, hk, hk'⟩ := h.basic sp N
  have hR := C.R2.2
  have hlo := sp.pos
  refine (block_time hD.cont hT hv rfl (by linarith : 0 ≤ R) (fun s hs => h.flat C hD sp N hs)
    hs).trans ?_
  have h1 : (len f T c)^2 ≤ (1/(lo*T))^2 := pow_le_pow_left₀ hk.le hk' 2
  have h2 : 0 ≤ T*R*|a| *(R+1) := by positivity
  calc T*(len f T c*R*(|a| *len f T c*(R+1))) = T*R*|a| *(R+1)*(len f T c)^2 := by ring
    _ ≤ T*R*|a| *(R+1)*(1/(lo*T))^2 := mul_le_mul_of_nonneg_left h1 h2
    _ = |a| *(R*(R+1))/lo^2/T := by field_simp
    _ ≤ μ := by rw [div_le_iff₀ hT]; exact N.bend

theorem Good.height (h : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (C : Consts a lo hi w R H K ζ μ ε η κ L d) (sp : Spot f lo hi A B)
    (N : Large f a lo hi A B R μ ε T m S) :
    0 ≤ |a|/f c^2*H ∧ |a|/f c^2*H ≤ |a|/lo^2*H := by
  obtain ⟨hT, hc, hv1, hv2, hv, hk, hk'⟩ := h.basic sp N
  have hlo := sp.pos
  have hH : 0 ≤ H := by have := C.H_eq; have := C.R2.2; linarith
  exact ⟨by positivity, by gcongr⟩

/-- The noise grows at most linearly. -/
theorem Good.grow (h : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (C : Consts a lo hi w R H K ζ μ ε η κ L d) (hD : Dens f g) (hX : Reg f X)
    (hn : (n:ℝ) = T^3) (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S) {t : ℝ}
    (ht : |t - T*prim f c| ≤ R) {y : ℝ} (hy : y ∈ Icc A B) :
    |discr f X T y - z| ≤ (K+|a|/lo^2*H+2) + |T*prim f y - t| := by
  obtain ⟨hT, hc, hv1, hv2, hv, hk, hk'⟩ := h.basic sp N
  have hj := (hD.discr_close hT hn hX (sp.fpos hy)).trans N.jump
  have hR := C.R2.2
  have hd := C.d_eq
  have hL := C.L1
  have hK := C.K0
  have hε := C.ε1
  obtain ⟨m0, m1⟩ := h.height C sp N
  have ht := abs_le.1 ht
  have mo {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have tr : T*prim f y ∈ Icc (0:ℝ) T := by
    have h1 := mo (sp.left.trans hy.1)
    have h2 := mo (hy.2.trans sp.right)
    rw [prim_zero, mul_zero] at h1
    rw [hD.prim_one, mul_one] at h2
    exact ⟨h1, h2⟩
  suffices hh : |batchZ n T (times f X) (T*prim f y) - z| ≤ (K+|a|/lo^2*H+1) + |T*prim f y - t| by
    have := abs_sub_le (discr f X T y) (batchZ n T (times f X) (T*prim f y)) z
    linarith
  obtain ⟨u, hu⟩ : ∃ u, T*prim f y = T*prim f c + u := ⟨T*prim f y - T*prim f c, by ring⟩
  have hosc := h.osc _ tr
  have a0 := mo (show A ≤ A+(B-A)/4 by linarith [sp.lt])
  have b0 := mo (show B-(B-A)/4 ≤ B by linarith [sp.lt])
  have a1 := mo sp.left
  have b1 := mo sp.right
  rw [prim_zero, mul_zero] at a1
  rw [hD.prim_one, mul_one] at b1
  have s0 := h.start
  have s1 := h.stop
  have zf : |batchZ n T (times f X) (T*prim f c + -(d/2+4*L)) - z| ≤ ε :=
    h.calmed.bump.flat _ ⟨le_rfl, by linarith⟩
      (by rw [abs_neg, abs_of_nonneg (by linarith)]; norm_num; linarith)
  have zr : |batchZ n T (times f X) (T*prim f c + (3*d/2+4*L)) - z| ≤ ε :=
    h.calmed.bump.flat _ ⟨by linarith, le_rfl⟩
      (by rw [abs_of_nonneg (by linarith)]; norm_num; linarith)
  rw [hu] at hosc ⊢
  rcases lt_or_ge u (-(d/2+4*L)) with h1 | h1
  · have e1 : |u + (d/2+4*L)| ≤ |T*prim f c + u - t| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    rcases lt_or_ge u (-(d/2+4*L)-Q) with h2 | h2
    · have h3 := hosc (T*prim f c + -(d/2+4*L)) ⟨by linarith, by linarith⟩
      have h4 := abs_sub_le (batchZ n T (times f X) (T*prim f c + u))
        (batchZ n T (times f X) (T*prim f c + -(d/2+4*L))) z
      have h5 : Q ≤ |u + (d/2+4*L)| := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    · have := h.calmed.left u ⟨h2, h1.le⟩
      linarith
  rcases lt_or_ge (3*d/2+4*L) u with h3 | h3
  · have e1 : |u - (3*d/2+4*L)| ≤ |T*prim f c + u - t| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    rcases lt_or_ge (3*d/2+4*L+Q) u with h2 | h2
    · have h3 := hosc (T*prim f c + (3*d/2+4*L)) ⟨by linarith, by linarith⟩
      have h4 := abs_sub_le (batchZ n T (times f X) (T*prim f c + u))
        (batchZ n T (times f X) (T*prim f c + (3*d/2+4*L))) z
      have h5 : Q ≤ |u - (3*d/2+4*L)| := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    · have := h.calmed.right u ⟨h3.le, h2⟩
      linarith
  · have b1 := h.calmed.bump.floor u ⟨by linarith, h3⟩
    have b2 := h.calmed.bump.top u ⟨by linarith, h3⟩
    have := abs_nonneg (T*prim f c + u - t)
    rw [abs_le]; constructor <;> linarith

end OracleCount.MenuOrder

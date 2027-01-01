import TameRate.Tame

/-! # Two kinds of sides

Near a point p, on one side, a definable density f in L² is of one of two kinds.

* `Mild`: f and |x-p| |f'| are at most C |x-p|^(-1/5).
* `PoleAt`: f falls with the distance, and |x-p| |f'| is between k f and f.

At a pole let y be the distance with y f = t. Nearer to p the smaller term in Mₙ is f², and farther it is the other one
(`PoleAt.low_near`, `PoleAt.low_far`). Here t is at most 1/m. -/

open MeasureTheory Set Filter FirstOrder TameBins
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {s : Bool} {p R r y k t C : ℝ} {m : ℕ}

def Mild (f : ℝ → ℝ) (s : Bool) (p R C : ℝ) : Prop := ∀ y ∈ Ioo 0 R, DifferentiableAt ℝ f (pt s p y) ∧
  f (pt s p y) ≤ C*y^(-(1/5):ℝ) ∧ y*|deriv f (pt s p y)| ≤ C*y^(-(1/5):ℝ)

structure PoleAt (f : ℝ → ℝ) (s : Bool) (p R k : ℝ) : Prop extends Steady f s p R k where
  falls : AntitoneOn (fun y => f (pt s p y)) (Ioo 0 R)

/-- One of the two kinds. -/
def Kind (f : ℝ → ℝ) (s : Bool) (p R : ℝ) : Prop := (∃ C, 0 < C ∧ Mild f s p R C) ∨ ∃ k, PoleAt f s p R k

theorem Mild.shrink (h : Mild f s p R C) (hrR : r ≤ R) : Mild f s p r C := fun y hy => h y ⟨hy.1, hy.2.trans_le hrR⟩

theorem PoleAt.shrink (h : PoleAt f s p R k) (hr : 0 < r) (hrR : r ≤ R) : PoleAt f s p r k := by
  have hj := side_in (s := s) (p := p) le_rfl hrR
  have hs : Ioo (lft s p 0 r) (rgt s p 0 r) ⊆ Ioo (lft s p 0 R) (rgt s p 0 R) := Ioo_subset_Ioo hj.1 hj.2
  have hi : Ioo 0 r ⊆ Ioo 0 R := Ioo_subset_Ioo le_rfl hrR
  exact ⟨⟨hr, h.left.trans hj.1, hj.2.trans h.right, h.kpos, h.kone, h.mono.imp (·.mono hs) (·.mono hs),
    fun y hy => h.diff y (hi hy), fun y hy => h.fpos y (hi hy), fun y hy => h.slope y (hi hy)⟩, h.falls.mono hi⟩

theorem Kind.shrink (h : Kind f s p R) (hr : 0 < r) (hrR : r ≤ R) : Kind f s p r := by
  rcases h with ⟨C, hC, h⟩ | ⟨k, h⟩
  · exact Or.inl ⟨C, hC, h.shrink hrR⟩
  · exact Or.inr ⟨k, h.shrink hr hrR⟩

/-- A bounded side is mild, if |x-p| |f'| is bounded too. -/
theorem mild_of (hR1 : R ≤ 1) (hd : ∀ y ∈ Ioo 0 R, DifferentiableAt ℝ f (pt s p y)) (hC : 0 ≤ C)
    (h1 : ∀ y ∈ Ioo 0 R, f (pt s p y) ≤ C ∧ y*|deriv f (pt s p y)| ≤ C) : Mild f s p R C := fun y hy => by
  have h2 : 1 ≤ y^(-(1/5):ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 (hy.2.le.trans hR1) (by norm_num)
  have h3 : C ≤ C*y^(-(1/5):ℝ) := le_mul_of_one_le_right hC h2
  exact ⟨hd y hy, (h1 y hy).1.trans h3, (h1 y hy).2.trans h3⟩

namespace Piece

theorem kind_slow (h : Piece f s p R) (hS : SDens f)
    (hc : ∀ y ∈ Ioo 0 R, y*|deriv f (pt s p y)| ≤ f (pt s p y)/5) : Kind f s p (R/2) := by
  have hup := h.slow_up hc
  have hr := half_pos h.pos
  have hrR : R/2 < R := by linarith [h.pos]
  set C := (R/2)^(1/5:ℝ) * f (pt s p (R/2)) with hC
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (hS.nonneg _)
  refine Or.inl ⟨C+1, by linarith, fun y hy => ?_⟩
  have hy0 := hy.1
  have my : y ∈ Ioo 0 R := ⟨hy.1, hy.2.trans hrR⟩
  have h1 : y^(1/5:ℝ) * f (pt s p y) ≤ C := hup my ⟨hr, hrR⟩ hy.2.le
  have h2 : f (pt s p y) ≤ (C+1)*y^(-(1/5):ℝ) := by
    rw [Real.rpow_neg hy0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  have := hc y my
  have := hS.nonneg (pt s p y)
  exact ⟨h.diffAt my, h2, by linarith⟩

theorem kind_steady (h : Piece f s p R) (hS : SDens f) (hR1 : R ≤ 1) (hk : 0 < k) (hk1 : k ≤ 1)
    (hp : ∀ y ∈ Ioo 0 R, 0 < f (pt s p y)) (hc : ∀ y ∈ Ioo 0 R, k*f (pt s p y) ≤ y*|deriv f (pt s p y)| ∧
      y*|deriv f (pt s p y)| ≤ f (pt s p y)) : Kind f s p (R/2) := by
  have hr := half_pos h.pos
  have hrR : R/2 < R := by linarith [h.pos]
  have hs : Steady f s p R k :=
    ⟨h.pos, h.left, h.right, hk, hk1, h.mono_f hS.nonneg, fun _ hy => h.diffAt hy, hp, hc⟩
  rcases h.mono_dist hS.nonneg with hm | hm
  · have my {y} (hy : y ∈ Ioo 0 (R/2)) : y ∈ Ioo 0 R := ⟨hy.1, hy.2.trans hrR⟩
    have hb {y} (hy : y ∈ Ioo 0 (R/2)) : f (pt s p y) ≤ f (pt s p (R/2)) := hm (my hy) ⟨hr, hrR⟩ hy.2.le
    exact Or.inl ⟨_, hp _ ⟨hr, hrR⟩, mild_of (by linarith) (fun y hy => h.diffAt (my hy)) (hS.nonneg _)
      fun y hy => ⟨hb hy, (hc y (my hy)).2.trans (hb hy)⟩⟩
  · exact Or.inr ⟨k, (PoleAt.mk hs hm).shrink hr hrR.le⟩

/-- If f' is monotone too, a fast change gives a mild side. -/
theorem kind_fast (h : Piece f s p R) (hS : SDens f) (hR1 : R ≤ 1) (hp : ∀ y ∈ Ioo 0 R, 0 < f (pt s p y))
    (hc : ∀ y ∈ Ioo 0 R, f (pt s p y) < y*|deriv f (pt s p y)|)
    (hm' : Mono (deriv f) (Ioo (lft s p 0 R) (rgt s p 0 R))) : Kind f s p (R/2) := by
  have hr := half_pos h.pos
  have hrR : R/2 < R := by linarith [h.pos]
  have mr : R/2 ∈ Ioo 0 R := ⟨hr, hrR⟩
  have my {y} (hy : y ∈ Ioo 0 (R/2)) : y ∈ Ioo 0 R := ⟨hy.1, hy.2.trans hrR⟩
  have hm : MonotoneOn (fun y => f (pt s p y)) (Ioo 0 R) :=
    (h.mono_dist hS.nonneg).resolve_right (h.fast_up hS hp hc)
  have hb {y} (hy : y ∈ Ioo 0 (R/2)) : f (pt s p y) ≤ f (pt s p (R/2)) := hm (my hy) mr hy.2.le
  -- |f'| as a function of the distance
  have hD : MonotoneOn (fun y => |deriv f (pt s p y)|) (Ioo 0 R) ∨
      AntitoneOn (fun y => |deriv f (pt s p y)|) (Ioo 0 R) := by
    have key : ∃ σ : ℝ, ∀ y ∈ Ioo 0 R, |deriv f (pt s p y)| = σ * deriv f (pt s p y) := by
      refine ⟨if s then 1 else -1, fun y hy => ?_⟩
      have h1 : HasDerivAt (fun y : ℝ => pt s p y) (if s then 1 else -1) y := by
        cases s
        · simpa [pt] using (hasDerivAt_id y).const_sub p
        · simpa [pt] using (hasDerivAt_id y).const_add p
      have h2 := HasDerivAt.comp (h₂ := f) y (h.diffAt hy).hasDerivAt h1
      have h3 : 0 ≤ deriv (fun y => f (pt s p y)) y := by
        rw [← derivWithin_of_isOpen isOpen_Ioo hy]; exact hm.derivWithin_nonneg
      have h4 : deriv (fun y => f (pt s p y)) y = deriv f (pt s p y) * (if s then 1 else -1) := h2.deriv
      rw [h4] at h3
      cases s
      · simp only [Bool.false_eq_true, ite_false] at h3 ⊢
        rw [abs_of_nonpos (by linarith)]; ring
      · simp only [ite_true] at h3 ⊢
        rw [abs_of_nonneg (by linarith)]; ring
    obtain ⟨σ, hσ⟩ := key
    have hq : Mono (fun y => deriv f (pt s p y)) (Ioo 0 R) := by
      cases s
      · rcases hm' with hm | hm
        · exact Or.inr fun x hx y hy hxy => hm (pt_mem.mpr hy) (pt_mem.mpr hx) (by simp [pt]; linarith)
        · exact Or.inl fun x hx y hy hxy => hm (pt_mem.mpr hy) (pt_mem.mpr hx) (by simp [pt]; linarith)
      · rcases hm' with hm | hm
        · exact Or.inl fun x hx y hy hxy => hm (pt_mem.mpr hx) (pt_mem.mpr hy) (by simp only [pt]; simpa using hxy)
        · exact Or.inr fun x hx y hy hxy => hm (pt_mem.mpr hx) (pt_mem.mpr hy) (by simp only [pt]; simpa using hxy)
    rcases le_total 0 σ with h0 | h0 <;> rcases hq with hq | hq
    · exact Or.inl fun x hx y hy hxy => by simpa only [hσ x hx, hσ y hy] using mul_le_mul_of_nonneg_left (hq hx hy hxy) h0
    · exact Or.inr fun x hx y hy hxy => by simpa only [hσ x hx, hσ y hy] using mul_le_mul_of_nonneg_left (hq hx hy hxy) h0
    · exact Or.inr fun x hx y hy hxy => by simpa only [hσ x hx, hσ y hy] using mul_le_mul_of_nonpos_left (hq hx hy hxy) h0
    · exact Or.inl fun x hx y hy hxy => by simpa only [hσ x hx, hσ y hy] using mul_le_mul_of_nonpos_left (hq hx hy hxy) h0
  set F := f (pt s p (R/2))
  have hF : 0 < F := hp _ mr
  set G := |deriv f (pt s p (R/2))|
  have hG : 0 ≤ G := abs_nonneg _
  refine Or.inl ⟨2*F+G, by positivity, mild_of (by linarith) (fun y hy => h.diffAt (my hy)) (by positivity) fun y hy => ?_⟩
  refine ⟨by linarith [hb hy], ?_⟩
  rcases hD with hD | hD
  · have h1 : |deriv f (pt s p y)| ≤ G := hD (my hy) mr hy.2.le
    have h2 : y * |deriv f (pt s p y)| ≤ 1 * G := mul_le_mul (by linarith [hy.2]) h1 (abs_nonneg _) zero_le_one
    linarith
  · have hy2 : y/2 < y := by linarith [hy.1]
    have hsub : ∀ z ∈ Icc (y/2) y, z ∈ Ioo 0 R := fun z hz => ⟨by linarith [hz.1, hy.1], hz.2.trans_lt (my hy).2⟩
    have hcont : ContinuousOn (fun y => f (pt s p y)) (Icc (y/2) y) := fun z hz => by
      obtain ⟨D, h1, -⟩ := pt_deriv (h.diffAt (hsub z hz)); exact h1.continuousAt.continuousWithinAt
    obtain ⟨z, hz, h3⟩ := exists_deriv_eq_slope (fun y => f (pt s p y)) hy2 hcont fun z hz => by
      obtain ⟨D, h1, -⟩ := pt_deriv (h.diffAt (hsub z (Ioo_subset_Icc_self hz)))
      exact h1.differentiableAt.differentiableWithinAt
    have hz' := hsub z (Ioo_subset_Icc_self hz)
    obtain ⟨D, h1, h2⟩ := pt_deriv (h.diffAt hz')
    have h4 : |deriv f (pt s p y)| ≤ |D| := h2 ▸ hD hz' (my hy) hz.2.le
    have h5 : f (pt s p (y/2)) ≤ f (pt s p y) := hm (hsub _ ⟨le_rfl, hy2.le⟩) (my hy) hy2.le
    rw [h1.deriv, eq_div_iff (by linarith)] at h3
    have h6 : |D| * (y/2) ≤ F := by
      have h7 : 0 ≤ D * (y - y/2) := by rw [h3]; linarith
      have h8 : 0 ≤ D := nonneg_of_mul_nonneg_left h7 (by linarith)
      rw [abs_of_nonneg h8]; nlinarith [hS.nonneg (pt s p (y/2)), hb hy]
    nlinarith [mul_le_mul_of_nonneg_left h4 hy.1.le]

end Piece

/-! ### The smaller term at a pole -/

theorem low_ge (ht : 0 ≤ t) (htm : t ≤ 1/(m:ℝ)) (hm : 0 < m) {x a : ℝ} (ha : 0 ≤ a) (h : a ≤ f x*|deriv f x|) :
    min (f x ^ 2) ((t*a)^(2/3:ℝ)) ≤ low f m x := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine min_le_min le_rfl ?_
  rw [Real.mul_rpow ht ha, TameRisk.rate, Real.rpow_neg hm'.le, ← Real.inv_rpow hm'.le, ← one_div]
  gcongr

theorem two_thirds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b^3) : a^(2/3:ℝ) ≤ b^2 := by
  calc _ ≤ (b^3)^(2/3:ℝ) := Real.rpow_le_rpow ha h (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hb, ← Real.rpow_natCast b 2]; norm_num

theorem two_thirds' {a b : ℝ} (hb : 0 ≤ b) (h : b^3 ≤ a) : b^2 ≤ a^(2/3:ℝ) := by
  calc _ = (b^3)^(2/3:ℝ) := by rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hb, ← Real.rpow_natCast b 2]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by norm_num)

namespace PoleAt

theorem low_both (h : PoleAt f s p R k) (hy : y ∈ Ioo 0 R) (ht : 0 ≤ t) (htm : t ≤ 1/(m:ℝ)) (hm : 0 < m) :
    k * min (f (pt s p y)^2) ((t*(f (pt s p y)^2/y))^(2/3:ℝ)) ≤ low f m (pt s p y) := by
  have hk := h.kpos
  have hk1 := h.kone
  have hF := h.fpos y hy
  have hy0 := hy.1
  set F := f (pt s p y)
  have h1 : k*(F^2/y) ≤ F*|deriv f (pt s p y)| := by
    rw [mul_div_assoc', div_le_iff₀ hy0]
    have := mul_le_mul_of_nonneg_left (h.slope y hy).1 hF.le
    nlinarith
  refine le_trans ?_ (low_ge ht htm hm (by positivity) h1)
  have e : (t*(k*(F^2/y)))^(2/3:ℝ) = k^(2/3:ℝ) * (t*(F^2/y))^(2/3:ℝ) := by
    rw [← Real.mul_rpow hk.le (by positivity)]; ring_nf
  have h2 : k ≤ k^(2/3:ℝ) := by
    nth_rewrite 1 [← Real.rpow_one k]
    exact Real.rpow_le_rpow_of_exponent_ge hk hk1 (by norm_num)
  have h3 : 0 ≤ (t*(F^2/y))^(2/3:ℝ) := by positivity
  rw [e, mul_min_of_nonneg _ _ hk.le]
  exact min_le_min (mul_le_of_le_one_left (sq_nonneg _) hk1) (mul_le_mul_of_nonneg_right h2 h3)

theorem low_near (h : PoleAt f s p R k) (hy : y ∈ Ioo 0 R) (ht : 0 ≤ t) (htm : t ≤ 1/(m:ℝ)) (hm : 0 < m)
    (hf : y * f (pt s p y) ≤ t) : k * f (pt s p y)^2 ≤ low f m (pt s p y) := by
  refine le_of_eq_of_le ?_ (h.low_both hy ht htm hm)
  rw [min_eq_left]
  have hF := h.fpos y hy
  refine two_thirds' hF.le ?_
  rw [mul_div_assoc', le_div_iff₀ hy.1]
  nlinarith [mul_le_mul_of_nonneg_right hf (sq_nonneg (f (pt s p y)))]

theorem low_far (h : PoleAt f s p R k) (hy : y ∈ Ioo 0 R) (ht : 0 ≤ t) (htm : t ≤ 1/(m:ℝ)) (hm : 0 < m)
    (hf : t ≤ y * f (pt s p y)) : k * (t*(f (pt s p y)^2/y))^(2/3:ℝ) ≤ low f m (pt s p y) := by
  refine le_of_eq_of_le ?_ (h.low_both hy ht htm hm)
  rw [min_eq_right]
  have hF := h.fpos y hy
  have hy0 := hy.1
  refine two_thirds (by positivity) hF.le ?_
  rw [mul_div_assoc', div_le_iff₀ hy.1]
  nlinarith [mul_le_mul_of_nonneg_right hf (sq_nonneg (f (pt s p y)))]

/-- **The distance y with y f = t.** -/
theorem cross (h : PoleAt f s p R k) (hS : SDens f) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y ∈ Ioo 0 R, y * f (pt s p y) = t ∧
    ∀ m : ℕ, 0 < m → t ≤ 1/(m:ℝ) → k * (t^2/y) ≤ ∫ x in (0:ℝ)..1, low f m x := by
  have hr := half_pos h.pos
  have hrR : R/2 < R := by linarith [h.pos]
  have mr : R/2 ∈ Ioo 0 R := ⟨hr, hrR⟩
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hr (h.fpos _ mr))] with t ht
  have hz : Tendsto (fun x => ∫ u in lft s p 0 x..rgt s p 0 x, f u) (𝓝[>] 0) (𝓝 0) :=
    (side_zero hS.int).mono_left nhdsWithin_le_nhds
  obtain ⟨y1, hy1, h1⟩ := ((hz.eventually (gt_mem_nhds ht.1)).and (Ioo_mem_nhdsGT hr)).exists
  have my1 : y1 ∈ Ioo 0 R := ⟨h1.1, h1.2.trans hrR⟩
  -- a fall with the distance, and the integral
  have int_ge {g : ℝ → ℝ} {y c : ℝ} (hy : y ∈ Ioo 0 R) (hg : ∀ a b, IntervalIntegrable g volume a b)
      (hc : ∀ z ∈ Ioo 0 y, c ≤ g (pt s p z)) : y * c ≤ ∫ u in lft s p 0 y..rgt s p 0 y, g u := by
    have h2 := intervalIntegral.integral_mono_on_of_le_Ioo (lft_le (s := s) (p := p) hy.1.le)
      (intervalIntegrable_const (c := c)) (hg _ _) fun x hx => by
        obtain ⟨z, hz, rfl⟩ := exists_pt hx; exact hc z hz
    rwa [intervalIntegral.integral_const, rgt_sub_lft, sub_zero, smul_eq_mul] at h2
  have h2 : y1 * f (pt s p y1) ≤ t :=
    (int_ge my1 hS.int fun z hz => h.falls ⟨hz.1, hz.2.trans my1.2⟩ my1 hz.2.le).trans hy1.le
  have hcont : ContinuousOn (fun y => y * f (pt s p y)) (Icc y1 (R/2)) := fun z hz => by
    obtain ⟨D, h3, -⟩ := pt_deriv (h.diff z ⟨h1.1.trans_le hz.1, hz.2.trans_lt hrR⟩)
    exact ((hasDerivAt_id z).mul h3).continuousAt.continuousWithinAt
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc h1.2.le hcont ⟨h2, ht.2.le⟩
  have my : y ∈ Ioo 0 R := ⟨h1.1.trans_le hy.1, hy.2.trans_lt hrR⟩
  refine ⟨y, my, e, fun m hm htm => ?_⟩
  have e : y * f (pt s p y) = t := e
  have hy0 := my.1
  have hk := h.kpos
  have h3 := int_ge (g := low f m) (c := k * f (pt s p y)^2) my (low_int hS m) fun z hz => by
    have mz : z ∈ Ioo 0 R := ⟨hz.1, hz.2.trans my.2⟩
    have a1 : f (pt s p y) ≤ f (pt s p z) := h.falls mz my hz.2.le
    have a2 : z * f (pt s p z) ≤ t := e ▸ h.up mz my hz.2.le
    have a3 := (h.fpos y my).le
    exact le_trans (by gcongr) (h.low_near mz ht.1.le htm hm a2)
  have hj := side_in (s := s) (p := p) le_rfl my.2.le
  calc k*(t^2/y) = y * (k * f (pt s p y)^2) := by rw [← e]; field_simp
    _ ≤ _ := h3
    _ ≤ _ := intervalIntegral.integral_mono_interval (h.left.trans hj.1) (lft_le hy0.le) (hj.2.trans h.right)
        (Eventually.of_forall fun x => low_nonneg hS.nonneg m x) (low_int hS m _ _)

end PoleAt
end OracleCount.TameRate

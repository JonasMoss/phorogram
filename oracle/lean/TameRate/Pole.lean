import TameRate.Sides

/-! # The pole x^(-β)

`pow_order`: for (1-β) x^(-β), 0 < β < 1/2, the best bins lose an amount of order Mₙ. No o-minimal structure is used.
The pole is steady at 0, and the rate is bounded near every other point. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {s : Bool} {p R r y β x : ℝ} {n : ℕ}

theorem pt_inj (s : Bool) (p : ℝ) : Function.Injective (pt s p) := fun x y h => by
  cases s <;> simpa [pt] using h

/-- A property for all small distances holds up to some distance. -/
theorem small {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝[>] (0:ℝ), P y) (hR : 0 < R) :
    ∃ r, 0 < r ∧ r ≤ R ∧ ∀ y ∈ Ioo 0 r, P y := by
  obtain ⟨t, ht, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h
  have ht : 0 < t := ht
  exact ⟨min t R, lt_min ht hR, min_le_right _ _, fun y hy => h1 ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩⟩

/-- There are no cuts at small distances. -/
theorem free_near (E : Finset ℝ) (s : Bool) (p : ℝ) (hR : 0 < R) :
    ∃ r, 0 < r ∧ r ≤ R ∧ Disjoint (Ioo (lft s p 0 r) (rgt s p 0 r)) (E : Set ℝ) := by
  have hF : {y | pt s p y ∈ (E : Set ℝ)}.Finite := E.finite_toSet.preimage (pt_inj s p).injOn
  have h1 : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∉ {y | pt s p y ∈ (E : Set ℝ)} := by
    have h2 : IsClosed ({y | pt s p y ∈ (E : Set ℝ)} \ {0}) := (hF.subset sdiff_subset).isClosed
    filter_upwards [nhdsWithin_le_nhds (h2.isOpen_compl.mem_nhds (by simp : (0:ℝ) ∉ _)), self_mem_nhdsWithin]
      with y h3 h4 h5
    exact h3 ⟨h5, (mem_Ioi.mp h4).ne'⟩
  obtain ⟨r, hr, hrR, h2⟩ := small h1 hR
  refine ⟨r, hr, hrR, Set.disjoint_left.mpr fun x hx hxE => ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_pt hx
  exact h2 y hy hxE

/-- Between the cuts of `Pieces`. -/
theorem piece_near (hP : Pieces f) (hR : 0 < R) (h0 : 0 ≤ lft s p 0 R) (h1 : rgt s p 0 R ≤ 1) :
    ∃ r, 0 < r ∧ r ≤ R ∧ Piece f s p r := by
  obtain ⟨E, hE⟩ := hP
  obtain ⟨r, hr, hrR, h2⟩ := free_near E s p hR
  have hj := side_in (s := s) (p := p) le_rfl hrR
  obtain ⟨a, b, c⟩ := hE _ _ (h0.trans hj.1) (lft_lt hr) (hj.2.trans h1) h2
  exact ⟨r, hr, hrR, hr, h0.trans hj.1, hj.2.trans h1, a, b, c⟩

theorem cut_pow (β : ℝ) : cut (Shape.pow β) = Shape.pow β := by
  rw [cut, Shape.pow, Set.indicator_indicator, inter_self]

theorem pow_fine (h0 : 0 < β) (h1 : β < 1/2) (hR : 0 < R) (hl : 0 ≤ lft s p 0 R) (hr : rgt s p 0 R ≤ 1) :
    Fine (Shape.pow β) s p := by
  have hS := Infinite.cut_sDens (Shape.pow_dens h1)
  rw [cut_pow] at hS
  have hin {y : ℝ} (hy : y ∈ Ioo 0 R) : pt s p y ∈ Ioo (0:ℝ) 1 := by
    have h2 : pt s p y ∈ Ioo (lft s p 0 R) (rgt s p 0 R) := pt_mem.mpr hy
    exact ⟨hl.trans_lt h2.1, h2.2.trans_le hr⟩
  rcases hl.eq_or_lt with h2 | h2
  · -- the pole itself, or the left side of a point
    cases s
    · -- use the half near p
      obtain ⟨r, hr0, hrR, hP⟩ := piece_near (Shape.pow_pieces h0) (half_pos hR)
        (hl.trans (side_in (s := false) (p := p) le_rfl (half_le_self hR.le)).1)
        ((side_in (s := false) (p := p) le_rfl (half_le_self hR.le)).2.trans hr)
      have ep : p = R := by simp only [lft, Bool.false_eq_true, ite_false] at h2; linarith
      refine hP.flat hS hr0 le_rfl (H := fun _ => (β*(1-β)^2)^(2/3:ℝ) * (R/2)^(-((4*β+2)/3))) intervalIntegrable_const
        fun y hy => ?_
      rw [Shape.pow_rate h0 (by linarith) (hin ⟨hy.1, by linarith [hy.2]⟩)]
      have : 0 < 1-β := by linarith
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) (by positivity)
      simp only [pt, Bool.false_eq_true, ite_false]; linarith [hy.2]
    · have ep : p = 0 := by simp only [lft, ite_true] at h2; linarith
      subst ep
      have hm := (Shape.pow_pieces h0 : Pieces (Shape.pow β))
      have hp {y : ℝ} (hy : y ∈ Ioo 0 R) : y ∈ Ioo (0:ℝ) 1 := by simpa [pt] using hin hy
      have h3 : 0 < 1-β := by linarith
      refine ⟨R, Or.inr ⟨β, hR, hl, hr, h0, by linarith, Or.inr fun x hx y hy hxy => ?_, fun y hy => ?_, fun y hy => ?_,
        fun y hy => ?_⟩⟩
      · simp only [lft, rgt, ite_true, zero_add] at hx hy
        have hx := hp hx
        have hy := hp hy
        rw [Shape.pow_eq ⟨hx.1, hx.2.le⟩, Shape.pow_eq ⟨hy.1, hy.2.le⟩]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx.1 hxy (by linarith)) h3.le
      · exact (Shape.pow_deriv (hin hy)).differentiableAt
      · have h4 := hin hy
        rw [Shape.pow_eq ⟨h4.1, h4.2.le⟩]
        have := h4.1
        positivity
      · have h4 := hp hy
        have hy0 := h4.1
        have e : pt true 0 y = y := by simp [pt]
        have e2 : y*|deriv (Shape.pow β) y| = β*Shape.pow β y := by
          rw [(Shape.pow_deriv h4).deriv, Shape.pow_eq ⟨h4.1, h4.2.le⟩, abs_mul, abs_of_pos h3, abs_mul, abs_neg,
            abs_of_pos h0, abs_of_pos (by positivity), show -β-1 = -β + (-1) by ring, Real.rpow_add hy0,
            Real.rpow_neg_one]
          field_simp
        have h5 : 0 ≤ Shape.pow β y := hS.nonneg y
        rw [e, e2]
        exact ⟨le_rfl, mul_le_of_le_one_left h5 (by linarith)⟩
  · obtain ⟨r, hr0, hrR, hP⟩ := piece_near (Shape.pow_pieces h0) hR hl hr
    refine hP.flat hS hr0 le_rfl (H := fun _ => (β*(1-β)^2)^(2/3:ℝ) * (lft s p 0 R)^(-((4*β+2)/3)))
      intervalIntegrable_const fun y hy => ?_
    have hy' : y ∈ Ioo 0 R := ⟨hy.1, hy.2.trans_le hrR⟩
    rw [Shape.pow_rate h0 (by linarith) (hin hy')]
    have : 0 < 1-β := by linarith
    have h3 : pt s p y ∈ Ioo (lft s p 0 R) (rgt s p 0 R) := pt_mem.mpr hy'
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2 h3.1.le (by linarith)) (by positivity)

theorem pow_not_const (h0 : 0 < β) (h1 : β < 1/2) : ¬ PiecewiseConstant (Shape.pow β) := by
  rintro ⟨E, hE⟩
  obtain ⟨r, hr, hr1, h2⟩ := free_near E true 0 one_pos
  simp only [lft, rgt, ite_true, zero_add] at h2
  obtain ⟨c, hc⟩ := hE 0 r le_rfl hr hr1 h2
  have e1 := hc (r/3) ⟨by positivity, by linarith⟩
  have e2 := hc (r/2) ⟨by positivity, by linarith⟩
  rw [← e2, Shape.pow_eq ⟨by positivity, by linarith⟩, Shape.pow_eq ⟨by positivity, by linarith⟩] at e1
  have h3 : (r/2)^(-β) < (r/3)^(-β) := Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
  have h4 := mul_lt_mul_of_pos_left h3 (by linarith : 0 < 1-β)
  linarith

/-- **The loss of the best bins for the pole.** -/
theorem pow_order (h0 : 0 < β) (h1 : β < 1/2) : HasOrder (Shape.pow β) := by
  refine order_of_fine (Shape.pow_dens h1) (Shape.pow_pieces h0) (pow_not_const h0 h1) (fun p hp => ?_) fun p hp => ?_
  · rw [cut_pow]
    exact pow_fine h0 h1 (R := 1-p) (by linarith [hp.2]) (by simpa [lft] using hp.1) (by simp [rgt])
  · rw [cut_pow]
    exact pow_fine h0 h1 (R := p) hp.1 (by simp [lft]) (by simpa [rgt] using hp.2)

/-! ### The size of Mₙ -/

/-- The distance at which the two terms of the minimum cross, up to a constant. -/
def cross (β : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-(1/(1-β)):ℝ)

theorem cross_pow (n : ℕ) (t : ℝ) : cross β n ^ t = (n:ℝ)^(-(t/(1-β))) := by
  rw [cross, ← Real.rpow_mul n.cast_nonneg]; congr 1; ring

/-- The constant of the lower bounds. -/
def lowC (β : ℝ) : ℝ := min ((1-β)^2) ((β*(1-β)^2)^(2/3:ℝ))

theorem lowC_pos (h0 : 0 < β) (h1 : β < 1/2) : 0 < lowC β := by
  have : 0 < 1-β := by linarith
  exact lt_min (by positivity) (by positivity)

theorem min_core {A C c a b t : ℝ} (hA : c ≤ A) (hC : c ≤ C) (hA1 : A ≤ 1) (hC1 : C ≤ 1) (hc : 0 < c) (ha : 0 < a)
    (ht : 0 < t) (e : b = t*a) : (1 ≤ t → c*a ≤ min (A*a) (C*b)) ∧ (t ≤ 1 → c*b ≤ min (A*a) (C*b)) ∧
      min (A*a) (C*b) ≤ a ∧ min (A*a) (C*b) ≤ b := by
  have hb : 0 < b := by rw [e]; positivity
  refine ⟨fun h => le_min (by gcongr) ?_, fun h => le_min ?_ (by gcongr),
    (min_le_left _ _).trans (mul_le_of_le_one_left ha.le hA1), (min_le_right _ _).trans (mul_le_of_le_one_left hb.le hC1)⟩
  · have : a ≤ b := by rw [e]; exact le_mul_of_one_le_left ha.le h
    exact mul_le_mul hC this ha.le (hc.le.trans hC)
  · have : b ≤ a := by rw [e]; exact mul_le_of_le_one_left ha.le h
    exact mul_le_mul hA this hb.le (hc.le.trans hA)

theorem low_pole (h0 : 0 < β) (h1 : β < 1/2) (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    (x ≤ cross β n → lowC β * x^(-(2*β)) ≤ low (Shape.pow β) n x) ∧
    (cross β n ≤ x → lowC β * ((n:ℝ)^(-(2/3):ℝ) * x^(-((4*β+2)/3))) ≤ low (Shape.pow β) n x) ∧
    low (Shape.pow β) n x ≤ x^(-(2*β)) ∧ low (Shape.pow β) n x ≤ (n:ℝ)^(-(2/3):ℝ) * x^(-((4*β+2)/3)) := by
  have hx0 := hx.1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 0 < 1-β := by linarith
  have e1 : Shape.pow β x ^ 2 = (1-β)^2 * x^(-(2*β)) := Shape.pow_sq ⟨hx.1, hx.2.le⟩
  have e2 := Shape.pow_rate h0 (by linarith : β < 1) hx
  have hc : cross β n ^ (1-β) = (n:ℝ)^(-1:ℝ) := by rw [cross_pow n, div_self hb.ne']
  have hc0 : 0 < cross β n := by unfold cross; positivity
  -- the ratio of the two powers
  have er : (n:ℝ)^(-(2/3):ℝ) * x^(-((4*β+2)/3)) = (n*x^(1-β))^(-(2/3):ℝ) * x^(-(2*β)) := by
    rw [Real.mul_rpow hn'.le (by positivity), ← Real.rpow_mul hx0.le, mul_assoc, ← Real.rpow_add hx0]
    congr 2; ring
  have hone : (n:ℝ)*(cross β n)^(1-β) = 1 := by rw [hc, Real.rpow_neg_one, mul_inv_cancel₀ hn'.ne']
  have hp1 : 0 < x^(-(2*β)) := by positivity
  have hp2 : 0 < (n:ℝ)^(-(2/3):ℝ) * x^(-((4*β+2)/3)) := by positivity
  have g1 : lowC β ≤ (1-β)^2 := min_le_left _ _
  have g2 : lowC β ≤ (β*(1-β)^2)^(2/3:ℝ) := min_le_right _ _
  have g0 := lowC_pos h0 h1
  rw [low, e1, e2]
  have e3 : (n:ℝ)^(-(2/3):ℝ) * ((β*(1-β)^2)^(2/3:ℝ) * x^(-((4*β+2)/3))) =
      (β*(1-β)^2)^(2/3:ℝ) * ((n:ℝ)^(-(2/3):ℝ) * x^(-((4*β+2)/3))) := by ring
  rw [e3]
  have u1 : (1-β)^2 ≤ 1 := pow_le_one₀ hb.le (by linarith)
  have u2 : (β*(1-β)^2)^(2/3:ℝ) ≤ 1 := Real.rpow_le_one (by positivity) (by nlinarith) (by norm_num)
  have ht : 0 < ((n:ℝ)*x^(1-β))^(-(2/3):ℝ) := by positivity
  obtain ⟨k1, k2, k3, k4⟩ := min_core g1 g2 u1 u2 g0 hp1 ht er
  refine ⟨fun h => k1 ?_, fun h => k2 ?_, k3, k4⟩
  · have h3 : (n:ℝ)*x^(1-β) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le h hb.le) hn'.le).trans_eq hone
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) h3 (by norm_num)
  · have h3 : 1 ≤ (n:ℝ)*x^(1-β) :=
      hone.symm.trans_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc0.le h hb.le) hn'.le)
    exact Real.rpow_le_one_of_one_le_of_nonpos h3 (by norm_num)

end OracleCount.TameRate

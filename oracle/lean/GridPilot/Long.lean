module

public import GridPilot.Tame

/-! # Long bins of a fit to a pilot

Near a point where f has slope a ≠ 0 a long bin of the fit to g would profit from a split, for g as
for f: the slope contributes |a| to the difference of the means per unit length, and g - f at most
|a|/32. Very long bins are excluded by the size of the loss. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {x a : ℝ} {i j s J M : ℕ}

theorem prim_close (hf : Continuous f) (hg : Continuous g) {l r η : ℝ} (hlr : l < r)
    (h : ∀ y ∈ Icc l r, |g y - f y| ≤ η) :
    |(prim g r - prim g l) - (prim f r - prim f l)| ≤ η * (r-l) := by
  rw [prim_sub hg, prim_sub hf, ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := η)
    (f := fun y => g y - f y)
    fun y hy => by rw [uIoc_of_le hlr.le] at hy; exact h y (Ioc_subset_Icc_self hy)
  rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hlr)] at this

/-- A bin of the fit to g that contains the site s has less than M or less than w cells. -/
theorem medium_pilot (hf : Continuous f) (hg : Continuous g) (hn : 0 < n) (hG : 0 < G)
    (h : GridFit g X G B) (ha : a ≠ 0) {ρ : ℝ}
    (hlin : ∀ y, |y-x| ≤ 2*ρ → |f y - f x - a*(y-x)| ≤ |a|/32 * |y-x|) {w : ℕ}
    (hs : |gp G s - x| ≤ w/G) (hJ : (w:ℝ)/G + J/G ≤ 2*ρ)
    (hC : GridGeneral.Calm f X (|a|/16) G J M s) (hb : (gp G i, gp G j) ∈ B) (his : i < s) (hsj : s < j)
    (h1 : s ≤ i + J) (h2 : j ≤ s + J)
    (hc : ∀ y ∈ Icc (gp G i) (gp G j), |g y - f y| ≤ |a|/32 * (gp G j - gp G i)) :
    j < i + M ∨ j < i + w := by
  by_contra! hne
  obtain ⟨n1, n2⟩ := hne
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha' := abs_pos.2 ha
  have c1 := (hC (s-i) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)).2
  have c2 := (hC (j-s) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)).1
  rw [show s - (s-i) = i by omega] at c1
  rw [show s + (j-s) = j by omega] at c2
  have hs' := fit_split (k := 0) hg hG h (i := i) (j := j) (by simpa using hb) his hsj
  simp only [cost_gp, zero_add, ← mul_add] at hs'
  have hs' := split_means hg ((gp_lt hG).2 his) ((gp_lt hG).2 hsj) (le_of_mul_le_mul_left hs' hn')
  have w1 : gp G s - gp G i = ((s-i:ℕ):ℝ)/G := by unfold gp; rw [Nat.cast_sub his.le]; ring
  have w2 : gp G j - gp G s = ((j-s:ℕ):ℝ)/G := by unfold gp; rw [Nat.cast_sub hsj.le]; ring
  have k1 : (1:ℝ) ≤ ((s-i:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ s-i)
  have k2 : (1:ℝ) ≤ ((j-s:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ j-s)
  have k3 : (M:ℝ) ≤ ((s-i:ℕ):ℝ) + ((j-s:ℕ):ℝ) := by exact_mod_cast (by omega : M ≤ (s-i) + (j-s))
  have k4 : (w:ℝ) ≤ ((s-i:ℕ):ℝ) + ((j-s:ℕ):ℝ) := by exact_mod_cast (by omega : w ≤ (s-i) + (j-s))
  have k5 : ((s-i:ℕ):ℝ) ≤ J := by exact_mod_cast (by omega : s-i ≤ J)
  have k6 : ((j-s:ℕ):ℝ) ≤ J := by exact_mod_cast (by omega : j-s ≤ J)
  have hlt1 := (gp_lt hG).2 his
  have hlt2 := (gp_lt hG).2 hsj
  have p1 := prim_close hf hg hlt1 fun y hy => hc y ⟨hy.1, hy.2.trans hlt2.le⟩
  have p2 := prim_close hf hg hlt2 fun y hy => hc y ⟨hlt1.le.trans hy.1, hy.2⟩
  rw [show gp G j - gp G i = (gp G j - gp G s) + (gp G s - gp G i) by ring, w1, w2,
    ← add_div, add_comm ((j-s:ℕ):ℝ)] at p1 p2
  set u := ((s-i:ℕ):ℝ)
  set v := ((j-s:ℕ):ℝ)
  have hL : 0 < (u+v)/G := by positivity
  -- the count errors
  have bnd (E E' w : ℝ) (hw : 1 ≤ w) (hw' : w ≤ u+v)
      (hE : |E| ≤ |a|/16 * (w * max w (M:ℝ)) / (G:ℝ)^2)
      (hE' : |E' - E| ≤ |a|/32 * ((u+v)/G) * (w/G)) :
      |E'/(w/G)| ≤ 3*|a|/32 * ((u+v)/G) := by
    have hw0 : 0 < w := by linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < w/G), div_le_iff₀ (by positivity)]
    have e1 : max w (M:ℝ) ≤ u+v := max_le hw' k3
    have e2 : |a|/16 * (w * max w (M:ℝ)) / (G:ℝ)^2 ≤ |a|/16 * ((u+v)/G) * (w/G) := by
      calc _ ≤ |a|/16 * (w * (u+v)) / (G:ℝ)^2 := by gcongr
        _ = _ := by field_simp
    have e3 : |E'| ≤ |E| + |E' - E| := by
      have := abs_add_le E (E' - E); rwa [add_sub_cancel] at this
    calc |E'| ≤ |a|/16 * ((u+v)/G) * (w/G) + |a|/32 * ((u+v)/G) * (w/G) := by linarith
      _ = _ := by ring
  have b1 := bnd _ (massErr g X (gp G i) (gp G s)) u k1 (by linarith) c1 (by
    rw [abs_sub_comm]; simp only [massErr, sub_sub_sub_cancel_left]; exact p1)
  have b2 := bnd _ (massErr g X (gp G s) (gp G j)) v k2 (by linarith) c2 (by
    rw [abs_sub_comm]; simp only [massErr, sub_sub_sub_cancel_left]; exact p2)
  -- the means
  have near (y : ℝ) (hy : y ∈ Icc (gp G i) (gp G j)) :
      |f y - f x - a*(y-x)| ≤ |a|/16 * ((u+v)/G) := by
    have d1 : |y - gp G s| ≤ J/G := by
      have e1 : u/G ≤ J/G := by gcongr
      have e2 : v/G ≤ J/G := by gcongr
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have d2 : |y - gp G s| ≤ (u+v)/G := by
      have e1 : 0 ≤ u/G := by positivity
      have e2 : 0 ≤ v/G := by positivity
      rw [add_div, abs_le]; constructor <;> linarith [hy.1, hy.2]
    have d3 : |y - x| ≤ |y - gp G s| + |gp G s - x| := abs_sub_le _ _ _
    have d4 : (w:ℝ)/G ≤ (u+v)/G := by gcongr
    refine (hlin y (by linarith)).trans ?_
    calc |a|/32 * |y-x| ≤ |a|/32 * (2*((u+v)/G)) := by gcongr; linarith
      _ = _ := by ring
  have m1 := mean_near hf hlt1 fun y hy => near y ⟨hy.1, hy.2.trans hlt2.le⟩
  have m2 := mean_near hf hlt2 fun y hy => near y ⟨hlt1.le.trans hy.1, hy.2⟩
  rw [w1] at m1 hs'
  rw [w2] at m2 hs'
  have q (P Q w : ℝ) (hw : 1 ≤ w) (hE : |P - Q| ≤ |a|/32 * ((u+v)/G) * (w/G)) :
      |P/(w/G) - Q/(w/G)| ≤ |a|/32 * ((u+v)/G) := by
    have hw0 : 0 < w := by linarith
    rwa [← sub_div, abs_div, abs_of_pos (by positivity : 0 < w/G), div_le_iff₀ (by positivity)]
  have q1 := q _ _ u k1 p1
  have q2 := q _ _ v k2 p2
  set A := (prim f (gp G s) - prim f (gp G i))/(u/G)
  set A' := (prim f (gp G j) - prim f (gp G s))/(v/G)
  set D := (prim g (gp G s) - prim g (gp G i))/(u/G)
  set D' := (prim g (gp G j) - prim g (gp G s))/(v/G)
  have m3 : a*((gp G s + gp G j)/2 - x) - a*((gp G i + gp G s)/2 - x) = a*((u+v)/G)/2 := by
    rw [add_div u v, ← w1, ← w2]; ring
  have m4 : |a*((u+v)/G)/2| = |a| * ((u+v)/G)/2 := by
    rw [abs_div, abs_mul, abs_of_pos hL, abs_two]
  have m5 : |a*((u+v)/G)/2| ≤ |D' - D| + 3*|a|/16 * ((u+v)/G) := by
    rw [abs_le] at m1 m2 q1 q2
    have := le_abs_self (D' - D)
    have := neg_abs_le (D' - D)
    rw [← m3, abs_le]
    constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, q1.1, q1.2, q2.1, q2.2]
  have : 0 < |a| * ((u+v)/G) := by positivity
  linarith

/-! ### Very long bins -/

theorem cont_memLp (hf : Continuous f) : MemLp f 2 unitVol := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  unfold unitVol
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact hC y (Ioc_subset_Icc_self hy)

/-- The fit to a pilot close to f has a small loss. -/
theorem pilot_loss (hf : Continuous f) (hg : Continuous g) (h : GridFit g X G B) {η : ℝ}
    (hη : 0 ≤ η) (h1 : ∀ y ∈ Icc (0:ℝ) 1, |g y - f y| ≤ η) (h2 : gridLoss f X G ≤ η^2) :
    histLoss f X B ≤ 9*η^2 := by
  have h3 := h.attain (cont_memLp hf) (cont_memLp hg)
  have h4 : sqDist g f ≤ η^2 := by
    have := intervalIntegral.integral_mono_on zero_le_one
      (((hg.sub hf).pow 2).intervalIntegrable (μ := volume) (0:ℝ) 1) intervalIntegrable_const
      fun y hy => sq_le_sq' (abs_le.1 (h1 y hy)).1 (abs_le.1 (h1 y hy)).2
    simpa [sqDist] using this
  have h5 := Real.sqrt_le_sqrt h4
  have h6 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq hη] at h5 h6
  have h7 : √(histLoss f X B) ≤ 3*η := by linarith
  rw [Real.sqrt_le_iff] at h7
  linarith [h7.2]

/-- A bin that covers [u,v] costs at least the bias of [u,v]. -/
theorem cover_hist (hf : Continuous f) (h : PartitionOn (OnGrid G) B) {l r u v : ℝ}
    (hb : (l,r) ∈ B) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) :
    SharpRisk.bias f u v ≤ histLoss f X B := by
  have h1 := h.proper _ hb
  dsimp only at h1
  refine (bias_le_sqErr (X := X) hf h.free (h1.1.trans hu) huv (hv.trans h1.2.2)
    fun y hy hK => ?_).trans (sqErr_mono hf h.free le_rfl (h1.1.trans hu) huv (hv.trans h1.2.2)
      le_rfl)
  exact (hK.sep h.free _ hb (hu.trans_lt hy.1)).not_gt (hy.2.trans_le hv)

/-- Constants for a point with slope a ≠ 0: a window in which f is almost linear, and a lower bound
for the cost of a bin that covers a fixed part of it. -/
structure Local (f : ℝ → ℝ) (x a ρ β : ℝ) : Prop where
  pos : 0 < ρ
  left : 4*ρ ≤ x
  right : 4*ρ ≤ 1 - x
  lin : ∀ y, |y-x| ≤ 2*ρ → |f y - f x - a*(y-x)| ≤ |a|/32 * |y-x|
  cost : 0 < β
  low : β ≤ SharpRisk.bias f (x-ρ/2) (x-ρ/4)
  high : β ≤ SharpRisk.bias f (x+ρ/4) (x+ρ/2)

theorem exists_local (hf : Continuous f) (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f a x)
    (ha : a ≠ 0) : ∃ ρ β, Local f x a ρ β := by
  have ha' := abs_pos.2 ha
  obtain ⟨ρ, hρ, hρ1, hρ2, hlin⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ x ∧ 4*ρ ≤ 1 - x ∧
      ∀ y, |y-x| ≤ 2*ρ → |f y - f x - a*(y-x)| ≤ |a|/32 * |y-x| := by
    have h1 := (hasDerivAt_iff_isLittleO.1 hd).def (show 0 < |a|/32 by positivity)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h3 := sub_pos.2 hx.2
    have h0 := hx.1
    refine ⟨min (δ/4) (min (x/4) ((1-x)/4)), by positivity, ?_, ?_, fun y hy => ?_⟩
    · linarith [(min_le_right (δ/4) _).trans (min_le_left (x/4) ((1-x)/4))]
    · linarith [(min_le_right (δ/4) _).trans (min_le_right (x/4) ((1-x)/4))]
    · have h4 := h2 (y := y) (by
        rw [Real.dist_eq]; linarith [min_le_left (δ/4) (min (x/4) ((1-x)/4))])
      simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (y-x) a] using h4
  have hne (u v : ℝ) (hu : |u - x| ≤ ρ/2) (hv : |v - x| ≤ ρ/2) (huv : u + ρ/4 ≤ v) :
      f u ≠ f v := by
    intro h
    have h1 := hlin u (by linarith)
    have h2 := hlin v (by linarith)
    have h3 : a*(v-u) = (f u - f x - a*(u-x)) - (f v - f x - a*(v-x)) := by rw [h]; ring
    have h4 := abs_sub (f u - f x - a*(u-x)) (f v - f x - a*(v-x))
    rw [← h3, abs_mul, abs_of_nonneg (by linarith : 0 ≤ v-u)] at h4
    nlinarith
  refine ⟨ρ, min (SharpRisk.bias f (x-ρ/2) (x-ρ/4)) (SharpRisk.bias f (x+ρ/4) (x+ρ/2)), hρ, hρ1,
    hρ2, hlin, ?_, min_le_left _ _, min_le_right _ _⟩
  refine lt_min (bias_pos hf (by linarith) (hne _ _ ?_ ?_ (by linarith)))
    (bias_pos hf (by linarith) (hne _ _ ?_ ?_ (by linarith))) <;>
  · rw [abs_le]; constructor <;> linarith

/-- A bin around a site near x does not reach further than ρ if the loss is below β. -/
theorem no_far (hf : Continuous f) (hG : 0 < G) (h : PartitionOn (OnGrid G) B) {ρ β : ℝ}
    (hL : Local f x a ρ β) (hs : |gp G s - x| ≤ ρ/4) (hb : (gp G i, gp G j) ∈ B) (his : i < s)
    (hsj : s < j) (hl : histLoss f X B < β) : s ≤ i + ⌊ρ * G⌋₊ ∧ j ≤ s + ⌊ρ * G⌋₊ := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hρ := hL.pos
  have hJ' : ρ * G < ⌊ρ * G⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [abs_le] at hs
  have h1 := (gp_lt hG).2 his
  have h2 := (gp_lt hG).2 hsj
  constructor <;> by_contra hne
  · have h4 : gp G i + ρ ≤ gp G s := by
      unfold gp
      have : (i:ℝ) + ⌊ρ * G⌋₊ + 1 ≤ s := by exact_mod_cast (by omega : i + ⌊ρ * G⌋₊ + 1 ≤ s)
      rw [← sub_nonneg, show (s:ℝ)/G - (i/G + ρ) = (s - i - ρ*G)/G by field_simp; ring]
      exact div_nonneg (by linarith) hG'.le
    have := cover_hist (X := X) hf h hb (u := x-ρ/2) (v := x-ρ/4) (by linarith) (by linarith)
      (by linarith)
    linarith [hL.low]
  · have h4 : gp G s + ρ ≤ gp G j := by
      unfold gp
      have : (s:ℝ) + ⌊ρ * G⌋₊ + 1 ≤ j := by exact_mod_cast (by omega : s + ⌊ρ * G⌋₊ + 1 ≤ j)
      rw [← sub_nonneg, show (j:ℝ)/G - (s/G + ρ) = (j - s - ρ*G)/G by field_simp; ring]
      exact div_nonneg (by linarith) hG'.le
    have := cover_hist (X := X) hf h hb (u := x+ρ/4) (v := x+ρ/2) (by linarith) (by linarith)
      (by linarith)
    linarith [hL.high]

end OracleCount.GridPilot

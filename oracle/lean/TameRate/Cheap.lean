import TameRate.Cells
import TameRisk.Pieces.Cheap

/-! # An interval on which the rate is integrable

Let f² and its derivative be monotone on (u,v), and let (f|f'|)^(2/3) be integrable there. Then bins of [u,v] exist with
costs of order n^(1/3) (`cheap_costs`). This is `square_costs` for the density f on [u,v], rescaled to [0,1]. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk SquareRisk SquareRisk.Block TameRisk Fixed

variable {f g : ℝ → ℝ} {n : ℕ} {u v w l r c m q : ℝ} {C : Bins}

/-- The bins of `square_costs` for a density with f⁴ integrable. -/
theorem quad_costs (hf : QDens f) (hA : NoGather (SquareRisk.sq f)) :
    ∃ D, ∀ᶠ n : ℕ in atTop, Costs (cut f) n 0 1 ((n:ℝ)^(1/3:ℝ)*D) := by
  obtain ⟨hS, hz⟩ := squareSlope f hf hA
  have e1 : RoughRisk.slope (cut f) =ᵐ[unitVol] RoughRisk.slope f :=
    ae_Ioo.mono fun x hx => cut_slope hx
  have e2 : roughRate (cut f) =ᵐ[unitVol] roughRate f := by
    filter_upwards [e1, cut_ae (f := f)] with x h1 h2
    simp only [roughRate, h1, h2]
  have e4 : SquareRisk.sq (cut f) = cut (SquareRisk.sq f) := by
    funext x
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [SquareRisk.sq, cut, hx]
  have hA' : NoGather (SquareRisk.sq (cut f)) := fun δ hδ => by
    obtain ⟨η, h1, h2⟩ := hA δ hδ
    refine ⟨η, h1, fun S hS hl => le_of_eq_of_le ?_ (h2 S hS hl)⟩
    refine Finset.sum_congr rfl fun I hI => ?_
    obtain ⟨a, b, c⟩ := hS.sub I hI
    rw [e4, cut_bias a b.le c]
  have hd' : ∀ᵐ x ∂unitVol, 0 < cut f x → SlopeAt (cut f) x (RoughRisk.slope (cut f) x) := by
    filter_upwards [ae_Ioo, hS.at_pos] with x hx h1 h2
    rw [cut_slope hx, cut_slopeAt hx]
    exact h1 (by rwa [cut_eq ⟨hx.1, hx.2.le⟩] at h2)
  have hz' : ∀ᵐ x ∂unitVol, cut f x = 0 → SlopeAt (SquareRisk.sq (cut f)) x 0 := by
    filter_upwards [ae_Ioo, hz] with x hx h1 h2
    rw [e4, cut_slopeAt hx]
    exact h1 (by rwa [cut_eq ⟨hx.1, hx.2.le⟩] at h2)
  exact ⟨_, square_costs hf.cut hA' hd' (hS.meas.congr e1.symm) (hS.int.congr e2.symm) hz' one_pos⟩

/-! ### Scaling -/

/-- The image of the bins under x ↦ u + w x. -/
def stretch (u w : ℝ) (C : Bins) : Bins := C.image fun I => (u+w*I.1, u+w*I.2)

theorem stretch_inj (hw : 0 < w) : Function.Injective fun I : ℝ × ℝ => (u+w*I.1, u+w*I.2) := fun I J h => by
  simp only [Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hw.ne', or_false] at h
  exact Prod.ext h.1 h.2

theorem stretch_patch (hw : 0 < w) (h : Patch (fun _ => True) 0 1 C) :
    Patch (fun _ => True) u (u+w) (stretch u w C) where
  proper e he := by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, b, c⟩ := h.proper I hI
    refine ⟨by simp only; nlinarith, by simp only; nlinarith, by simp only; nlinarith⟩
  knots _ _ := ⟨trivial, trivial⟩
  sep e he e' he' := by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp he'
    rcases h.sep I hI J hJ with h1 | h1 | h1
    · exact Or.inl (by rw [h1])
    · exact Or.inr (Or.inl (by simp only; gcongr))
    · exact Or.inr (Or.inr (by simp only; gcongr))
  covers t ht := by
    have ht0 : (t-u)/w ∈ Ico (0:ℝ) 1 := ⟨div_nonneg (by linarith [ht.1]) hw.le, by
      rw [div_lt_one hw]; linarith [ht.2]⟩
    obtain ⟨I, hI, h1⟩ := h.covers _ ht0
    refine ⟨_, Finset.mem_image_of_mem _ hI, ?_, ?_⟩
    · have := (le_div_iff₀ hw).mp h1.1; simp only; linarith
    · have := (div_lt_iff₀ hw).mp h1.2; simp only; linarith

/-- The bins of g on [0,1] give bins of f on [u,u+w], if f = m g on it. -/
theorem stretch_costs (hw : 0 < w) (hm : 0 ≤ m) (hi : ∀ a b, IntervalIntegrable f volume a b)
    (hj : ∀ a b, IntervalIntegrable g volume a b) (hg : ∀ x, 0 ≤ g x) (e : ∀ x ∈ Ioc (0:ℝ) 1, f (u+w*x) = m * g x)
    (_ : 0 ≤ c) (h : Costs g n 0 1 c) : Costs f n u (u+w) ((w*m^2+m)*c) := by
  obtain ⟨C, h1, h2⟩ := h
  refine ⟨stretch u w C, stretch_patch hw h1, ?_⟩
  rw [stretch, Finset.sum_image fun I _ J _ h => stretch_inj hw h]
  have h3 : ∑ I ∈ C, cost f n (u+w*I.1) (u+w*I.2) ≤ (w*m^2+m) * ∑ I ∈ C, cost g n I.1 I.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI => ?_
    obtain ⟨a, b, d⟩ := h1.proper I hI
    have hb := sub_pos.mpr b
    have e' (x) (hx : x ∈ uIoc I.1 I.2) : f (u+w*x) = m * g x := by
      rw [uIoc_of_le b.le] at hx
      exact e x ⟨a.trans_lt hx.1, hx.2.trans d⟩
    have e1 : prim f (u+w*I.2) - prim f (u+w*I.1) = w*m*(prim g I.2 - prim g I.1) := by
      have s1 : prim f (u+w*I.2) - prim f (u+w*I.1) = ∫ x in (u+w*I.1)..(u+w*I.2), f x :=
        intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
      have s2 : prim g I.2 - prim g I.1 = ∫ x in I.1..I.2, g x :=
        intervalIntegral.integral_interval_sub_left (hj _ _) (hj _ _)
      have s3 := intervalIntegral.integral_comp_add_mul (a := I.1) (b := I.2) f hw.ne' u
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ e'), intervalIntegral.integral_const_mul, ← s2, ← s1,
        smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hw.ne'] at s3
      rw [← s3]; ring
    have e2 : (prim f (u+w*I.2) - prim f (u+w*I.1))/(u+w*I.2-(u+w*I.1)) = m*((prim g I.2 - prim g I.1)/(I.2-I.1)) := by
      rw [e1, show u+w*I.2-(u+w*I.1) = w*(I.2-I.1) by ring]; field_simp
    have e3 : bias f (u+w*I.1) (u+w*I.2) = w*m^2*bias g I.1 I.2 := by
      unfold bias
      rw [e2]
      set d := (prim g I.2 - prim g I.1)/(I.2-I.1)
      have s3 := intervalIntegral.integral_comp_add_mul (a := I.1) (b := I.2) (fun x => (f x - m*d)^2) hw.ne' u
      rw [intervalIntegral.integral_congr_ae (g := fun x => m^2*(g x - d)^2)
        (ae_of_all _ fun x hx => by rw [e' x hx]; ring), intervalIntegral.integral_const_mul, smul_eq_mul,
        eq_inv_mul_iff_mul_eq₀ hw.ne'] at s3
      rw [← s3]; ring
    have e4 : height f (u+w*I.1) (u+w*I.2) = m*height g I.1 I.2 := e2
    have p1 : 0 ≤ bias g I.1 I.2 := SharpRisk.bias_nonneg b.le
    have p2 : 0 ≤ height g I.1 I.2 := by
      rw [SquareRisk.Block.height, show prim g I.2 - prim g I.1 = ∫ x in I.1..I.2, g x from
        intervalIntegral.integral_interval_sub_left (hj _ _) (hj _ _)]
      exact div_nonneg (intervalIntegral.integral_nonneg_of_forall b.le hg) hb.le
    rw [cost, cost, e3, e4]
    have p3 : 0 ≤ m*(n*bias g I.1 I.2) := by positivity
    have p4 : 0 ≤ w*m^2*height g I.1 I.2 := by positivity
    nlinarith
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem deriv_stretch (F : ℝ → ℝ) (c u w x : ℝ) :
    deriv (fun x => c * F (u+w*x)) x = c*(w*deriv F (u+w*x)) := by
  rw [deriv_const_mul_field]
  have h := deriv_comp_mul_left w (fun y => F (u+y)) x
  rw [h, deriv_comp_const_add, smul_eq_mul]

theorem stretch_int {F : ℝ → ℝ} (hw : w ≠ 0) (h : IntervalIntegrable F volume u (u+w)) :
    IntervalIntegrable (fun x => F (u+w*x)) volume 0 1 := by
  have h1 := (h.comp_add_left u).comp_mul_left (c := w)
  simpa [hw] using h1

/-- A mono function stays so after a stretch and a nonnegative factor. -/
theorem mono_stretch {F : ℝ → ℝ} (hc : 0 ≤ c) (hw : 0 < w) (h : Mono F (Ioo u (u+w))) :
    Mono (fun x => c * F (u+w*x)) (Ioo 0 1) := by
  have hm {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : u+w*x ∈ Ioo u (u+w) := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  exact h.imp (fun h x hx y hy hxy => mul_le_mul_of_nonneg_left (h (hm hx) (hm hy) (by gcongr)) hc)
    fun h x hx y hy hxy => mul_le_mul_of_nonneg_left (h (hm hx) (hm hy) (by gcongr)) hc

/-- **Bins at the cost n^(1/3).** -/
theorem cheap_costs (h : Lower.SDens f) (hw : 0 < w) (hd : DifferentiableOn ℝ f (Ioo u (u+w)))
    (hm : Mono (SquareRisk.sq f) (Ioo u (u+w))) (hm' : Mono (deriv (SquareRisk.sq f)) (Ioo u (u+w)))
    (hr : IntervalIntegrable (TameRisk.rate f) volume u (u+w)) :
    ∃ D, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, Costs f n u (u+w) ((n:ℝ)^(1/3:ℝ)*D) := by
  have hlt : u < u+w := by linarith
  have hS (a b : ℝ) : IntervalIntegrable (fun t => f t ^ 2) volume a b := by simpa using h.sq_int 0 a b
  set P := ∫ x in u..(u+w), f x with hP
  have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg_of_forall hlt.le h.nonneg
  rcases hP0.eq_or_lt with h0 | h0
  · refine ⟨0, le_rfl, Eventually.of_forall fun n => (bin_cost hlt).mono ?_⟩
    have h1 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hlt.le (ae_of_all _ h.nonneg)
      (h.int _ _)).mp h0.symm
    have h2 : ∫ x in u..(u+w), (f x - 0)^2 = 0 := by
      rw [intervalIntegral.integral_of_le hlt.le]
      exact integral_eq_zero_of_ae (h1.mono fun x hx => by simp [hx])
    have h3 := h.bias_le hlt 0
    have h4 : height f u (u+w) = 0 := by rw [SquareRisk.Block.height, h.prim_sub, ← hP, ← h0, zero_div]
    rw [h4, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (h3.trans_eq h2)
  set m := P/w with hm0
  have hmp : 0 < m := by positivity
  let g (x : ℝ) : ℝ := m⁻¹ * f (u+w*x)
  have hgm : Measurable g := (h.meas.comp (measurable_const.add (measurable_id.const_mul w))).const_mul _
  have hg0 (x) : 0 ≤ g x := mul_nonneg (by positivity) (h.nonneg _)
  have hq (x) : SquareRisk.sq g x = m⁻¹^2 * SquareRisk.sq f (u+w*x) := by simp only [SquareRisk.sq, g]; ring
  have hq' : SquareRisk.sq g = fun x => m⁻¹^2 * SquareRisk.sq f (u+w*x) := funext hq
  have hin {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : u+w*x ∈ Ioo u (u+w) :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hL : L2Dens g := by
    refine ⟨hgm, hg0, (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 ?_, ?_⟩
    · have := ((stretch_int hw.ne' (hS u (u+w))).const_mul (m⁻¹^2))
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this).congr
        (ae_of_all _ fun x => (hq x).symm)
    · change ∫ x in (0:ℝ)..1, m⁻¹ * f (u+w*x) = 1
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul f hw.ne', smul_eq_mul,
        mul_zero, add_zero, mul_one, ← hP, hm0]
      field_simp
  have hPi : Pieces g := by
    refine ⟨∅, fun a b ha hab hb _ => ?_⟩
    have hs : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha hb
    have m1 : Mono (SquareRisk.sq g) (Ioo 0 1) := by rw [hq']; exact mono_stretch (by positivity) hw hm
    have m2 : Mono (deriv (SquareRisk.sq g)) (Ioo 0 1) := by
      have e : deriv (SquareRisk.sq g) = fun x => (m⁻¹^2*w) * deriv (SquareRisk.sq f) (u+w*x) := by
        funext x; rw [hq', deriv_stretch, mul_assoc]
      rw [e]; exact mono_stretch (by positivity) hw hm'
    refine ⟨fun x hx => ?_, m1.imp (·.mono hs) (·.mono hs), m2.imp (·.mono hs) (·.mono hs)⟩
    have h1 : DifferentiableAt ℝ f (u+w*x) := (hd _ (hin (hs hx))).differentiableAt (isOpen_Ioo.mem_nhds (hin (hs hx)))
    exact ((h1.comp x ((differentiableAt_id.const_mul w).const_add u)).const_mul _).differentiableWithinAt
  have hR : Integrable (TameRisk.rate g) unitVol := by
    have h1 := (stretch_int hw.ne' hr).const_mul ((m⁻¹^2*w)^(2/3:ℝ))
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1).congr (ae_of_all _ fun x => ?_)
    have e : g x * |deriv g x| = (m⁻¹^2*w)*(f (u+w*x)*|deriv f (u+w*x)|) := by
      have : deriv g x = m⁻¹*(w*deriv f (u+w*x)) := deriv_stretch f _ _ _ _
      rw [this, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hmp), abs_of_pos hw]; simp only [g]; ring
    simp only [TameRisk.rate]
    rw [e, Real.mul_rpow (by positivity) (mul_nonneg (h.nonneg _) (abs_nonneg _))]
  obtain ⟨hQ, hN⟩ := piecesCheap g hL hPi hR
  obtain ⟨D, hD⟩ := quad_costs hQ hN
  refine ⟨(w*m^2+m)*max D 0, by positivity, hD.mono fun n hn => ?_⟩
  refine (stretch_costs (g := cut g) (c := (n:ℝ)^(1/3:ℝ)*max D 0) hw hmp.le h.int (fun a b => ?_)
    (fun x => indicator_nonneg (fun x _ => hg0 x) x) (fun x hx => ?_) (by positivity)
    (hn.mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))).mono (le_of_eq (by ring))
  · exact hQ.cut.int a b
  · rw [cut_eq hx]; simp only [g]; field_simp

end OracleCount.TameRate

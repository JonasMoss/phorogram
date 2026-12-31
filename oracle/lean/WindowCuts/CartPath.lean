import WindowCuts.PathStep
import WindowCuts.Meas

/-! # One node of the data tree against one node of the middle tree -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path)

variable {ε l s r a c t D : ℝ} {j : ℝ} {W : Path}

/-- The lengths of the two bins differ little. -/
theorem Near.cubes (H : Near ε s r (4*ε*l) a c) (hr : r ≤ l) :
    |(c-a)^3-r^3| ≤ 32*ε*(1+l)^3 ∧ (c-a)^3 ≤ 2*r^3 ∧ 0 < (c-a)^3 := by
  have L := H.len
  have L1 := abs_le.mp L.1
  have r0 := H.r0
  have b0 := H.b0
  have br := H.br
  have Lp : 0 < c-a := sub_pos.mpr H.lt
  set L' := c-a
  have l0 : 0 < l := r0.trans_le hr
  have e0 := H.ε0
  have h1 : L'^2+L'*r+r^2 ≤ 4*r^2 := by nlinarith
  refine ⟨?_, ?_, by positivity⟩
  · have e : L'^3-r^3 = (L'-r)*(L'^2+L'*r+r^2) := by ring
    rw [e, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ L'^2+L'*r+r^2)]
    calc _ ≤ 2*(4*ε*l)*(4*r^2) := mul_le_mul L.1 h1 (by nlinarith) (by positivity)
      _ = 32*ε*(l*r^2) := by ring
      _ ≤ 32*ε*((1+l)*(1+l)^2) := by gcongr <;> linarith
      _ = _ := by ring
  · have : L' ≤ 33/32*r := by linarith
    calc L'^3 ≤ (33/32*r)^3 := by gcongr
      _ = (33/32)^3*r^3 := by ring
      _ ≤ _ := by gcongr; norm_num

theorem Near.sizes (H : Near ε s r (4*ε*l) a c) (h0 : 0 < ε) (hr : r ≤ l) (W : Path) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ρ^2 ≤ r^3) : Sizes ε l r (move ε s r (4*ε*l) W) ρ (√((c-a)^3)/4) (scl r (4*ε*l) a c) := by
  have C := H.cubes hr
  have r0 := H.r0
  refine ⟨h0, r0.trans_le hr, r0, hr, (H.node W).A0, hρ, h1, by positivity, ?_, H.scl_mem.trans_eq (by ring)⟩
  rw [div_pow, Real.sq_sqrt C.2.2.le]
  have : 0 < r^3 := by positivity
  linarith [C.2.1]

/-- The data tree's choice for the redrawn path, and the noise there. -/
def pick (ε s r b a c : ℝ) (W : Path) (z : ℝ) : ℝ := dataFrac ε (redraw s r b (W, z)) a c

theorem redraw_line (s r b : ℝ) (W : Path) : Measurable fun z => redraw s r b (W, z) :=
  redraw_meas.comp (measurable_const.prodMk measurable_id)

theorem Near.pick_noise {b : ℝ} (H : Near ε s r b a c) (W : Path) (z : ℝ) : noi (redraw s r b (W, z)) a c (pick ε s r b a c W z) =
    kap (pick ε s r b a c W z)*(scl r b a c*z + off s r b a c W (pick ε s r b a c W z)) :=
  H.noise z (data_spec (redraw s r b (W, z)).continuous H.lt H.ε0 (by linarith [H.ε1])).1

theorem Near.pick_meas {b : ℝ} (H : Near ε s r b a c) (W : Path) :
    Measurable fun z => noi (redraw s r b (W, z)) a c (pick ε s r b a c W z) :=
  noi_meas (redraw_line s r b W) measurable_const measurable_const
    (data_meas H.ε0 (by linarith [H.ε1]) (redraw_line s r b W) measurable_const measurable_const fun _ => H.lt)

/-- The level of the cap. -/
def cap (D B t : ℝ) : ℝ := √(max (min D B - t) 0)

/-- What the best place gains over the worst when noise and signal agree. -/
def won (ε s r b a c D t j : ℝ) (W : Path) : ℝ :=
  ∫ z, gain (scl r b a c) (√((c-a)^3)/4) (move ε s r b W) (sInf (off s r b a c W '' win ε)) (cap D ((c-a)^3/12) t)
    (off s r b a c W j) z ∂nor

theorem cap_le (H : Near ε s r (4*ε*l) a c) (hr : r ≤ l) (ht : 0 ≤ t) : cap D ((c-a)^3/12) t^2 ≤ r^3 := by
  have C := H.cubes hr
  have : 0 < r^3 := by have := H.r0; positivity
  rw [cap, Real.sq_sqrt (le_max_right _ _)]
  refine max_le ?_ this.le
  linarith [min_le_right D ((c-a)^3/12), C.2.1]

theorem capStep_mean {B : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D) (hB : 0 ≤ B) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ z, capStep D B t (f z) ∂nor = min (min D B) t + ∫ z, min (cap D B t^2) (f z^2) ∂nor := by
  have : ∀ z, capStep D B t (f z) = min (min D B) t + min (cap D B t^2) (f z^2) :=
    fun z => capStep_eq ht (le_min hD hB) (f z)
  simp only [this]
  rw [integral_add (integrable_const _) (cap_meas hf), integral_const, probReal_univ, one_smul]

theorem big_ge (hl : 0 < l) {ε r A : ℝ} (h0 : 0 ≤ ε) (hr : 0 ≤ r) : 90000*(1+l)^12*small ε r A + 32*ε*(1+l)^3 ≤ big l*small ε r A := by
  have l1 : 1 ≤ 1+l := by linarith
  have h3 := mono_pow l1 (i := 3) (by norm_num)
  have e : ε ≤ small ε r A := by unfold small; have : 0 ≤ r*A^2 := by positivity
                                 have : 0 ≤ ε*A^2 := by positivity
                                 linarith
  have s0 : 0 ≤ small ε r A := h0.trans e
  have : 32*ε*(1+l)^3 ≤ 32*small ε r A*(1+l)^12 := by gcongr
  have : 0 ≤ (1+l)^12*small ε r A := by positivity
  unfold big; linarith

/-- **One node of the data tree is nearly as costly as one node of the middle tree, plus the gain.** -/
theorem cart_path (H : Near ε s r (4*ε*l) a c) (h0 : 0 < ε) (hr : r ≤ l) (ht : 0 ≤ t) (hD : 0 ≤ D) (hj : j ∈ win ε) (W : Path) :
    ∫ z, capStep D (r^3/12) t z ∂nor + won ε s r (4*ε*l) a c D t j W ≤
      ∫ z, capStep D ((c-a)^3/12) t (noi (redraw s r (4*ε*l) (W, z)) a c (pick ε s r (4*ε*l) a c W z)) ∂nor +
        big l*small ε r (move ε s r (4*ε*l) W) := by
  have C := H.cubes hr
  have r0 := H.r0
  have l0 := r0.trans_le hr
  have r3 : 0 ≤ r^3/12 := by positivity
  have L3 : 0 ≤ (c-a)^3/12 := by have := C.2.2; positivity
  have S := H.sizes (ρ := cap D ((c-a)^3/12) t) h0 hr W (Real.sqrt_nonneg _) (cap_le (D := D) H hr ht)
  have mp := H.pick_meas W
  have N := H.node W
  have sp (z : ℝ) := data_spec (redraw s r (4*ε*l) (W, z)).continuous H.lt H.ε0 (by linarith [H.ε1])
  have low := N.mean_low (ρ := cap D ((c-a)^3/12) t) (s := pick ε s r (4*ε*l) a c W) (Real.sqrt_nonneg _) hj
    (fun z => (sp z).1) (fun z p hp => by
      have := (sp z).2 p hp
      rw [H.noise z hp, H.noise z (sp z).1, H.bias hp, H.bias (sp z).1] at this
      exact this) (by simpa only [H.pick_noise] using mp)
  simp only [← H.pick_noise] at low
  have e1 := S.cart_low
  have lip : ∫ z, capStep D (r^3/12) t z ∂nor ≤ ∫ z, capStep D ((c-a)^3/12) t z ∂nor + 32*ε*(1+l)^3 := by
    have := integral_mono (capStep_int measurable_id hD r3 ht)
      ((capStep_int (f := fun z => z) measurable_id hD L3 ht).add (integrable_const (|r^3/12-(c-a)^3/12|)))
      fun z => capStep_lip z
    have e := integral_add (capStep_int (f := fun z => z) measurable_id hD L3 ht) (integrable_const (μ := nor) (|r^3/12-(c-a)^3/12|))
    simp only [Pi.add_apply, id] at this e
    rw [e, integral_const, probReal_univ, one_smul] at this
    have : |r^3/12-(c-a)^3/12| ≤ 32*ε*(1+l)^3 := by
      rw [show r^3/12-(c-a)^3/12 = -(((c-a)^3-r^3)/12) by ring, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 12)]
      have := abs_nonneg ((c-a)^3-r^3); linarith [C.1]
    linarith
  have m1 := capStep_mean ht hD L3 (f := fun z => z) measurable_id
  beta_reduce at m1
  have m2 := capStep_mean ht hD L3 mp
  have bg := big_ge l0 (A := move ε s r (4*ε*l) W) h0.le r0.le
  have p0 : 0 ≤ (1+l)^12*small ε r (move ε s r (4*ε*l) W) := by unfold small; positivity
  rw [m2]
  rw [m1] at lip
  unfold won
  linarith

/-- The other direction, of first order. -/
theorem cart_path_up (H : Near ε s r (4*ε*l) a c) (h0 : 0 < ε) (hr : r ≤ l) (ht : 0 ≤ t) (hD : 0 ≤ D) (W : Path) :
    ∫ z, capStep D ((c-a)^3/12) t (noi (redraw s r (4*ε*l) (W, z)) a c (pick ε s r (4*ε*l) a c W z)) ∂nor ≤
      ∫ z, capStep D (r^3/12) t z ∂nor +
        big l*(small ε r (move ε s r (4*ε*l) W) + rough ε r (move ε s r (4*ε*l) W)) := by
  have C := H.cubes hr
  have r0 := H.r0
  have l0 := r0.trans_le hr
  have r3 : 0 ≤ r^3/12 := by positivity
  have L3 : 0 ≤ (c-a)^3/12 := by have := C.2.2; positivity
  have S := H.sizes (ρ := cap D ((c-a)^3/12) t) h0 hr W (Real.sqrt_nonneg _) (cap_le (D := D) H hr ht)
  have mp := H.pick_meas W
  have N := H.node W
  have sp (z : ℝ) := data_spec (redraw s r (4*ε*l) (W, z)).continuous H.lt H.ε0 (by linarith [H.ε1])
  have up := N.mean_up (ρ := cap D ((c-a)^3/12) t) (s := pick ε s r (4*ε*l) a c W) (Real.sqrt_nonneg _)
    (fun z => (sp z).1) (by simpa only [H.pick_noise] using mp)
  simp only [← H.pick_noise] at up
  have e1 := S.cart_up (by linarith [H.ε1])
  have lip : ∫ z, capStep D ((c-a)^3/12) t z ∂nor ≤ ∫ z, capStep D (r^3/12) t z ∂nor + 32*ε*(1+l)^3 := by
    have := integral_mono (capStep_int measurable_id hD L3 ht)
      ((capStep_int (f := fun z => z) measurable_id hD r3 ht).add (integrable_const (|(c-a)^3/12-r^3/12|)))
      fun z => capStep_lip z
    have e := integral_add (capStep_int (f := fun z => z) measurable_id hD r3 ht) (integrable_const (μ := nor) (|(c-a)^3/12-r^3/12|))
    simp only [Pi.add_apply, id] at this e
    rw [e, integral_const, probReal_univ, one_smul] at this
    have : |(c-a)^3/12-r^3/12| ≤ 32*ε*(1+l)^3 := by
      rw [show (c-a)^3/12-r^3/12 = ((c-a)^3-r^3)/12 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 12)]
      have := abs_nonneg ((c-a)^3-r^3); linarith [C.1]
    linarith
  have m1 := capStep_mean ht hD L3 (f := fun z => z) measurable_id
  beta_reduce at m1
  have m2 := capStep_mean ht hD L3 mp
  have bg := big_ge l0 (A := move ε s r (4*ε*l) W) h0.le r0.le
  have p0 : 0 ≤ (1+l)^12*small ε r (move ε s r (4*ε*l) W) := by unfold small; positivity
  have p1 : 0 ≤ (1+l)^12*rough ε r (move ε s r (4*ε*l) W) := by unfold rough; positivity
  have be : big l*rough ε r (move ε s r (4*ε*l) W) = 100000*((1+l)^12*rough ε r (move ε s r (4*ε*l) W)) := by unfold big; ring
  rw [m2]
  rw [m1] at lip
  rw [mul_add, be]
  linarith

end OracleCount.RandomCuts.WindowCuts

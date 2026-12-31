import WindowCuts.CartPath

/-! # One node of the greedy tree against one node of the middle tree -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path)

variable {ε l s r a c t : ℝ} {j : ℝ} {W : Path}

/-- The greedy choice for the redrawn path. -/
def best (ε s r b a c : ℝ) (W : Path) (z : ℝ) : ℝ := knownFrac ε (redraw s r b (W, z)) a c

theorem Near.best_noise {b : ℝ} (H : Near ε s r b a c) (W : Path) (z : ℝ) : noi (redraw s r b (W, z)) a c (best ε s r b a c W z) =
    kap (best ε s r b a c W z)*(scl r b a c*z + off s r b a c W (best ε s r b a c W z)) :=
  H.noise z (known_spec (redraw s r b (W, z)).continuous H.lt H.ε0 (by linarith [H.ε1])).1

theorem Near.best_meas {b : ℝ} (H : Near ε s r b a c) (W : Path) : Measurable fun z => best ε s r b a c W z :=
  known_meas H.ε0 (by linarith [H.ε1]) (redraw_line s r b W) measurable_const measurable_const fun _ => H.lt

/-- What the better of the middle and the cut at j saves. -/
def spared (ε s r b a c j : ℝ) (W : Path) : ℝ :=
  ∫ z, save (scl r b a c) (√((c-a)^3)/4) (4*ε) (off s r b a c W (1/2)) (off s r b a c W j) (kap j) z ∂nor

/-- The cost of the greedy cut for the redrawn path. -/
def greedyStep (ε s r b a c t : ℝ) (W : Path) (z : ℝ) : ℝ :=
  stepCost (half (c-a) (best ε s r b a c W z)) ((c-a)^3/12) t (noi (redraw s r b (W, z)) a c (best ε s r b a c W z))

/-- The cost of the middle cut for the two lengths. -/
theorem middle_len (H : Near ε s r (4*ε*l) a c) (h0 : 0 < ε) (hr : r ≤ l) (ht : 0 ≤ t) (ht1 : t ≤ r^3/48) :
    |∫ z, stepCost (√((c-a)^3)/4) ((c-a)^3/12) t z ∂nor - ∫ z, stepCost (√(r^3)/4) (r^3/12) t z ∂nor| ≤ 30000*(1+l)^12*ε := by
  have C := H.cubes hr
  have r0 := H.r0
  have L := H.len
  have L1 := abs_le.mp L.1
  have b0 := H.b0
  have br := H.br
  have Lp : 0 < c-a := sub_pos.mpr H.lt
  have l0 := r0.trans_le hr
  have r3 : 0 < r^3 := by positivity
  have l1 : 1 ≤ 1+l := by linarith
  set h := √((c-a)^3)/4
  set k := √(r^3)/4
  have k0 : 0 < k := by simp only [k]; positivity
  have hh0 : 0 ≤ h := by simp only [h]; positivity
  have h2 : h^2 = (c-a)^3/16 := by simp only [h]; rw [div_pow, Real.sq_sqrt C.2.2.le]; norm_num
  have k2 : k^2 = r^3/16 := by simp only [k]; rw [div_pow, Real.sq_sqrt r3.le]; norm_num
  set m := h/k
  have m0 : 0 ≤ m := by positivity
  have mk : m*k = h := div_mul_cancel₀ _ k0.ne'
  have m2 : m^2*r^3 = (c-a)^3 := by
    have : m^2*k^2 = h^2 := by rw [← mk]; ring
    rw [k2, h2] at this; linarith
  have m3 : |m-1| ≤ |m^2-1| := by
    rw [show m^2-1 = (m-1)*(m+1) by ring, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have m4 : |m^2-1| * r^3 = |(c-a)^3-r^3| := by
    rw [← abs_of_pos r3, ← abs_mul, abs_of_pos r3]; congr 1; rw [sub_mul, m2, one_mul]
  have cube : |(c-a)^3-r^3| ≤ 32*ε*l*r^2 := by
    have h1 : (c-a)^2+(c-a)*r+r^2 ≤ 4*r^2 := by nlinarith
    have e : (c-a)^3-r^3 = (c-a-r)*((c-a)^2+(c-a)*r+r^2) := by ring
    rw [e, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ (c-a)^2+(c-a)*r+r^2)]
    calc _ ≤ 2*(4*ε*l)*(4*r^2) := mul_le_mul L.1 h1 (by nlinarith) (by positivity)
      _ = _ := by ring
  have m5 : |m-1| * r ≤ 32*ε*l := by
    have : |m-1| * r^3 ≤ 32*ε*l*r^2 := (mul_le_mul_of_nonneg_right m3 r3.le).trans (m4.trans_le cube)
    have e : |m-1| * r^3 = |m-1| * r*r^2 := by ring
    rw [e] at this
    exact le_of_mul_le_mul_right this (by positivity)
  have m6 : |m-1| ≤ 1/2 := by
    refine le_of_mul_le_mul_right (m5.trans ?_) r0
    linarith
  -- compare through the scaled variable
  have D0 : t+h^2 ≤ (c-a)^3/12 + 2*r^3 := by rw [h2]; linarith
  have B0 : 0 ≤ (c-a)^3/12 := by have := C.2.2; positivity
  have hs2 : h^2 ≤ r^3 := by rw [h2]; linarith [C.2.1]
  have i1 := step_int (f := fun z => m*z+0) (g := fun _ => h) (by fun_prop) measurable_const ht B0 D0 fun _ => ⟨hh0, le_rfl⟩
  have i2 := step_int (f := fun z => z) (g := fun _ => h) measurable_id measurable_const ht B0 D0 fun _ => ⟨hh0, le_rfl⟩
  have i3 := step_int (f := fun z => z) (g := fun _ => k) (B := r^3/12) (D := 0) measurable_id measurable_const ht (by positivity)
    (by rw [k2]; linarith) fun _ => ⟨k0.le, le_rfl⟩
  have ev := even_shift (G := fun y => (c-a)^3/12 - stepCost h ((c-a)^3/12) t y) (ρ := h) (M := 2*r^3) (α := 0) (m := m)
    (measurable_const.sub (step_meas measurable_id measurable_const _ t))
    (fun y => by simp only [stepCost, neg_sq]) hh0
    (fun y => by
      unfold stepCost
      split_ifs with hy
      · have := sq_nonneg y
        rw [abs_le]; constructor <;> linarith [C.2.1]
      · rw [sub_self, abs_zero]; positivity)
    (fun y hy => by
      have : ¬ y^2 < h^2 := by rw [sq_lt_sq, abs_of_nonneg hh0]; exact not_lt.mpr hy.le
      simp only [stepCost, ite_eq_right this, sub_self]) m6
  rw [integral_sub (integrable_const _) i1, integral_sub (integrable_const _) i2] at ev
  have S : Sizes ε l r 0 h h m := ⟨h0, l0, r0, hr, le_rfl, hh0, hs2, hh0, hs2, by
    rw [le_div_iff₀ r0]; refine m5.trans ?_; have : 0 < ε*l := by positivity
    linarith⟩
  have q3 : r^3 ≤ (1+l)^4 := calc
    r^3 ≤ (1+l)^3 := by gcongr; linarith
    _ ≤ _ := pow_le_pow_right₀ l1 (by norm_num)
  have se := S.even (M := 2*r^3) (by positivity) (by linarith) hh0
  have pt (z : ℝ) : ‖stepCost h ((c-a)^3/12) t (m*z+0) - stepCost k (r^3/12) t z‖ ≤ 32*ε*(1+l)^3 := by
    have iff : (m*z+0)^2 < h^2 ↔ z^2 < k^2 := by
      rw [← mk, add_zero, mul_pow, mul_pow]
      have : 0 < m^2 := by
        have : 0 < m := div_pos (by simp only [h]; have := C.2.2; positivity) k0
        positivity
      exact mul_lt_mul_iff_right₀ this
    have ab := abs_nonneg ((c-a)^3-r^3)
    unfold stepCost
    by_cases hz : z^2 < k^2
    · rw [ite_eq_left hz, ite_eq_left (iff.mpr hz), Real.norm_eq_abs,
        show (m*z+0)^2+t-(z^2+t) = (m^2-1)*z^2 by ring, abs_mul, abs_of_nonneg (sq_nonneg z)]
      calc _ ≤ |m^2-1| * r^3 := by gcongr; rw [k2] at hz; linarith
        _ ≤ _ := m4.trans_le C.1
    · rw [ite_eq_right hz, ite_eq_right fun h => hz (iff.mp h), Real.norm_eq_abs,
        show (c-a)^3/12-r^3/12 = ((c-a)^3-r^3)/12 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 12)]
      linarith [C.1]
  have f1 := norm_integral_le_of_norm_le_const (μ := nor) (ae_of_all _ pt)
  rw [integral_sub i1 i3, Real.norm_eq_abs, probReal_univ, mul_one] at f1
  have h3 := mono_pow l1 (i := 3) (by norm_num)
  have h10 := mono_pow l1 (i := 10) (by norm_num)
  have u1 := mul_le_mul_of_nonneg_right h3 h0.le
  have u2 := mul_le_mul_of_nonneg_right h10 h0.le
  have ev' := ev.trans se
  have a1 := abs_le.mp ev'
  have a2 := abs_le.mp f1
  have p1 : 0 ≤ (1+l)^12*ε := by positivity
  rw [abs_le]
  constructor <;> nlinarith

theorem Near.excess (H : Near ε s r (4*ε*l) a c) (hr : r ≤ l) (ht1 : t ≤ r^3/48) :
    t + (√((c-a)^3)/4)^2 ≤ (c-a)^3/12 + (r^3-(c-a)^3)/48 ∧ max ((r^3-(c-a)^3)/48) 0 ≤ ε*(1+l)^3 ∧
      max ((r^3-(c-a)^3)/48) 0 ≤ r^3/48 := by
  have C := H.cubes hr
  have C1 := abs_le.mp C.1
  have r0 := H.r0
  have : 0 < r^3 := by positivity
  have l0 := r0.trans_le hr
  have e0 := H.ε0
  have : 0 ≤ ε*(1+l)^3 := by positivity
  refine ⟨?_, max_le ?_ this, max_le ?_ (by positivity)⟩
  · rw [div_pow, Real.sq_sqrt C.2.2.le]; linarith
  · linarith
  · linarith [C.2.2]

/-- **One node of the greedy tree is nearly as cheap as one node of the middle tree, minus what is spared.** -/
theorem greedy_path (H : Near ε s r (4*ε*l) a c) (h0 : 0 < ε) (hr : r ≤ l) (ht : 0 ≤ t) (ht1 : t ≤ r^3/48) (hj : j ∈ win ε) (W : Path) :
    ∫ z, greedyStep ε s r (4*ε*l) a c t W z ∂nor + spared ε s r (4*ε*l) a c j W ≤
      ∫ z, stepCost (√(r^3)/4) (r^3/12) t z ∂nor + big l*small ε r (move ε s r (4*ε*l) W) := by
  have C := H.cubes hr
  have r0 := H.r0
  have l0 := r0.trans_le hr
  have l1 : 1 ≤ 1+l := by linarith
  have r3 : 0 < r^3 := by positivity
  have L3 : 0 ≤ (c-a)^3/12 := by have := C.2.2; positivity
  have hh0 : 0 ≤ √((c-a)^3)/4 := by positivity
  have hs2 : (√((c-a)^3)/4)^2 ≤ r^3 := by rw [div_pow, Real.sq_sqrt C.2.2.le]; linarith [C.2.1]
  have S := H.sizes (ρ := √((c-a)^3)/4) h0 hr W hh0 hs2
  have mb := H.best_meas W
  have mp : Measurable fun z => noi (redraw s r (4*ε*l) (W, z)) a c (best ε s r (4*ε*l) a c W z) :=
    noi_meas (redraw_line _ _ _ W) measurable_const measurable_const mb
  have mh : Measurable fun z => half (c-a) (best ε s r (4*ε*l) a c W z) := half_meas measurable_const measurable_const mb
  have N := H.node W
  have sp (z : ℝ) := known_spec (redraw s r (4*ε*l) (W, z)).continuous H.lt H.ε0 (by linarith [H.ε1])
  have eb (z : ℝ) : half (c-a) (best ε s r (4*ε*l) a c W z) = √((c-a)^3)/4/kap (best ε s r (4*ε*l) a c W z) := H.bias (sp z).1
  have X := H.excess hr ht1
  have hm : (1/2:ℝ) ∈ win ε := by constructor <;> linarith
  have up := N.known_mean_up (s := best ε s r (4*ε*l) a c W) hm kap_half (fun z => (sp z).1) hj ht L3 X.1
    (fun z p hp => by
      have := (sp z).2 p hp
      rw [H.noise z hp, H.noise z (sp z).1, H.bias hp, H.bias (sp z).1] at this
      exact this) (by simpa only [H.best_noise] using mp) (by simpa only [eb] using mh)
  simp only [← H.best_noise, ← eb] at up
  have ml := (abs_le.mp (middle_len H h0 hr ht ht1)).2
  have q3 : r^3 ≤ (1+l)^4 := calc
    r^3 ≤ (1+l)^3 := by gcongr; linarith
    _ ≤ _ := pow_le_pow_right₀ l1 (by norm_num)
  have se := S.even (M := (c-a)^3/12 + max ((r^3-(c-a)^3)/48) 0) (add_nonneg L3 (le_max_right _ _)) (by linarith [C.2.1, X.2.2]) hh0
  have h3 := mono_pow l1 (i := 3) (by norm_num)
  have h10 := mono_pow l1 (i := 10) (by norm_num)
  have A0 : 0 ≤ r*move ε s r (4*ε*l) W^2 := by positivity
  have A1 : 0 ≤ ε*move ε s r (4*ε*l) W^2 := by positivity
  have u1 := mul_le_mul_of_nonneg_left h3 h0.le
  have u2 := mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ r*move ε s r (4*ε*l) W^2 + ε)
  have p1 : 0 ≤ (1+l)^12*ε := by positivity
  have p2 : 0 ≤ (1+l)^12*(r*move ε s r (4*ε*l) W^2) := by positivity
  have p3 : 0 ≤ (1+l)^12*(ε*move ε s r (4*ε*l) W^2) := by positivity
  have eb : big l*small ε r (move ε s r (4*ε*l) W) = 100000*((1+l)^12*(r*move ε s r (4*ε*l) W^2) + (1+l)^12*ε +
    (1+l)^12*(ε*move ε s r (4*ε*l) W^2)) := by unfold big small; ring
  have eu : 2600*(1+l)^10*(r*move ε s r (4*ε*l) W^2+ε) = 2600*((1+l)^10*(r*move ε s r (4*ε*l) W^2+ε)) := by ring
  rw [eb]
  rw [eu] at se
  unfold greedyStep spared
  linarith [X.2.1]

/-- The other direction, of first order. -/
theorem greedy_path_low (H : Near ε s r (4*ε*l) a c) (h0 : 0 < ε) (hr : r ≤ l) (ht : 0 ≤ t) (ht1 : t ≤ r^3/48) (W : Path) :
    ∫ z, stepCost (√(r^3)/4) (r^3/12) t z ∂nor ≤ ∫ z, greedyStep ε s r (4*ε*l) a c t W z ∂nor +
      big l*(small ε r (move ε s r (4*ε*l) W) + rough ε r (move ε s r (4*ε*l) W)) := by
  have C := H.cubes hr
  have r0 := H.r0
  have l0 := r0.trans_le hr
  have l1 : 1 ≤ 1+l := by linarith
  have r3 : 0 < r^3 := by positivity
  have L3 : 0 ≤ (c-a)^3/12 := by have := C.2.2; positivity
  have hh0 : 0 ≤ √((c-a)^3)/4 := by positivity
  have hs2 : (√((c-a)^3)/4)^2 ≤ r^3 := by rw [div_pow, Real.sq_sqrt C.2.2.le]; linarith [C.2.1]
  have S := H.sizes (ρ := √((c-a)^3)/4) h0 hr W hh0 hs2
  have mb := H.best_meas W
  have mp : Measurable fun z => noi (redraw s r (4*ε*l) (W, z)) a c (best ε s r (4*ε*l) a c W z) :=
    noi_meas (redraw_line _ _ _ W) measurable_const measurable_const mb
  have mh : Measurable fun z => half (c-a) (best ε s r (4*ε*l) a c W z) := half_meas measurable_const measurable_const mb
  have N := H.node W
  have sp (z : ℝ) := known_spec (redraw s r (4*ε*l) (W, z)).continuous H.lt H.ε0 (by linarith [H.ε1])
  have eb (z : ℝ) : half (c-a) (best ε s r (4*ε*l) a c W z) = √((c-a)^3)/4/kap (best ε s r (4*ε*l) a c W z) := H.bias (sp z).1
  have X := H.excess hr ht1
  have up := N.known_mean_low (s := best ε s r (4*ε*l) a c W) (fun z => (sp z).1) ht L3 X.1
    (by simpa only [H.best_noise] using mp) (by simpa only [eb] using mh)
  simp only [← H.best_noise, ← eb] at up
  have ml := (abs_le.mp (middle_len H h0 hr ht ht1)).1
  set A := move ε s r (4*ε*l) W
  set m := scl r (4*ε*l) a c
  set h := √((c-a)^3)/4
  have A00 : 0 ≤ A := S.A0
  have q := root_le hh0 r0 hr hs2
  have rm := S.r_m
  have M0 := abs_nonneg (m-1)
  have x2 : 1 ≤ (1+l)^2 := one_le_pow₀ l1
  set x := 1+l
  have aa : A ≤ 1+A^2 := by nlinarith [sq_nonneg (A-1)]
  have q0 : 0 < √ε := Real.sqrt_pos.mpr h0
  have rx : r ≤ x := by simp only [x]; linarith
  have k0 : h^2+(c-a)^3/12 ≤ r^3 := by simp only [h]; rw [div_pow, Real.sq_sqrt C.2.2.le]; linarith [C.2.1]
  have k1 : 4*(h^2+(c-a)^3/12)*A ≤ 4*(x*rough ε r A) := by
    have s1 : A*r ≤ √ε*r+ r*A^2/√ε := by
      rw [← sub_nonneg]
      have : √ε*r + r*A^2/√ε - A*r = r*((√ε-A/2)^2+3/4*A^2)/√ε := by field_simp; ring
      rw [this]; positivity
    have s2 : √ε*r+ r*A^2/√ε ≤ x*(√ε + r*A^2/√ε) := by
      have : 0 ≤ r*A^2/√ε := by positivity
      nlinarith
    calc 4*(h^2+(c-a)^3/12)*A ≤ 4*r^3*A := by gcongr
      _ = 4*(r^2*(A*r)) := by ring
      _ ≤ 4*(r^2*(x*(√ε + r*A^2/√ε))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s1.trans s2) (by positivity)) (by norm_num)
      _ = _ := by unfold rough; ring
  have k2 : 4*(h^2+(c-a)^3/12)*(2*|m-1| * (h+A)) ≤ 768*x^5*(ε+ε*A^2) := by
    have g1 : h+A ≤ 2*x^2*(1+A^2) := by
      have : A ≤ x^2*(1+A^2) := aa.trans (le_mul_of_one_le_left (by positivity) x2)
      have : 0 ≤ x^2*A^2 := by positivity
      nlinarith [q.2]
    calc 4*(h^2+(c-a)^3/12)*(2*|m-1| * (h+A)) ≤ 4*r^3*(2*|m-1| * (2*x^2*(1+A^2))) := by gcongr
      _ = 16*r^2*x^2*(1+A^2)*(r*|m-1|) := by ring
      _ ≤ 16*x^2*x^2*(1+A^2)*(48*ε*x) := mul_le_mul (by gcongr) rm (by positivity) (by positivity)
      _ = _ := by ring
  have h1 := mono_pow l1 (i := 1) (by norm_num)
  have h3 := mono_pow l1 (i := 3) (by norm_num)
  have h5 := mono_pow l1 (i := 5) (by norm_num)
  rw [pow_one] at h1
  have R0 : 0 ≤ rough ε r A := by unfold rough; positivity
  have A0 : 0 ≤ r*A^2 := by positivity
  have A1 : 0 ≤ ε*A^2 := by positivity
  have u1 := mul_le_mul_of_nonneg_left h3 h0.le
  have u2 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ ε+ε*A^2)
  have u3 := mul_le_mul_of_nonneg_right h1 R0
  have p1 : 0 ≤ x^12*ε := by positivity
  have p2 : 0 ≤ x^12*(r*A^2) := by positivity
  have p3 : 0 ≤ x^12*(ε*A^2) := by positivity
  have p4 : 0 ≤ x^12*rough ε r A := by positivity
  have eb : big l*(small ε r A + rough ε r A) = 100000*(x^12*(r*A^2) + x^12*ε + x^12*(ε*A^2) + x^12*rough ε r A) := by
    unfold big small; ring
  have e5 : 768*x^5*(ε+ε*A^2) = 768*(x^5*(ε+ε*A^2)) := by ring
  rw [e5] at k2
  rw [eb]
  unfold greedyStep
  linarith [X.2.1]

end OracleCount.RandomCuts.WindowCuts

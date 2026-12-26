module

public import RegularSecond.Continuous.NearGeometry

/-! # Near noise changes little under rounding

On matching bin indices the centered counts change by at most three
when the observations are separated. A crude deterministic bound suffices
on the narrow strips containing all changes of bin index. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Rounding
open Upper LineFormula LineGap

variable {f : ℝ → ℝ} {n R : ℕ} {u x h a w b : ℝ} {j : ℤ} {X : Fin n → ℝ}

/-- A cell's contribution before the scale factor 1/(nh)². -/
def cellTerm (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) : ℝ :=
  n * (dlaw f).real S - dev (dlaw f) S X ^ 2

theorem cellTerm_abs (hf : WeakDensity f) (X : Fin n → ℝ) (S : Set ℝ) :
    |cellTerm f X S| ≤ 2 * (n:ℝ)^2 := by
  have := (show IsProbabilityMeasure (dlaw f) from hf.isProbability)
  have h1 : (dlaw f).real S ≤ 1 := measureReal_le_one
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (dev_abs_le (ν := dlaw f) S X) 2
  rw [sq_abs] at h2
  have hn : (n:ℝ) ≤ n^2 := by exact_mod_cast Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) n
  rw [cellTerm,abs_le]
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (measureReal_nonneg (μ := dlaw f) (s := S))
  constructor <;> nlinarith [sq_nonneg (dev (dlaw f) S X)]

theorem dens_at (hf : WeakDensity f) (hn : 0 < n) (hh : 0 < h) (a x : ℝ) (X : Fin n → ℝ) :
    dens f h a X x = cellTerm f X (cell h a (bin h a x)) * (1/h)^2 / n^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [cellTerm,dev_cell hf hh,dlaw_real_weak hf (measurableSet_cell _ _ _)]
  simp only [dens,hist,avg,mass]
  field_simp

theorem dens_abs (hf : WeakDensity f) (hn : 0 < n) (hh : Width u h) (a x : ℝ) (X : Fin n → ℝ) :
    |dens f h a X x| ≤ 2 * u^82 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 := hh.pos
  rw [dens_at hf hn h0,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (1/h)),abs_of_nonneg (sq_nonneg (n:ℝ))]
  calc _ ≤ (2 * (n:ℝ)^2) * (u^41)^2 / n^2 := by gcongr;exact cellTerm_abs hf X _;exact hh.inv
    _ = _ := by field_simp

theorem cellTerm_close (hf : WeakDensity f) (hu : 100 ≤ u) (hn : (n:ℝ) = u^120)
    (hF : ∀ y, f y ≤ u) (hne : Near w b (1/u^260) (M u) h a)
    (hj : j ∈ bins (M u)) (hX : Apart (1/u^260) X)
    (hdev : |dev (dlaw f) (cell w b j) X| ≤ u^45) :
    |cellTerm f X (cell h a j) - cellTerm f X (cell w b j)| ≤ 16*u^45 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hm : n * (2 * (u * (1/u^260))) ≤ 1 := by
    rw [hn]
    field_simp
    exact le_trans (by linarith) (show u ≤ u^139 by
      simpa using pow_le_pow_right₀ hu1 (by norm_num : (1:ℕ) ≤ 139))
  obtain ⟨ha,hb⟩ := hne.edges hj
  obtain ⟨hp,hy⟩ := dev_near (n := n) hf hF ha hb
  let S := cell h a j
  let T := cell w b j
  let y := dev (dlaw f) S X
  let y' := dev (dlaw f) T X
  have h1 : |y-y'| ≤ 3 := (hy X hX).trans (by linarith)
  have h2 : |y+y'| ≤ 5*u^45 := by
    change |y'| ≤ _ at hdev
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h1,abs_le.mp hdev,one_le_pow₀ hu1 (n := 45)]
  have eq : cellTerm f X S - cellTerm f X T =
      n * ((dlaw f).real S - (dlaw f).real T) - (y-y') * (y+y') := by
    unfold y y' cellTerm;ring
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg n.cast_nonneg]
  exact (add_le_add ((mul_le_mul_of_nonneg_left hp n.cast_nonneg).trans hm)
    (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))).trans
    (by linarith [one_le_pow₀ hu1 (n := 45)])

theorem dens_close (hf : WeakDensity f) (hu : 100 ≤ u) (hn : (n:ℝ) = u^120)
    (hn0 : 0 < n) (hF : ∀ y, f y ≤ u) (hh : Width u h) (hw : Width u w)
    (hadj : adjacent n (h,a) (w,b)) (hne : Near w b (1/u^260) (M u) h a)
    (hj : bin w b x ∈ bins (M u)) (hX : Apart (1/u^260) X)
    (hdev : |dev (dlaw f) (cell w b (bin w b x)) X| ≤ u^45)
    (hx : x ∉ rim w b (1/u^260) (M u)) :
    |dens f h a X x - dens f w b X x| ≤ 20 / u^113 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hh0 := hh.pos
  have hw0 := hw.pos
  have hd : |(1/h)^2 - (1/w)^2| ≤ (1/(n:ℝ)^2) * (2*u^41) := by
    rw [show (1/h)^2 - (1/w)^2 = (1/h-1/w)*(1/h+1/w) by ring,abs_mul,abs_of_pos (by positivity : 0 < 1/h + 1/w)]
    exact mul_le_mul hadj.1 (by linarith [hh.inv,hw.inv]) (by positivity) (by positivity)
  let A := cellTerm f X (cell h a (bin w b x))
  let B := cellTerm f X (cell w b (bin w b x))
  have h1 : |A-B| ≤ 16*u^45 := cellTerm_close hf hu hn hF hne hj hX hdev
  have h2 : |B| ≤ 2*(n:ℝ)^2 := cellTerm_abs hf X _
  have h3 : |A*(1/h)^2-B*(1/w)^2| ≤ 20*u^127 := by
    rw [show A*(1/h)^2-B*(1/w)^2 = (A-B)*(1/h)^2 + B*((1/h)^2-(1/w)^2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (1/h))]
    calc _ ≤ 16*u^45 * (u^41)^2 + 2*(n:ℝ)^2 * ((1/n^2)*(2*u^41)) := by
          exact add_le_add (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hh.inv _)
            (sq_nonneg _) (by positivity)) (mul_le_mul h2 hd (abs_nonneg _) (by positivity))
      _ = 16*u^127 + 4*u^41 := by field_simp;ring
      _ ≤ _ := by linarith [pow_le_pow_right₀ hu1 (by norm_num : (41:ℕ) ≤ 127)]
  rw [dens_at hf hn0 hh0,dens_at hf hn0 hw0,same_bin hw hh hne hj hx,
    ← sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact (div_le_div_of_nonneg_right h3 (sq_nonneg _)).trans_eq (by rw [hn]; field_simp)

/-- The uniform deterministic comparison on the good sample event. -/
theorem mid_close (hf : WeakDensity f) (hu : 100 ≤ u) (hn : (n:ℝ) = u^120)
    (hn0 : 0 < n) (hR : (R:ℝ) ≤ u) (hF : ∀ y, f y ≤ u) (hh : Width u h) (hw : Width u w)
    (hb : |b/w| ≤ 1) (hadj : adjacent n (h,a) (w,b)) (hX : Apart (1/u^260) X)
    (hdev : ∀ j ∈ bins (M u), |dev (dlaw f) (cell w b j) X| ≤ u^45) :
    |(∑ i ∈ mid R, ∫ x in piece i, dens f h a X x) -
      (∑ i ∈ mid R, ∫ x in piece i, dens f w b X x)| ≤ 1/u^105 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hne := near hu hn hw hh hb hadj
  let S := region (mid R)
  let T := rim w b (1/u^260) (M u)
  let D (x : ℝ) := dens f h a X x - dens f w b X x
  have hi := dens_integrable_weak (a := a) hf hh.pos X
  have hi' := dens_integrable_weak (a := b) hf hw.pos X
  have hd : IntegrableOn D S := (hi.sub hi').integrableOn
  have ht : volume (S ∩ T) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (rim_finite _ _ _)
  have hs : S \ T ⊆ Ioc (-(R:ℝ)) R := sdiff_subset.trans (region_sub R)
  have hs' : volume (S \ T) < ⊤ := (measure_mono hs).trans_lt measure_Ioc_lt_top
  have h1 : ‖∫ x in S ∩ T, D x‖ ≤ 4/u^127 := by
    have ht' : volume.real (S ∩ T) ≤ 1/u^209 :=
      (measureReal_mono inter_subset_right (rim_finite _ _ _).ne).trans (rim_vol hu w b)
    refine (norm_setIntegral_le_of_norm_le_const ht (C := 4*u^82) (fun x _ => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add (dens_abs hf hn0 hh a x X)
        (dens_abs hf hn0 hw b x X)).trans_eq (by ring))
    · exact (mul_le_mul_of_nonneg_left ht' (by positivity)).trans_eq (by field_simp)
  have h2 : ‖∫ x in S \ T, D x‖ ≤ 40/u^112 := by
    have hs0 : volume.real (S \ T) ≤ 2*u := by
      refine (measureReal_mono hs measure_Ioc_lt_top.ne).trans ?_
      rw [volume_real_Ioc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) R])]
      linarith
    refine (norm_setIntegral_le_of_norm_le_const hs' (C := 20/u^113) (fun x hx => ?_)).trans ?_
    · have hj := index_mem hu hR hw hb hx.1
      rw [Real.norm_eq_abs]
      exact dens_close hf hu hn hn0 hF hh hw hadj hne hj hX (hdev _ hj) hx.2
    · exact (mul_le_mul_of_nonneg_left hs0 (by positivity)).trans_eq (by field_simp;norm_num)
  rw [← setIntegral_region hi,← setIntegral_region hi',← integral_sub hi.integrableOn hi'.integrableOn]
  change |∫ x in S, D x| ≤ _
  rw [← integral_inter_add_sdiff (show MeasurableSet T from measurableSet_rim _ _ _ _) hd,
    ← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  calc _ ≤ 4/u^112 + 40/u^112 := by gcongr;norm_num
    _ ≤ _ := by
      field_simp
      exact le_trans (by linarith) (show u ≤ u^7 by
        simpa using pow_le_pow_right₀ hu1 (by norm_num : (1:ℕ) ≤ 7))

end OracleCount.RegularSecond.Continuous.Rounding

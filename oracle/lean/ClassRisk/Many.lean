import ClassRisk.Wave

/-! # The classical lower bound

`many_lower`: with m ≈ n^(1/(2α+1)) cells and one sign in each, every estimator has at one of the 2^m densities a mean
squared error of at least c n^(-2α/(2α+1)). -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.ClassRisk
open GeneralPilot LocalMinimax NoUniform

/-- Two densities between 1/2 and 2 at squared distance at most 1/n have a common part of fixed mass. -/
theorem common {n : ℕ} {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (f1 : ∀ x, 1/2 ≤ f x) (f2 : ∀ x, f x ≤ 2)
    (g1 : ∀ x, 1/2 ≤ g x) (g2 : ∀ x, g x ≤ 2) (mf : ∫ x in (0:ℝ)..1, f x = 1) (mg : ∫ x in (0:ℝ)..1, g x = 1)
    (hd : n * ∫ x in (0:ℝ)..1, (f x - g x)^2 ≤ 1) :
    ∃ ρ : Measure (Fin n → ℝ), ρ ≤ sampleLaw f n ∧ ρ ≤ sampleLaw g n ∧
      ENNReal.ofReal (1/(4*(1+Real.exp 2))) ≤ ρ univ := by
  rw [intervalIntegral.integral_of_le zero_le_one] at mf mg hd
  have f0 (x) : 0 ≤ f x := by linarith [f1 x]
  have g0 (x) : 0 ≤ g x := by linarith [g1 x]
  let π : Measure (Fin n → ℝ) := Measure.pi fun _ => unif
  have ef : sampleLaw f n = π.withDensity fun X => ENNReal.ofReal (dens f X) := iid_density (μ := unif) hf f0 f2
  have eg : sampleLaw g n = π.withDensity fun X => ENNReal.ofReal (dens g X) := iid_density (μ := unif) hg g0 g2
  have jf : Integrable (dens (n := n) f) π := dens_int hf f0 f2
  have jg : Integrable (dens (n := n) g) π := dens_int hg g0 g2
  refine ⟨π.withDensity fun X => ENNReal.ofReal (min (dens f X) (dens g X)), ?_, ?_, ?_⟩
  · rw [ef]; exact withDensity_mono (ae_of_all _ fun X => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · rw [eg]; exact withDensity_mono (ae_of_all _ fun X => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  · have h := overlap (μ := unif) (n := n) (θ := 1) (G := univ) hf hg f1 f2 g1 g2 mf mg hd (by
      rw [setIntegral_univ, dens_integral]; erw [mf]; norm_num)
    rw [setIntegral_univ, mul_one] at h
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ENNReal.ofReal_le_ofReal h).trans (ofReal_integral_le (jf.inf jg))

variable {m n : ℕ} {a : ℝ}

/-- The signs as a function on all natural numbers. -/
def sgn (θ : Fin m → Bool) (k : ℕ) : ℝ := if h : k < m then (if θ ⟨k, h⟩ then 1 else -1) else 1

theorem sgn_abs (θ : Fin m → Bool) (k : ℕ) : |sgn θ k| ≤ 1 := by
  unfold sgn; split_ifs <;> simp

/-- Change one sign. -/
def flip (i : Fin m) (θ : Fin m → Bool) : Fin m → Bool := update θ i (!θ i)

theorem flip_flip (i : Fin m) : Involutive (flip i) := fun θ => by simp [flip]

theorem sum_flip (i : Fin m) (F : (Fin m → Bool) → ℝ≥0∞) : ∑ θ, F (flip i θ) = ∑ θ, F θ :=
  Fintype.sum_equiv (flip_flip i).toPerm _ _ fun _ => rfl

theorem sgn_flip_ne (i : Fin m) (θ : Fin m → Bool) {k : ℕ} (hk : k ≠ i) : sgn (flip i θ) k = sgn θ k := by
  unfold sgn flip
  split_ifs with h <;> simp_all [update_of_ne, Fin.ext_iff]

theorem sgn_flip_eq (i : Fin m) (θ : Fin m → Bool) : (sgn θ i - sgn (flip i θ) i)^2 = 4 := by
  unfold sgn flip
  cases h : θ i <;> simp [h] <;> norm_num

/-- The squared distance after one change is 2a²/m, and all of it is in one cell. -/
theorem flip_dist (hm : 0 < m) (i : Fin m) (θ : Fin m → Bool) :
    ∫ x in (((i:ℕ):ℝ)/m)..(((i:ℕ)+1:ℕ)/m), (wave m a (sgn θ) x - wave m a (sgn (flip i θ)) x)^2 = 2*a^2/m := by
  have hle : ((i:ℕ):ℝ)/m ≤ ((i:ℕ)+1:ℕ)/m := by gcongr; simp
  rw [intervalIntegral.integral_congr (g := fun x => 4*a^2 * Real.sin (2*Real.pi*(m*x))^2) fun x hx => by
    rw [uIcc_of_le hle] at hx
    beta_reduce
    rw [wave, wave, signed_cell hm hx, signed_cell hm hx, ← sgn_flip_eq i θ]; ring,
    intervalIntegral.integral_const_mul, cell_sq hm]
  ring

theorem flip_out (hm : 0 < m) (i : Fin m) (θ : Fin m → Bool) {x : ℝ} (h0 : 0 ≤ x) (hx : x ∉ cell m i) :
    wave m a (sgn θ) x - wave m a (sgn (flip i θ)) x = 0 := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [wave, wave, signed, signed]
  by_cases h : ⌊(m:ℝ)*x⌋₊ = i
  · have h1 := (Nat.floor_eq_iff (mul_nonneg hm0.le h0)).mp h
    have h2 : (m:ℝ)*x = (i:ℕ) := by
      by_contra hne
      refine hx ⟨?_, ?_⟩
      · rw [div_lt_iff₀ hm0, mul_comm]; exact h1.1.lt_of_ne (Ne.symm hne)
      · rw [le_div_iff₀ hm0, mul_comm]; push_cast; exact h1.2.le
    rw [h2, sin_nat]; simp
  · rw [sgn_flip_ne i θ h]; ring

theorem cell_sub (hm : 0 < m) (i : Fin m) : cell m i ⊆ Ioc 0 1 := fun x hx => by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ((div_le_one hm0).mpr (by exact_mod_cast i.2))⟩

theorem flip_total (hm : 0 < m) (i : Fin m) (θ : Fin m → Bool) :
    ∫ x in (0:ℝ)..1, (wave m a (sgn θ) x - wave m a (sgn (flip i θ)) x)^2 = 2*a^2/m := by
  have hle : ((i:ℕ):ℝ)/m ≤ ((i:ℕ)+1:ℕ)/m := by gcongr; simp
  rw [← flip_dist hm i θ, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hle]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (cell_sub hm i) fun x hx => ?_
  rw [flip_out hm i θ hx.1.1.le hx.2]; norm_num

/-- The loss in one cell. -/
def cellRisk (est : (Fin n → ℝ) → ℝ → ℝ) (a : ℝ) (i : Fin m) (θ : Fin m → Bool) : ℝ≥0∞ :=
  ∫⁻ X, (∫⁻ x in cell m i, ENNReal.ofReal ((est X x - wave m a (sgn θ) x)^2)) ∂sampleLaw (wave m a (sgn θ)) n

/-- The constant of the overlap. -/
def kap : ℝ := 1/(4*(1+Real.exp 2))

theorem kap_pos : 0 < kap := by unfold kap; positivity

theorem cell_pair (hm : 0 < m) (ha : 0 ≤ a) (ha1 : a ≤ 1/2) (hn : n * (2*a^2/m) ≤ 1)
    {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) (i : Fin m) (θ : Fin m → Bool) :
    ENNReal.ofReal (kap*(a^2/m)) ≤ cellRisk est a i θ + cellRisk est a i (flip i θ) := by
  have hb (θ : Fin m → Bool) (x : ℝ) := abs_le.mp (wave_near (m := m) (sgn_abs θ) ha x)
  obtain ⟨ρ, h1, h2, h3⟩ := common (n := n) (wave_meas (m := m) (a := a) (s := sgn θ))
    (wave_meas (m := m) (a := a) (s := sgn (flip i θ)))
    (fun x => by linarith [(hb θ x).1]) (fun x => by linarith [(hb θ x).2]) (fun x => by linarith [(hb (flip i θ) x).1])
    (fun x => by linarith [(hb (flip i θ) x).2]) (wave_mass hm (sgn_abs θ)) (wave_mass hm (sgn_abs _))
    (by rw [flip_total hm]; exact hn)
  have h4 := two_points hest wave_meas h1 h2 (cell m i)
  have hle : ((i:ℕ):ℝ)/m ≤ ((i:ℕ)+1:ℕ)/m := by gcongr; simp
  have h5 : ENNReal.ofReal (2*a^2/m) ≤
      ∫⁻ x in cell m i, ENNReal.ofReal ((wave m a (sgn θ) x - wave m a (sgn (flip i θ)) x)^2) := by
    rw [← flip_dist hm i θ, intervalIntegral.integral_of_le hle]
    refine ofReal_integral_le ((integrable_const (1:ℝ)).mono'
      ((wave_meas.sub wave_meas).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith [(hb θ x).1, (hb θ x).2, (hb (flip i θ) x).1, (hb (flip i θ) x).2]
  have h6 := (mul_le_mul' h3 h5).trans h4
  rw [← ENNReal.ofReal_mul (by positivity), show 1/(4*(1+Real.exp 2)) * (2*a^2/m) = 2*(kap*(a^2/m)) by unfold kap; ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h6
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h6

theorem cells_risk (hm : 0 < m) {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) (θ : Fin m → Bool) :
    ∑ i, cellRisk est a i θ ≤ risk est (wave m a (sgn θ)) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hm2 : Measurable fun z : (Fin n → ℝ) × ℝ => ENNReal.ofReal ((est z.1 z.2 - wave m a (sgn θ) z.2)^2) :=
    ((hest.sub (wave_meas.comp measurable_snd)).pow_const 2).ennreal_ofReal
  simp only [cellRisk]
  rw [← lintegral_finsetSum _ fun i _ => hm2.lintegral_prod_right', risk]
  refine lintegral_mono fun X => ?_
  beta_reduce
  rw [← tsum_fintype (L := .unconditional _)]
  refine (lintegral_iUnion (s := fun i : Fin m => cell m i) (fun i => measurableSet_Ioc) (fun i j hij => ?_) _).symm.trans_le
    (lintegral_mono_set (iUnion_subset fun i => cell_sub hm i))
  change Disjoint (cell m i) (cell m j)
  have key (i j : Fin m) (h : i < j) : ((i:ℕ)+1:ℕ)/(m:ℝ) ≤ ((j:ℕ):ℝ)/m := by
    gcongr; exact_mod_cast h
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h | h
  · exact absurd hy.1 (not_lt.mpr (hx.2.trans (key i j h)))
  · exact absurd hx.1 (not_lt.mpr (hy.2.trans (key j i h)))

/-- **Many signs.** At one of the 2^m densities the loss is at least a fixed part of a². -/
theorem signs (hm : 0 < m) (ha : 0 ≤ a) (ha1 : a ≤ 1/2) (hn : n * (2*a^2/m) ≤ 1)
    {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) :
    ∃ θ : Fin m → Bool, ENNReal.ofReal (kap*a^2/2) ≤ risk est (wave m a (sgn θ)) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hk := kap_pos
  have h1 (i : Fin m) : ∑ _θ : Fin m → Bool, ENNReal.ofReal (kap*(a^2/m)) ≤ 2 * ∑ θ, cellRisk est a i θ := by
    refine (Finset.sum_le_sum fun θ _ => cell_pair hm ha ha1 hn hest i θ).trans_eq ?_
    rw [Finset.sum_add_distrib, two_mul]
    rw [sum_flip i (cellRisk est a i)]
  by_contra! hcon
  have h2 : ∑ θ : Fin m → Bool, risk est (wave m a (sgn θ)) < ∑ _θ : Fin m → Bool, ENNReal.ofReal (kap*a^2/2) :=
    ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun θ _ => hcon θ
  have h3 := ENNReal.mul_lt_mul_right (a := 2) (by norm_num) (by norm_num) h2
  refine absurd h3 (not_lt.mpr ?_)
  calc 2 * ∑ _θ : Fin m → Bool, ENNReal.ofReal (kap*a^2/2)
      = ∑ _θ : Fin m → Bool, ∑ _i : Fin m, ENNReal.ofReal (kap*(a^2/m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; simp; field_simp
    _ = ∑ _i : Fin m, ∑ _θ : Fin m → Bool, ENNReal.ofReal (kap*(a^2/m)) := Finset.sum_comm
    _ ≤ ∑ i, 2 * ∑ θ, cellRisk est a i θ := Finset.sum_le_sum fun i _ => h1 i
    _ = 2 * ∑ θ, ∑ i, cellRisk est a i θ := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by gcongr with θ; exact cells_risk hm hest θ

/-- **The classical lower bound**, for every L > 0. -/
theorem many_lower {α p L : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hp : 0 < p) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ est : (Fin n → ℝ) → ℝ → ℝ, Measurable (uncurry est) →
      ∃ f, InClass α p L f ∧ ENNReal.ofReal (c * (n:ℝ)^(-(2*α/(2*α+1)))) ≤ risk est f := by
  have hpi := Real.pi_pos
  have hk := kap_pos
  set c := min (1/2) (L/(2*Real.pi)) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1/2 := min_le_left _ _
  have hcL : 2*Real.pi*c ≤ L := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_right (1/2) (L/(2*Real.pi))); linarith
  refine ⟨kap*(c*2^(-α))^2/2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn est hest
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set y := (n:ℝ)^(1/(2*α+1)) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hn1 (by positivity)
  set m := ⌈y⌉₊ with hm
  have hmy : y ≤ m := Nat.le_ceil y
  have hm2 : (m:ℝ) ≤ 2*y := by have := Nat.ceil_lt_add_one (zero_le_one.trans hy1); linarith
  have hm0 : (0:ℝ) < m := by linarith
  have hmn : (n:ℝ) ≤ (m:ℝ)^(2*α+1) := by
    have := Real.rpow_le_rpow (by positivity) hmy (by positivity : 0 ≤ 2*α+1)
    rwa [hy, ← Real.rpow_mul hn0.le, one_div_mul_cancel (by positivity), Real.rpow_one] at this
  have hmp : 0 < m := by exact_mod_cast hm0
  have hsq : ((m:ℝ)^(-α))^2 * (m:ℝ)^(2*α+1) = m := by
    rw [← Real.rpow_mul_natCast hm0.le, ← Real.rpow_add hm0]
    conv_rhs => rw [← Real.rpow_one (m:ℝ)]
    congr 1; push_cast; ring
  have ha1 : c*(m:ℝ)^(-α) ≤ 1/2 := by
    have : (m:ℝ)^(-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hy1.trans hmy) (by linarith)
    exact (mul_le_of_le_one_right hc0.le this).trans hc1
  obtain ⟨θ, h⟩ := signs (n := n) (a := c*(m:ℝ)^(-α)) hmp (by positivity) ha1 (by
    have h1 : (n:ℝ) * (((m:ℝ)^(-α))^2) ≤ m := by
      calc _ ≤ (m:ℝ)^(2*α+1) * (((m:ℝ)^(-α))^2) := by gcongr
        _ = _ := by rw [mul_comm, hsq]
    rw [← mul_div_assoc, div_le_one hm0, mul_pow]
    have h2 : c^2 ≤ 1/4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg c)]) hest
  refine ⟨_, wave_class hmp (sgn_abs θ) hα hα1 hp hc0 (by linarith) hcL, le_trans (ENNReal.ofReal_le_ofReal ?_) h⟩
  have h3 : 2^(-α) * y^(-α) ≤ (m:ℝ)^(-α) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hm0 hm2 (by linarith)
  have h4 : (n:ℝ)^(-(2*α/(2*α+1))) = (y^(-α))^2 := by
    rw [hy, ← Real.rpow_mul hn0.le, ← Real.rpow_mul_natCast hn0.le]; congr 1; push_cast; ring
  rw [h4]
  calc _ = kap*(c*(2^(-α) * y^(-α)))^2/2 := by ring
    _ ≤ _ := by gcongr

end OracleCount.ClassRisk

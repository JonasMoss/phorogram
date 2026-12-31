module

public import TautString.Zones
public import TautString.NoiseSmall
public import TautString.Modulus
public import TautString.Measurable
public import TautString.NearString

/-! # The error of the slope for almost every sample

`string_errors` collects section 3 for random samples: for large n, almost surely, for every string
and all x the error |s - f| is at most K(X) with E K = o(n^{-1/6}) and E K² = o(n^{-1/3}), and for
every h > 0 it is at most O_h + R_h + R at x, or at most (2ε + |Γ|)/|x-q| for one of finitely many
points q that do not depend on n. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {ε lo hi : ℕ → ℝ}

/-- n^{1/6}. -/
def sixth (n : ℕ) : ℝ := (n:ℝ)^(1/6:ℝ)

theorem sixth_pos {n : ℕ} (hn : 0 < n) : 0 < sixth n := by unfold sixth; positivity
theorem sixth_sq (n : ℕ) : sixth n ^ 2 = cube n := by
  rw [sixth, cube, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
theorem sixth_cube (n : ℕ) : sixth n ^ 3 = √(n:ℝ) := by
  rw [sixth, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
theorem cube_inv (n : ℕ) : (n:ℝ)^(-(1/3):ℝ) = 1/cube n := by
  rw [cube, Real.rpow_neg (Nat.cast_nonneg n)]; exact (one_div _).symm

/-- ε is of order at most n^{-1/2}, tends to 0, and nε tends to infinity. -/
theorem Radius.basic (hε : Radius ε) : ∃ c : ℝ, 0 < c ∧ Tendsto ε atTop (𝓝[>] 0) ∧
    ∀ᶠ n : ℕ in atTop, 0 < ε n ∧ 2/n < ε n ∧ ε n * √(n:ℝ) ≤ c := by
  obtain ⟨c, hc⟩ := hε.small
  have h1 : ∀ᶠ n : ℕ in atTop, 0 < ε n ∧ 2/n < ε n := by
    filter_upwards [hε.eventually_large 3, eventually_gt_atTop 0] with n h hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h2 : 2/(n:ℝ) < ε n := by rw [div_lt_iff₀ hn']; linarith [h.1]
    exact ⟨(by positivity : (0:ℝ) < 2/n).trans h2, h2⟩
  refine ⟨max c 1, by positivity, tendsto_nhdsWithin_iff.mpr ⟨?_, h1.mono fun n h => h.1⟩, ?_⟩
  · have h2 : Tendsto (fun n : ℕ => c * (n:ℝ)^(-(1/2):ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul c
    exact squeeze_zero' (h1.mono fun n h => h.1.le) hc h2
  · filter_upwards [h1, hc, eventually_gt_atTop 0] with n h2 h3 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine ⟨h2.1, h2.2, le_trans ?_ (le_max_left _ _)⟩
    calc ε n * √(n:ℝ) ≤ c * (n:ℝ)^(-(1/2):ℝ) * √(n:ℝ) := by gcongr
      _ = c := by rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hn']; norm_num

theorem good_ae (hf : H1Density f) (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, Good X := by
  have h := hf.dens.reg n
  rw [hf.law_ext] at h
  filter_upwards [h] with X hX
  exact ⟨fun i j hij => hX.inj (show prim (ext f) (X i) = prim (ext f) (X j) by rw [hij]), hX.mem⟩

/-- The bounds for the error y at x, for radii between a and b. -/
def ErrAt (f : ℝ → ℝ) (Z : Finset ℝ) {n : ℕ} (a b : ℝ) (X : Fin n → ℝ) (x y : ℝ) : Prop :=
  ∀ h > 0, y ≤ modulus f h x + farNoise f X h x + noise f X a x ∨
    ∃ q ∈ Z, y * |x-q| ≤ 2*b + gapErr f X (min x q) (max x q)

/-- The noise decreases in the radius. -/
theorem noise_anti (hf : H1Density f) {n : ℕ} {X : Fin n → ℝ} {a b x : ℝ}
    (hX : Function.Injective X) (hx : x ∈ Icc (0:ℝ) 1) (ha : 2/n < a) (hab : a ≤ b) :
    noise f X b x ≤ noise f X a x := by
  refine ciSup_mono (noise_bdd hf hX hx ha) fun k => ?_
  have h : 0 ≤ 8/(1/2:ℝ)^k * dev f X ((1/2)^k) x := mul_nonneg (by positivity) dev_nonneg
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith
  · exact h
  · exact le_rfl

/-- **The errors of all strings with a radius between lo and hi**, at once. -/
theorem string_errors (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi) :
    ∃ Z : Finset ℝ, ↑Z ⊆ Icc (0:ℝ) 1 ∧ ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧
      (∀ X, 0 ≤ K X) ∧ Integrable K (sampleLaw f n) ∧ Integrable (fun X => K X ^ 2) (sampleLaw f n) ∧
      sixth n * ∫ X, K X ∂sampleLaw f n ≤ η ∧ cube n * ∫ X, K X ^ 2 ∂sampleLaw f n ≤ η ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ r ∈ Icc (lo n) (hi n), ∀ B v, IsString X r B v → ∀ e ∈ B,
        ∀ x ∈ Icc e.1 e.2, |v e - f x| ≤ K X ∧ ErrAt f Z (lo n) (hi n) X x |v e - f x| := by
  have := hf.prob
  obtain ⟨Z, N, hZ1, hZ⟩ := slope_zones hf hp
  obtain ⟨_, _, _, hln⟩ := hl.basic
  obtain ⟨c, hc, hε0, hεn⟩ := hr.basic
  obtain ⟨J, hJ, hJ1, hJ2⟩ := noise_sup_small hf hl
  refine ⟨Z, hZ1, fun η hη => ?_⟩
  let A : ℝ := 2*N+2
  have hA : 2 ≤ A := by simp only [A]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  let C : ℝ := 2*(1+A)^2 + 2*A^2 + (1+2*A)
  have hC : 0 < C := by positivity
  let a : ℝ := min 1 (η/C)
  have ha : 0 < a := lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haC : C*a ≤ η := by
    have : a ≤ η/C := min_le_right _ _
    rw [le_div_iff₀ hC] at this; linarith
  have hw : Tendsto (fun n => 1/cube n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨unit_tendsto 1, (eventually_gt_atTop 0).mono fun n hn => one_div_pos.mpr (cube_pos hn)⟩
  obtain ⟨u, hu, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hZ (a^3/c) (by positivity))
  filter_upwards [hr.eventually_le (show 0 < u/2 from half_pos hu), hln, hεn, hJ,
    hJ1.eventually_le_const ha, hJ2.eventually_le_const ha, eventually_gt_atTop 0,
    hw.eventually (winEnergy_small hf (show 0 < a^2 by positivity))]
    with n hru ⟨hε1, hε2, _⟩ ⟨_, _, hε3⟩ ⟨j1, j2, j3, j4, j5⟩ j6 j7 hn hosc
  have ht := sixth_pos hn
  have hT := cube_pos hn
  have hh : 0 < 1/cube n := one_div_pos.mpr hT
  let ω := √(1/cube n * a^2)
  have hω0 : 0 ≤ ω := Real.sqrt_nonneg _
  have hω : sixth n * ω = a := by
    simp only [ω]
    rw [Real.sqrt_mul hh.le, Real.sqrt_sq ha.le, ← sixth_sq, Real.sqrt_div zero_le_one,
      Real.sqrt_sq ht.le, Real.sqrt_one]
    field_simp
  let M := a/sixth n
  have hM : 0 ≤ M := by positivity
  have hMt : sixth n * M ≤ a := by simp only [M]; field_simp; exact le_rfl
  let b := M + (2*N+1)*ω
  have hb0 : 0 ≤ b := by positivity
  have hb : sixth n * b ≤ (1+A)*a := by
    have : sixth n * b = sixth n * M + (2*N+1)*(sixth n * ω) := by simp only [b]; ring
    rw [this, hω]; simp only [A]; nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hA0 : 0 ≤ A := by linarith
  refine ⟨fun X => b + A * J n X, (j1.const_mul _).const_add _,
    fun X => add_nonneg hb0 (mul_nonneg hA0 (j2 X)), (integrable_const _).add (j3.const_mul _), ?_, ?_, ?_, ?_⟩
  · refine (((integrable_const (b^2)).add (j3.const_mul (2*b*A))).add (j4.const_mul (A^2))).congr
      (ae_of_all _ fun X => ?_)
    simp only [Pi.add_apply]; ring
  · rw [integral_add (integrable_const _) (j3.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have h1 : sixth n * ∫ X, J n X ∂sampleLaw f n ≤ a := j6
    calc sixth n * (b + A * ∫ X, J n X ∂sampleLaw f n)
        = sixth n * b + A * (sixth n * ∫ X, J n X ∂sampleLaw f n) := by ring
      _ ≤ (1+A)*a + A*a := by gcongr
      _ ≤ C*a := by simp only [C]; nlinarith [mul_nonneg (sq_nonneg A) ha.le, mul_nonneg (sq_nonneg (1+A)) ha.le]
      _ ≤ η := haC
  · have h1 : cube n * ∫ X, J n X ^ 2 ∂sampleLaw f n ≤ a := j7
    have h2 : ∫ X, (b + A * J n X)^2 ∂sampleLaw f n ≤ 2*b^2 + 2*A^2*∫ X, J n X ^ 2 ∂sampleLaw f n := by
      have := integral_mono_of_nonneg (μ := sampleLaw f n) (f := fun X => (b + A * J n X)^2)
        (g := fun X => 2*b^2 + 2*A^2*J n X ^ 2) (ae_of_all _ fun _ => sq_nonneg _)
        ((integrable_const _).add (j4.const_mul _)) (ae_of_all _ fun X => by
          simp only; nlinarith [sq_nonneg (b - A * J n X)])
      rwa [integral_add (integrable_const _) (j4.const_mul _), integral_const, integral_const_mul,
        probReal_univ, one_smul] at this
    have h3 : (sixth n * b)^2 ≤ (1+A)^2 * a := by
      calc (sixth n * b)^2 ≤ ((1+A)*a)^2 := by gcongr
        _ = (1+A)^2 * (a*a) := by ring
        _ ≤ (1+A)^2 * (1*a) := by gcongr
        _ = _ := by ring
    calc cube n * ∫ X, (b + A * J n X)^2 ∂sampleLaw f n
        ≤ cube n * (2*b^2 + 2*A^2*∫ X, J n X ^ 2 ∂sampleLaw f n) := by gcongr
      _ = 2*(sixth n * b)^2 + 2*A^2*(cube n * ∫ X, J n X ^ 2 ∂sampleLaw f n) := by
        rw [mul_pow, sixth_sq]; ring
      _ ≤ 2*((1+A)^2 * a) + 2*A^2*a := by gcongr
      _ ≤ C*a := by simp only [C]; nlinarith
      _ ≤ η := haC
  filter_upwards [j5, good_ae hf n] with X hX hG r hr' B v hs e he x hx
  have hr0 : 0 < r := hε1.trans_le hr'.1
  obtain ⟨D, M', hD, hD1, hM', hM3, hall⟩ := hall (a := r) ⟨hr0, by
    linarith [hr'.2, (show 0 < u from hu)]⟩
  have hMM : M' ≤ M := by
    rw [le_div_iff₀ ht]
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) ha.le ?_
    rw [mul_comm, mul_pow, sixth_cube]
    calc √(n:ℝ) * M'^3 ≤ √(n:ℝ) * (a^3/c * hi n) := by
          gcongr; exact hM3.trans (mul_le_mul_of_nonneg_left hr'.2 (by positivity))
      _ = a^3/c * (hi n * √(n:ℝ)) := by ring
      _ ≤ a^3/c * c := by gcongr
      _ = a^3 := by field_simp
  have hnoise (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : noise f X r z ≤ noise f X (lo n) z :=
    noise_anti hf hG.1 hz hε2 hr'.1
  have hx01 : x ∈ Icc (0:ℝ) 1 :=
    ⟨(hs.part.proper e he).1.trans hx.1, hx.2.trans (hs.part.proper e he).2.2⟩
  have hZB {h : ℝ} (hh : 0 < h) := hall hs hG.2 hn
    (sample_noisy hf hG.1 (hε2.trans_le hr'.1) hh (modulus_spec hf hh.le)) hh e he x hx
  constructor
  · -- the uniform bound, with h = n^{-1/3}
    have hloc (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : modulus f (1/cube n) z +
        farNoise f X (1/cube n) z + noise f X r z ≤ ω + J n X := by
      have h1 := hX z hz
      rw [cube_inv] at h1
      have h3 := hnoise z hz
      have h2 : modulus f (1/cube n) z ≤ ω :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hosc z hz) hh.le)
      linarith
    have hR : noise f X r x ≤ J n X := by
      have h3 := hnoise x hx01
      have h1 := hX x hx01
      have h2 : 0 ≤ farNoise f X ((n:ℝ)^(-(1/3):ℝ)) x := farNoise_nonneg
      linarith
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have hJ0 := j2 X
    rcases hZB hh with h1 | ⟨q, -, h1, -⟩
    · refine h1.trans ((hloc x hx01).trans ?_)
      simp only [b, A]; nlinarith [mul_nonneg hN0 hω0, mul_nonneg hN0 hJ0, hMM]
    · refine h1.trans ?_
      have h2 : ∑ d ∈ D, (modulus f (1/cube n) d + farNoise f X (1/cube n) d + noise f X r d) ≤
          N * (ω + J n X) := by
        refine (Finset.sum_le_card_nsmul D _ _ fun d hd => hloc d (hD1 hd)).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity)
      simp only [b, A]; nlinarith [mul_nonneg hN0 hω0, mul_nonneg hN0 hJ0, hMM]
  · intro h hh
    refine (hZB hh).imp (fun h1 => ?_) fun ⟨q, hq, _, h1⟩ => ⟨q, hq, ?_⟩
    · linarith [hnoise x hx01]
    · linarith [hr'.2]

end OracleCount.TautString

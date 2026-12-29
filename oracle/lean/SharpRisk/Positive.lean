module

public import SharpRisk.LinearBlock
public import SharpRisk.LowerParts
public import SharpRisk.MassVar
public import SharpRisk.UpperBound
public import SharpRisk.Window

/-! # The risk of the linear density is at least of order n^{-2/3}

The count error of a block is large with a probability that does not depend on n, by its second
and fourth moments. The bound for one block is a random variable that does not depend on the
partition, so the blocks can be added before taking the infimum. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

/-- A lower bound for the indicator of the good event, linear in the variables with known moments.
It is at most one, and at most zero outside the good event. -/
theorem bracket {W K K₁ K₂ L : ℝ} (hL : 0 < L) (hK : W^2 ≤ K) (h1 : 0 ≤ K₁) (h2 : 0 ≤ K₂) :
    (W - 1/4 - K/L)/L - (K₁ + K₂) ≤ 1 ∧
      (0 < (W - 1/4 - K/L)/L - (K₁ + K₂) → 1/4 ≤ W ∧ K₁ ≤ 1 ∧ K₂ ≤ 1) := by
  have h3 : W^2/L ≤ K/L := div_le_div_of_nonneg_right hK hL.le
  have h4 : W - W^2/L ≤ L := by
    have : 0 ≤ (W - L)^2/L + W^2/L + L := by positivity
    have e : (W - L)^2/L + W^2/L + L = 2*(W^2/L - W + L) := by field_simp; ring
    linarith
  have h5 : (W - 1/4 - K/L)/L ≤ 1 := by rw [div_le_one hL]; linarith
  refine ⟨by linarith, fun h => ⟨?_, by linarith, by linarith⟩⟩
  by_contra! h6
  have h7 : 0 ≤ W^2/L := by positivity
  have : (W - 1/4 - K/L)/L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  linarith

/-- One block: a random lower bound for the loss of all partitions, with mean bounded below. -/
theorem lin_block_bounded : ∃ κ θ : ℝ, 0 < κ ∧ 0 < θ ∧ ∀ n : ℕ, 2 ≤ n → ∀ z H : ℝ, 0 ≤ z → 0 < H →
    z + H ≤ 1 → 3*H ≤ 1 → 1/8 ≤ n*H^3 → 1 ≤ θ*(n*H) →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw lin) n) ∧
      κ ≤ ∫ X, Z X ∂iidLaw (densLaw lin) n ∧
      ∀ᵐ X ∂iidLaw (densLaw lin) n, Z X ≤ 1 ∧ ∀ B, FreePartition B →
        Z X ≤ n * ∫ x in z..z+H, (histogram X B x - lin x)^2 := by
  obtain ⟨M, hM, hw⟩ := window_pairs
  let θ : ℝ := 1/(12288*M)
  have hM0 : 0 < M := by linarith
  have hθ : 0 < θ := by positivity
  have hθ2 : θ < 1/3 := by
    refine (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr ?_
    linarith
  have hθ1 : θ < 1/2 := by linarith
  refine ⟨θ^3/96 * (1/(512*M)), 3*θ/2, by positivity, by positivity,
    fun n hn z H hz hH hzH hH3 hnH hθn => ?_⟩
  have hD := lin_dens
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have := hD.prob
  have hθH : 0 < θ*H := by positivity
  have hθH1 : θ*H < H/2 := by nlinarith
  set P := iidLaw (densLaw lin) n
  have hp := lin_mass hz (show z ≤ z+H by linarith) hzH
  have hp1 := lin_mass hz (show z ≤ z+θ*H by linarith) (show z+θ*H ≤ 1 by linarith)
  have hp2 := lin_mass (show 0 ≤ z+H-θ*H by linarith) (show z+H-θ*H ≤ z+H by linarith) hzH
  rw [add_sub_cancel_left] at hp hp1
  rw [sub_sub_cancel] at hp2
  obtain ⟨K, -, -, hKi, hKe, hKb⟩ := hw lin _ hD n hn z (z+H) hz (by linarith) hzH (by linarith)
  obtain ⟨K₁, -, hK₁, hK₁i, hK₁e, hK₁b⟩ := hw lin _ hD n hn z (z+θ*H) hz (by linarith)
    (by linarith) (by nlinarith)
  obtain ⟨K₂, -, hK₂, hK₂i, hK₂e, hK₂b⟩ := hw lin _ hD n hn (z+H-θ*H) (z+H) (by linarith)
    (by linarith) hzH (by nlinarith)
  have hv := mass_var_eq hD (show 0 < n by omega) hz (show z ≤ z+H by linarith) hzH
  have hvi := (hD.mass_var (show 0 < n by omega) hz (show z ≤ z+H by linarith) hzH).1
  set p := prim lin (z+H) - prim lin z
  set p₁ := prim lin (z+θ*H) - prim lin z
  set p₂ := prim lin (z+H) - prim lin (z+H-θ*H)
  set A := (n:ℝ)*p with hAd
  have hp0 : 0 < p := by linarith
  have hA : n*(H/2) ≤ A := mul_le_mul_of_nonneg_left hp.1 hn'.le
  have hθA : 1 ≤ 3*θ*A := by
    have := mul_le_mul_of_nonneg_left hA (show 0 ≤ 3*θ by positivity)
    linarith
  have hA0 : 0 < A := mul_pos hn' hp0
  have hA1 : 1 ≤ A := by linarith [mul_le_mul_of_nonneg_right hθ2.le hA0.le]
  let L := 32*M
  have hL : 0 < L := by positivity
  let W (X : Fin n → ℝ) := (n*massErr lin X z (z+H))^2/A
  let br (X : Fin n → ℝ) := (W X - 1/4 - K X/A^2/L)/L - (4096/A^2*K₁ X + 4096/A^2*K₂ X)
  have hWi : Integrable W P := by
    refine (hvi.const_mul ((n:ℝ)^2/A)).congr (Eventually.of_forall fun X => ?_)
    simp only [W]; ring
  have hbi1 := (hWi.sub (integrable_const (1/4))).sub ((hKi.div_const (A^2)).div_const L)
  have hbi2 := (hK₁i.const_mul (4096/A^2)).add (hK₂i.const_mul (4096/A^2))
  have hWe : 1/2 ≤ ∫ X, W X ∂P := by
    have e : ∫ X, W X ∂P = 1 - p := by
      have e1 : W = fun X => (n:ℝ)^2/A * massErr lin X z (z+H)^2 := by
        ext X; simp only [W]; ring
      rw [e1, integral_const_mul, hv, hAd]
      field_simp
    rw [e]; linarith
  have hKe' : ∫ X, K X ∂P ≤ 4*M*A^2 := by
    refine hKe.trans ?_
    have : (A+1)^2 ≤ 4*A^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this hM0.le]
  have hsmall {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 3/2*(θ*H)) : M*(n*q+1)^2 ≤ 36*θ^2*M*A^2 := by
    have h1 : n*q ≤ 3*θ*A := by
      have h2 := mul_le_mul_of_nonneg_left hq hn'.le
      have h3 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 3*θ by positivity)
      linarith
    have h2 : (n*q+1)^2 ≤ (6*θ*A)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have := mul_le_mul_of_nonneg_left h2 hM0.le
    linarith
  have hK₁e' := hK₁e.trans (hsmall (by linarith) hp1.2)
  have hK₂e' := hK₂e.trans (hsmall (by linarith) hp2.2)
  refine ⟨fun X => θ^3/96 * br X, (((hbi1.div_const L).sub hbi2).const_mul _), ?_, ?_⟩
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : ∫ X, br X ∂P = ((∫ X, W X ∂P) - 1/4 - (∫ X, K X ∂P)/A^2/L)/L -
        (4096/A^2*(∫ X, K₁ X ∂P) + 4096/A^2*(∫ X, K₂ X ∂P)) := by
      have e1 := integral_sub (hbi1.div_const L) hbi2
      have e2 := integral_sub (hWi.sub (integrable_const (1/4))) ((hKi.div_const (A^2)).div_const L)
      have e3 := integral_sub hWi (integrable_const (μ := P) (1/4:ℝ))
      have e4 := integral_add (hK₁i.const_mul (4096/A^2)) (hK₂i.const_mul (4096/A^2))
      simp only [Pi.sub_apply, Pi.add_apply, integral_div, integral_const_mul, integral_const,
        probReal_univ, one_smul] at e1 e2 e3 e4
      rw [e4, e2, e3] at e1
      exact e1
    rw [e]
    have h1 : (∫ X, K X ∂P)/A^2/L ≤ 1/8 := by
      rw [div_div, div_le_iff₀ (by positivity)]; simp only [L]; linarith
    have h2 : 1/(256*M) ≤ ((∫ X, W X ∂P) - 1/4 - (∫ X, K X ∂P)/A^2/L)/L := by
      rw [le_div_iff₀ hL]
      have : 1/(256*M)*L = 1/8 := by simp only [L]; field_simp; norm_num
      linarith
    have h3 {k : ℝ} (hk : k ≤ 36*θ^2*M*A^2) : 4096/A^2*k ≤ 1/(1024*M) := by
      refine (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq ?_
      simp only [θ]; field_simp; norm_num
    have h4 : 1/(256*M) = 1/(512*M) + (1/(1024*M) + 1/(1024*M)) := by field_simp; norm_num
    linarith [h3 hK₁e', h3 hK₂e']
  · filter_upwards [hKb, hK₁b, hK₂b, hD.reg n] with X h h1 h2 hr
    have hb := bracket (W := W X) (K := K X/A^2) (K₁ := 4096/A^2*K₁ X) (K₂ := 4096/A^2*K₂ X) hL
      (by
        have := h z (z+H) le_rfl (by linarith) le_rfl
        simp only [W]
        rw [div_pow, ← pow_mul]
        exact div_le_div_of_nonneg_right this (by positivity))
      (mul_nonneg (by positivity) (hK₁ X)) (mul_nonneg (by positivity) (hK₂ X))
    constructor
    · exact (mul_le_of_le_one_right (by positivity : 0 ≤ θ^3/96) hb.1).trans
        (by linarith [pow_le_one₀ hθ.le (by linarith : θ ≤ 1) (n := 3)])
    intro B hB
    have hI : 0 ≤ (n:ℝ) * ∫ x in z..z+H, (histogram X B x - lin x)^2 :=
      mul_nonneg hn'.le (intervalIntegral.integral_nonneg_of_forall (by linarith)
        fun _ => sq_nonneg _)
    change θ^3/96 * br X ≤ _
    have hθ3 : 0 ≤ θ^3/96 := by positivity
    rcases le_or_gt (br X) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hθ3 h0).trans hI
    · obtain ⟨g0, g1, g2⟩ := hb.2 h0
      refine (mul_le_of_le_one_right hθ3 hb.1).trans ?_
      have hsm {k : ℝ} (hk : 4096/A^2*k ≤ 1) : k ≤ A^2/4096 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hk; linarith
      refine good_block (show 0 < n by omega) (fun i => (hr.mem i).1.le) hB hz hH hzH hθ hθ1 hnH hA
        (fun s hs hs' => (h1 z s le_rfl hs hs').trans (hsm g1))
        (fun t ht ht' => (h2 t (z+H) ht ht' le_rfl).trans (hsm g2)) ?_
      simp only [W] at g0
      rw [le_div_iff₀ hA0] at g0
      linarith

/-- One block: a random lower bound for the loss of all partitions, with mean bounded below. -/
theorem lin_block : ∃ κ θ : ℝ, 0 < κ ∧ 0 < θ ∧ ∀ n : ℕ, 2 ≤ n → ∀ z H : ℝ, 0 ≤ z → 0 < H →
    z + H ≤ 1 → 3*H ≤ 1 → 1/8 ≤ n*H^3 → 1 ≤ θ*(n*H) →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw lin) n) ∧
      κ ≤ ∫ X, Z X ∂iidLaw (densLaw lin) n ∧
      ∀ᵐ X ∂iidLaw (densLaw lin) n, ∀ B, FreePartition B →
        Z X ≤ n * ∫ x in z..z+H, (histogram X B x - lin x)^2 := by
  obtain ⟨κ,θ,hκ,hθ,h⟩ := lin_block_bounded
  refine ⟨κ,θ,hκ,hθ, fun n hn z H hz hH hzH h3 h8 ht => ?_⟩
  obtain ⟨Z,hi,he,hb⟩ := h n hn z H hz hH hzH h3 h8 ht
  exact ⟨Z,hi,he,hb.mono fun _ hx => hx.2⟩

/-- Retain a bounded witness before integrating. This permits transfer to
forward KL without assuming a second moment for the selected loss. -/
theorem linear_witness : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ W : (Fin n → ℝ) → ℝ, Integrable W (iidLaw (densLaw lin) n) ∧
      c * (n:ℝ)^(1/3:ℝ) ≤ (∫ X, W X ∂iidLaw (densLaw lin) n) ∧
      ∀ᵐ X ∂iidLaw (densLaw lin) n, W X ≤ 2*(n:ℝ)^(1/3:ℝ) ∧
        W X ≤ n * oracleLoss lin X := by
  obtain ⟨κ, θ, hκ, hθ, h⟩ := lin_block_bounded
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [eventually_ge_atTop 2, cbrt_tendsto.eventually_ge_atTop 3,
    cbrt_tendsto.eventually_ge_atTop (2/θ)] with n hn ht3 htθ
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hc : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  set t := (n:ℝ)^(1/3:ℝ)
  have ht : 0 < t := by linarith
  let N := ⌈t⌉₊
  have hN1 : t ≤ N := Nat.le_ceil t
  have hN2 : (N:ℝ) ≤ 2*t := by linarith [Nat.ceil_lt_add_one ht.le]
  have hN' : (0:ℝ) < N := by linarith
  have hN : 0 < N := by exact_mod_cast hN'
  have hH3 : 3*(1/(N:ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hN']; linarith
  have hnH : 1/8 ≤ (n:ℝ)*(1/N)^3 := by
    have h1 : (N:ℝ)^3 ≤ (2*t)^3 := pow_le_pow_left₀ hN'.le hN2 3
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity), hc]
    linarith
  have hθn : 1 ≤ θ*(n*(1/N)) := by
    rw [div_le_iff₀ hθ] at htθ
    rw [mul_one_div, ← mul_div_assoc, le_div_iff₀ hN', hc]
    nlinarith [mul_le_mul_of_nonneg_right htθ (sq_nonneg t)]
  have hcell (J : ℕ) (hJ : J < N) : (J:ℝ)/N + 1/N ≤ 1 := by
    rw [← add_div, div_le_one hN']; exact_mod_cast hJ
  have h1 := fun J (hJ : J < N) => h n hn (J/N) (1/N) (by positivity) (by positivity) (hcell J hJ)
    hH3 hnH hθn
  choose! Z hZi hZe hZb using h1
  have hD := lin_dens
  have := hD.prob
  have hZi' : ∀ J ∈ Finset.range N, Integrable (Z J) (iidLaw (densLaw lin) n) := fun J hJ =>
    hZi J (Finset.mem_range.mp hJ)
  have hae : ∀ᵐ X ∂iidLaw (densLaw lin) n, ∀ J < N, Z J X ≤ 1 ∧ ∀ B, FreePartition B →
      Z J X ≤ n * ∫ x in (J:ℝ)/N..(J:ℝ)/N+1/N, (histogram X B x - lin x)^2 :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hZb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  have hle : ∀ᵐ X ∂iidLaw (densLaw lin) n,
      ∑ J ∈ Finset.range N, Z J X ≤ n * oracleLoss lin X := by
    filter_upwards [hae] with X hX
    have hne : Nonempty {C : Bins // FreePartition C} :=
      ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
    rw [← div_le_iff₀' hn']
    refine le_ciInf fun B => ?_
    rw [div_le_iff₀' hn']
    refine (Finset.sum_le_sum fun J hJ => (hX J (Finset.mem_range.mp hJ)).2 B B.property).trans_eq ?_
    simp_rw [← add_div]
    rw [← Finset.mul_sum, sum_blocks hN (err_int B.property le_rfl zero_le_one le_rfl).2]
    rfl
  refine ⟨fun X => ∑ J ∈ Finset.range N, Z J X, integrable_finsetSum _ hZi', ?_, ?_⟩
  · rw [integral_finsetSum _ hZi']
    have h3 := Finset.card_nsmul_le_sum _ _ _ fun J hJ => hZe J (Finset.mem_range.mp hJ)
    rw [Finset.card_range, nsmul_eq_mul] at h3
    linarith [mul_le_mul_of_nonneg_right hN1 hκ.le]
  · filter_upwards [hae, hle] with X hX hb
    refine ⟨?_, hb⟩
    have hu := Finset.sum_le_sum (s := Finset.range N)
      (fun J hJ => (hX J (Finset.mem_range.mp hJ)).1)
    exact hu.trans (by simpa using hN2 : (∑ _J ∈ Finset.range N, (1:ℝ)) ≤ 2*t)

/-- **Crude lower bound** for the linear density. -/
theorem linear_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss density X ∂sampleLaw density n := by
  obtain ⟨c,hc,h⟩ := linear_witness
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
  obtain ⟨W,hi,he,hb⟩ := hn
  have hw := integral_mono_ae hi ((ext_integrable density_h1 n hn1).const_mul (n:ℝ))
    (hb.mono fun _ hx => hx.2)
  rw [integral_const_mul] at hw
  have hp : 0 < n := hn1
  rw [← ext_risk density_h1, scaled_eq hp, le_div_iff₀ (by positivity)]
  exact he.trans hw

end OracleCount.SharpRisk

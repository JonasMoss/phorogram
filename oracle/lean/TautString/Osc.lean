module

public import TautString.Local
public import SharpRisk.Window

/-! # The empirical distribution function inside the cells

`osc_bound`: on a mesh of width 1/l in the scale of `Local.lean`, the centered empirical
distribution function moves by at most η inside each of the 2Kl cells, up to probability C/l.
The bound comes from `window_pairs`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {x θ lam : ℝ} {K l n : ℕ} {X : Fin n → ℝ}

/-- `leftCDF` just right of z is `upCdf` at z. -/
theorem left_eventually (X : Fin n → ℝ) (z : ℝ) : ∀ᶠ r in 𝓝[>] z, leftCDF X r = upCdf X z := by
  have h : ∀ᶠ r in 𝓝[>] z, ∀ i, z < X i → r ≤ X i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : z < X i
    · filter_upwards [Ioo_mem_nhdsGT hi] with r hr _ using hr.2.le
    · exact Eventually.of_forall fun r hr => absurd hr hi
  filter_upwards [h, self_mem_nhdsWithin] with r hr hzr
  rw [leftCDF, upCdf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : X i ≤ z
  · rw [ite_eq_left hi, ite_eq_left (hi.trans_lt hzr)]
  · rw [ite_eq_right hi, ite_eq_right (hr i (not_le.mp hi)).not_gt]

theorem left_eq {a : ℝ} (h : ∀ i, X i ≠ a) : leftCDF X a = upCdf X a := by
  rw [leftCDF, upCdf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h i
  simp only [le_iff_lt_or_eq, this, or_false]

/-- A bound for half-open intervals is a bound for the distribution function. -/
theorem cdf_of_pairs (hf : Continuous f) {p q c : ℝ} (hp : ∀ i, X i ≠ p) (hq : ∀ i, X i ≠ q)
    (h : ∀ l r, p ≤ l → l ≤ r → r ≤ q → (n * massErr f X l r)^4 ≤ c) :
    ∀ z ∈ Icc p q, (n * (upCdf X z - upCdf X p - (prim f z - prim f p)))^4 ≤ c := by
  intro z hz
  have e (r : ℝ) (hr : p ≤ r) (h1 : leftCDF X r = upCdf X z) :
      massErr f X p r = upCdf X z - upCdf X p - (prim f r - prim f p) := by
    rw [massErr, sampleMass_eq X hr, h1, left_eq hp]
  rcases hz.2.eq_or_lt with rfl | hzq
  · rw [← e z hz.1 (left_eq hq)]; exact h p z le_rfl hz.1 le_rfl
  · have h1 : Tendsto (fun r => (n * (upCdf X z - upCdf X p - (prim f r - prim f p)))^4) (𝓝[>] z)
        (𝓝 ((n * (upCdf X z - upCdf X p - (prim f z - prim f p)))^4)) := by
      have := prim_cont hf
      exact ((by fun_prop : Continuous fun r => ((n:ℝ) *
        (upCdf X z - upCdf X p - (prim f r - prim f p)))^4).tendsto z).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [left_eventually X z, Ioo_mem_nhdsGT hzq] with r h2 h3
    have hr : p ≤ r := hz.1.trans h3.1.le
    rw [← e r hr h2]
    exact h p r le_rfl hr h3.2.le

theorem ae_ne_point (hD : Dens f g) (n : ℕ) (a : ℝ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, X i ≠ a := by
  filter_upwards [ae_ne_time hD n (prim f a)] with X h i hi
  exact h i (by rw [hi])

/-- The sample is quiet inside the cells of the mesh. -/
def Calm (f : ℝ → ℝ) (X : Fin n → ℝ) (ρ η : ℝ) (z : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ j < m, ∀ y ∈ Icc (z j) (z (j+1)),
    |ρ * (upCdf X y - upCdf X (z j) - (prim f y - prim f (z j)))| ≤ η

/-- One cell. -/
theorem calm_cell {M : ℝ} (hM : ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
      (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M * (n * (prim f q - prim f p) + 1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^4 ≤ K X)
    (hD : Dens f g) (hn : 2 ≤ n) {p q ρ η : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hP : prim f q - prim f p ≤ 1/2) (hρ : 0 < ρ) (hη : 0 < η) :
    (iidLaw (densLaw f) n).real {X | ¬ ∀ y ∈ Icc p q,
      |ρ * (upCdf X y - upCdf X p - (prim f y - prim f p))| ≤ η} ≤
      M * (n * (prim f q - prim f p) + 1)^2 * (ρ/n)^4/η^4 := by
  have := hD.prob
  obtain ⟨W, hW1, hW2, hW3, hW4, hW5⟩ := hM f g hD n hn p q hp hpq hq hP
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let c : ℝ := (n*η/ρ)^4
  have hc : 0 < c := by positivity
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hW2) hW3 c
  have h2 : (iidLaw (densLaw f) n) {X | ¬ ∀ y ∈ Icc p q,
      |ρ * (upCdf X y - upCdf X p - (prim f y - prim f p))| ≤ η} ≤
      (iidLaw (densLaw f) n) {X | c ≤ W X} := by
    refine measure_mono_ae ?_
    filter_upwards [hW5, ae_ne_point hD n p, ae_ne_point hD n q] with X h3 h4 h5 h6
    have h6 : ¬ ∀ y ∈ Icc p q, |ρ * (upCdf X y - upCdf X p - (prim f y - prim f p))| ≤ η := h6
    push Not at h6
    obtain ⟨y, hy, h7⟩ := h6
    refine le_trans ?_ (cdf_of_pairs hD.cont h4 h5 h3 y hy)
    rw [abs_mul, abs_of_pos hρ] at h7
    have h8 : n*η/ρ ≤ |n * (upCdf X y - upCdf X p - (prim f y - prim f p))| := by
      rw [div_le_iff₀ hρ, abs_mul, abs_of_pos hn', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hn'.le
      linarith
    have h9 := pow_le_pow_left₀ (by positivity) h8 4
    rwa [Even.pow_abs (by decide : Even 4)] at h9
  have h3 : (iidLaw (densLaw f) n).real {X | ¬ ∀ y ∈ Icc p q,
      |ρ * (upCdf X y - upCdf X p - (prim f y - prim f p))| ≤ η} ≤
      (iidLaw (densLaw f) n).real {X | c ≤ W X} :=
    ENNReal.toReal_mono (measure_ne_top _ _) h2
  refine h3.trans ?_
  have h4 : (iidLaw (densLaw f) n).real {X | c ≤ W X} ≤
      M * (n * (prim f q - prim f p) + 1)^2 / c := by
    rw [le_div_iff₀ hc, mul_comm]; exact h1.trans hW4
  refine h4.trans_eq ?_
  simp only [c]; field_simp

/-- **Small moves inside the cells.** -/
theorem osc_bound : ∃ C : ℝ, 0 < C ∧ ∀ {f g : ℝ → ℝ} {x θ lam : ℝ}, Falls f g x θ lam →
    ∀ K l : ℕ, 0 < l → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      {X | ¬ Calm f X (rho θ lam n) η (mesh x lam (K*l) l n) (2*(K*l))} ≤ C*K/(l*η^4) := by
  obtain ⟨M, hM1, hM⟩ := window_pairs
  refine ⟨18*M, by linarith, fun {f g x θ lam} h K l hl η hη => ?_⟩
  have := h.dens.prob
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  set m := K*l
  have hfl : 0 < f x*lam := mul_pos h.pos h.len
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (2*m),
      cellProb f (mesh x lam m l n) j ≤ 1/2 ∧
      l*cube n*cellProb f (mesh x lam m l n) j ≤ 2*(f x*lam) :=
    (Finset.range (2*m)).eventually_all.mpr fun j _ =>
      ((h.cell_zero m l j).eventually_le_const (by norm_num)).and
        ((h.cell_tendsto m hl j).eventually_le_const (by linarith))
  have h2 : Tendsto (fun n => cube n ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp cube_atTop
  filter_upwards [h1, h.mesh_inside m l, eventually_ge_atTop 2,
    h2.eventually_ge_atTop (l/(f x*lam))] with n hn1 hn2 hn3 hn4
  have hn : 0 < n := by omega
  have hT := cube_pos hn
  have hmono := h.mesh_mono m l n
  have hsub : {X : Fin n → ℝ | ¬ Calm f X (rho θ lam n) η (mesh x lam m l n) (2*m)} ⊆
      ⋃ j ∈ Finset.range (2*m), {X | ¬ ∀ y ∈ Icc (mesh x lam m l n j) (mesh x lam m l n (j+1)),
        |rho θ lam n * (upCdf X y - upCdf X (mesh x lam m l n j) -
          (prim f y - prim f (mesh x lam m l n j)))| ≤ η} := by
    intro X hX
    have hX : ¬ Calm f X (rho θ lam n) η (mesh x lam m l n) (2*m) := hX
    unfold Calm at hX
    push Not at hX
    obtain ⟨j, hj, y, hy, h3⟩ := hX
    simp only [mem_iUnion]
    refine ⟨j, Finset.mem_range.mpr hj, fun h4 => ?_⟩
    exact absurd (h4 y hy) (not_le.mpr h3)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hρ : 0 < rho θ lam n := div_pos (by positivity) h.unit
  have key (j : ℕ) (hj : j ∈ Finset.range (2*m)) : (iidLaw (densLaw f) n).real
      {X | ¬ ∀ y ∈ Icc (mesh x lam m l n j) (mesh x lam m l n (j+1)),
        |rho θ lam n * (upCdf X y - upCdf X (mesh x lam m l n j) -
          (prim f y - prim f (mesh x lam m l n j)))| ≤ η} ≤ 9*M/(l^2*η^4) := by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨h3, h4⟩ := hn1 j hj
    refine (calm_cell hM h.dens hn3 (hn2.1.trans (hmono (Nat.zero_le j))) (hmono (Nat.le_succ j))
      ((hmono (by omega : j+1 ≤ 2*m)).trans hn2.2) h3 hρ hη).trans ?_
    set p := prim f (mesh x lam m l n (j+1)) - prim f (mesh x lam m l n j)
    have hp0 : 0 ≤ p := sub_nonneg.mpr (h.dens.mono (hmono (Nat.le_succ j)))
    have h4 : l*cube n*p ≤ 2*(f x*lam) := h4
    have h5 : n*p + 1 ≤ 3*(f x*lam)*cube n^2/l := by
      rw [le_div_iff₀ hl', ← cube_pow n]
      rw [div_le_iff₀ hfl] at hn4
      have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (cube n))
      linarith
    have e : (rho θ lam n/n)^4 = 1/((f x*lam)^2*cube n^4) := by
      have h6 := h.unit_sq
      have h7 := h.unit
      rw [rho, ← cube_pow n, ← h6]; field_simp
    rw [e]
    have h6 : 0 ≤ n*p + 1 := by positivity
    calc _ ≤ M*(3*(f x*lam)*cube n^2/l)^2*(1/((f x*lam)^2*cube n^4))/η^4 := by gcongr
      _ = _ := by
        have := h.pos.ne'
        have := h.len.ne'
        field_simp; norm_num
  refine (Finset.sum_le_sum key).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [m]; push_cast; field_simp; ring

end OracleCount.TautString

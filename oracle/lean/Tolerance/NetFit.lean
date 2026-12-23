module

public import Tolerance.Net
public import Tolerance.Local
import Mathlib.Tactic

/-! # The net for the fitted curves of a sample

`net_fit` applies `net_exists` to the centered fitted count on an interval where f is positive. The
unit of height is √(n h), and the size of the net is εY with Y = √(T/h). -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk SharpCount Threshold

variable {f g u : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T lo hi l r : ℝ}

theorem energy_mul {E : ℝ} (hu : HasEnergyOn u l r E) (c : ℝ) :
    HasEnergyOn (fun t => c*u t) l r (c^2*E) := by
  refine ⟨mul_nonneg (sq_nonneg _) hu.nonneg, fun {ι} _ s t h => ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hu.bound h) (sq_nonneg c))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Without a knot the fitted count is affine in the position. -/
theorem fit_affine (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) {y z : ℝ} (hy : 0 ≤ y) (hyz : y < z)
    (hz : z ≤ 1) (hk : ∀ e ∈ endsOf B, e ∉ Ioo y z) :
    ∃ α β : ℝ, ∀ x ∈ Icc y z, (∫ t in (0:ℝ)..x, histogram X B t) = α + β*x := by
  obtain ⟨e, he, h1⟩ := hB.covers y ⟨hy, hyz.trans_le hz⟩
  have h2 : z ≤ e.2 := by
    by_contra! h
    exact hk e.2 (snd_endsOf he) ⟨h1.2, h⟩
  obtain ⟨α, β, h3⟩ : ∃ α β : ℝ, ∀ x, fittedCDF X e.1 e.2 x = α + β*x := by
    refine ⟨leftCDF X e.1 - sampleHeight X e.1 e.2*e.1, sampleHeight X e.1 e.2, fun x => ?_⟩
    unfold fittedCDF; ring
  exact ⟨α, β, fun x hx => by
    rw [hB.integral_eq_fittedCDF hX he ⟨h1.1.trans hx.1, hx.2.trans h2⟩, h3]⟩

theorem hist_unit (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..y, histogram X B t) ∈ Icc (0:ℝ) 1 := by
  have hi (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (histogram X B) volume a b := by
    refine (hB.histogram_integrable X).mono_set ?_
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hb
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 : (∫ t in (0:ℝ)..1, histogram X B t) = leftCDF X 1 :=
    hB.at_knot hX h1 fun e he _ => (hB.proper e he).2.2
  have h3 : leftCDF X 1 ≤ 1 := by
    unfold leftCDF
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => by split_ifs <;> norm_num).trans ?_
    simp
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hi 0 y h0 hy) (hi y 1 hy h1)
  have h5 : 0 ≤ ∫ t in y..1, histogram X B t :=
    intervalIntegral.integral_nonneg hy.2 fun t _ => histogram_nonneg hB t
  exact ⟨intervalIntegral.integral_nonneg hy.1 fun t _ => histogram_nonneg hB t, by linarith⟩

/-- **The net for a sample.** -/
theorem net_fit {Λ lo ε : ℝ} (hΛ : 0 ≤ Λ) (hlo : 0 < lo) (hε : 0 < ε) :
    ∃ θ Y₀ : ℝ, 0 < θ ∧ 1 ≤ Y₀ ∧ ∀ {f g : ℝ → ℝ} {hi l r : ℝ}, Dens f g → Spot f lo hi l r →
    ∀ (n : ℕ) (T h s : ℝ), 0 < T → (n:ℝ) = T^3 → 0 < h → s = √(n*h) → 1 ≤ s → Y₀ ≤ √(T/h) →
    ∃ (ι : Type) (_ : Countable ι) (V : ι → ℝ → ℝ) (W : ι → ℝ≥0∞), ∑' i, W i ≤ 1 ∧
    ∀ (X : Fin n → ℝ) (B : Bins), (∀ i, 0 ≤ X i) → FreePartition B →
      n*(∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*T → B.card ≤ θ*√(T/h) →
      ∃ i, (∀ y ∈ Icc l r, prim f y < prim f r → |fitAt f X B y - s*V i (prim f y)| ≤ 3/2*s) ∧
        ENNReal.ofReal (exp (-(ε*√(T/h) + log (36+4*(n:ℝ)^2)))) ≤ W i := by
  have hD0 : 0 ≤ Λ/lo := by positivity
  obtain ⟨θ, Y₀, hθ, hY₀, H⟩ := net_exists hD0 hε
  refine ⟨θ/2, Y₀, by positivity, hY₀, fun {f g hi l r} hD sp n T h s hT hn hh hs hs1 hY => ?_⟩
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = prim f r - prim f l := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]; exact sub_pos.mpr (hD.prim_lt sp.lt (.inl (sp.fpos (left_mem_Icc.mpr sp.lt.le))))
  have hu0 (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : prim f y ∈ Icc (0:ℝ) 1 := by
    rw [← hD.image]; exact mem_image_of_mem _ hy
  have hl01 := hu0 l ⟨sp.left, sp.lt.le.trans sp.right⟩
  have hr01 := hu0 r ⟨sp.left.trans sp.lt.le, sp.right⟩
  have hL1 : L ≤ 1 := by rw [hL]; linarith [hl01.1, hr01.2]
  have hs0 : 0 < s := by linarith
  have hs2 : s^2 = n*h := by rw [hs, Real.sq_sqrt (by positivity)]
  -- positions
  have hpos (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 1) : ∃ y ∈ Icc l r, prim f y = prim f l + L*σ := by
    refine intermediate_value_Icc sp.lt.le (prim_cont hD.cont).continuousOn ⟨?_, ?_⟩
    · have := mul_nonneg hL0.le hσ.1; linarith
    · have := mul_le_mul_of_nonneg_left hσ.2 hL0.le; linarith
  choose! ψ hψ hψt using hpos
  have hψm : StrictMonoOn ψ (Icc 0 1) := fun a ha b hb hab => by
    refine (hD.lt_iff (sp.fpos (hψ b hb))).mp ?_
    rw [hψt a ha, hψt b hb]
    have := mul_lt_mul_of_pos_left hab hL0; linarith
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((Λ/lo+1)*√(T/h)^2) (one_lt_two (α := ℝ))
  obtain ⟨ι, hι, V, W, hW, hV⟩ := H _ hY J hJ ψ (n*L/s) hψm
  refine ⟨ι, hι, fun i t => V i ((t - prim f l)/L), W, hW, fun X B hX hB hloss hcard => ?_⟩
  classical
  let u (σ : ℝ) : ℝ := fitAt f X B (ψ σ)/s
  let P : Finset ℝ := (endsOf B).image fun e => (prim f e - prim f l)/L
  have hen := interval_energy (X := X) hD sp hB hT hn hloss
  have hu : HasEnergyOn u 0 1 (Λ/lo*√(T/h)^2) := by
    rw [show prim f r = prim f l + L by rw [hL]; ring] at hen
    have h1 := energy_mul (hen.rescale hL0 0) (√n*√L/s)
    refine (h1.mono le_rfl le_rfl ?_).congr_on fun t ht => ?_
    · rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt hL0.le,
        hs2]
      have : n*L/(n*h)*(Λ/lo*T) = L*(Λ/lo*(T/h)) := by field_simp
      rw [this]
      exact mul_le_of_le_one_left (by positivity) hL1
    · have h2 := fit_curve (X := X) hD hB hT hn
        (Icc_subset_Icc sp.left sp.right (hψ t ht)) (sp.fpos (hψ t ht))
      simp only [u]
      rw [← h2, hψt t ht]
      have : 0 < √L := Real.sqrt_pos.mpr hL0
      field_simp
      ring
  have hP : (P.card:ℝ) ≤ θ*√(T/h) := by
    have h1 : P.card ≤ 2*B.card := Finset.card_image_le.trans (endsOf_card B)
    have h2 : (P.card:ℝ) ≤ 2*B.card := by exact_mod_cast h1
    linarith
  obtain ⟨i, hi1, hi2⟩ := hV u P hu hP fun a b ha hab hb hab' => by
    have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.le.trans hb⟩
    have hb' : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab.le, hb⟩
    obtain ⟨α, β, h1⟩ := fit_affine hB hX (sp.left.trans (hψ a ha').1) (hψm ha' hb' hab)
      ((hψ b hb').2.trans sp.right) fun e he h2 => by
        refine hab' _ (Finset.mem_image_of_mem _ he) ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hL0]
          have := (hD.lt_iff' (sp.fpos (hψ a ha'))).mpr h2.1
          rw [hψt a ha'] at this; linarith
        · rw [div_lt_iff₀ hL0]
          have := (hD.lt_iff (sp.fpos (hψ b hb'))).mpr h2.2
          rw [hψt b hb'] at this; linarith
    refine ⟨n*α/s - n*prim f l/s, n*β/s, fun t ht => ?_⟩
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
    simp only [u, fitAt]
    rw [h1 _ ⟨hψm.monotoneOn ha' ht' ht.1, hψm.monotoneOn ht' hb' ht.2⟩, hψt t ht']
    ring
  refine ⟨i, fun y hy hyr => ?_, le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) hi2⟩
  · have ht0 : 0 ≤ (prim f y - prim f l)/L := div_nonneg (sub_nonneg.mpr (hD.mono hy.1)) hL0.le
    have ht1 : (prim f y - prim f l)/L < 1 := by rw [div_lt_one hL0]; linarith
    have h1 := hi1 _ ⟨ht0, ht1⟩
    have h2 : ψ ((prim f y - prim f l)/L) = y := by
      have h3 := hψt _ ⟨ht0, ht1.le⟩
      rw [mul_div_cancel₀ _ hL0.ne', add_sub_cancel] at h3
      have h4 := hψ _ ⟨ht0, ht1.le⟩
      rcases lt_trichotomy (ψ ((prim f y - prim f l)/L)) y with h5 | h5 | h5
      · exact absurd h3 ((hD.lt_iff (sp.fpos hy)).mpr h5).ne
      · exact h5
      · exact absurd h3 ((hD.lt_iff' (sp.fpos hy)).mpr h5).ne'
    simp only [u] at h1
    rw [h2] at h1
    have h3 : fitAt f X B y - s*V i ((prim f y - prim f l)/L) =
        s*(fitAt f X B y/s - V i ((prim f y - prim f l)/L)) := by field_simp
    rw [h3, abs_mul, abs_of_pos hs0]
    linarith [mul_le_mul_of_nonneg_left h1 hs0.le]
  · have h0 : ψ 0 ∈ Icc l r := hψ 0 (left_mem_Icc.mpr zero_le_one)
    have h1 : ψ 0 ∈ Icc (0:ℝ) 1 := Icc_subset_Icc sp.left sp.right h0
    have h2 := hist_unit (X := X) hB hX h1
    have h3 := hu0 _ h1
    have h4 : |fitAt f X B (ψ 0)| ≤ n := by
      unfold fitAt
      rw [abs_mul, abs_of_pos hn0]
      refine mul_le_of_le_one_right hn0.le (abs_le.mpr ⟨?_, ?_⟩) <;>
        linarith [h2.1, h2.2, h3.1, h3.2]
    have h5 : u 0^2 ≤ (n:ℝ)^2 := by
      simp only [u]
      rw [div_pow, ← sq_abs (fitAt _ _ _ _)]
      refine (div_le_self (sq_nonneg _) (one_le_pow₀ hs1)).trans ?_
      gcongr
    have h6 : log (36+4*u 0^2) ≤ log (36+4*(n:ℝ)^2) := Real.log_le_log (by positivity) (by linarith)
    linarith

end OracleCount.Tolerance

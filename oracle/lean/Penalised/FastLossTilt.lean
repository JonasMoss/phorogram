module
public import Penalised.FastResponseSecant
public import Penalised.Price
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! The auxiliary charge is the sum of the projection and sampling
parts of the loss. The first-order discrepancy in the noise-square
coefficient cancels after Brownian dilation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LossTilt
open Real Set Filter Topology MeasureTheory LongResponse

variable {L p v k K M : ℝ}

/-- The ratio of the new reference length to the original one. -/
def spacing (L p v k : ℝ) := Price.root (p/2) (L+v*k)

/-- Coefficient multiplying the noise square in normalised units. -/
def q (L p v k : ℝ) := (1-v*k/L)/p

theorem spacing_cube (hp : 0 < p) (hc : 0 < L+v*k) :
    spacing L p v k ^ 3 = p/(L+v*k) := by
  unfold spacing
  rw [Price.root_cube (by positivity) hc]
  ring

theorem clock_sq (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) :
    clock L p (v*k) ^ 2 = L / ((L+v*k)*p) := by
  unfold clock
  exact sq_sqrt (by positivity)

theorem clock_scale (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) :
    √L * √(spacing L p v k ^ 3) = p * clock L p (v*k) := by
  rw [spacing_cube hp hc]
  have h : 0 ≤ clock L p (v*k) := sqrt_nonneg _
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt hL.le,sq_sqrt (by positivity),clock_sq hL hp hc]
  field_simp

/-- B is the sum of cubic costs, N the count, X the linear Brownian
term and Q the sum of noise squares. Dilation multiplies B by t³ and
X by √(t³), leaving N and Q unchanged. -/
theorem dilation (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) (B N X Q : ℝ) :
    let t := spacing L p v k
    (L * (t^3 * B) + p*N - √L * (√(t^3) * X) - Q) +
      v*k * (t^3 * B + Q/L) =
      p * (B + N - clock L p (v*k) * X - q L p v k * Q) := by
  dsimp only
  rw [← mul_assoc (√L),clock_scale hL hp hc,spacing_cube hp hc,q]
  field_simp
  ring

/-- The signed coefficient identity in equation (5) of the loss-tilt draft. -/
theorem q_gap (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) :
    q L p v k - clock L p (v*k) ^ 2 = -(v*k/L)^2 / (p*(1+v*k/L)) := by
  have ha : 0 < 1+v*k/L := by
    rw [show 1+v*k/L = (L+v*k)/L by field_simp]
    positivity
  rw [clock_sq hL hp hc,q]
  field_simp
  ring

theorem gap_fraction (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) :
    clock L p (v*k) ^ 2 - q L p v k = (v*k)^2 / ((L+v*k)*L*p) := by
  rw [clock_sq hL hp hc,q]
  field_simp
  ring

private theorem range_bounds (hL : 0 < L) (hp : L/2 ≤ p) (hv : |v*k| ≤ L/2) :
    0 < p ∧ 0 < L+v*k ∧ 1/2 ≤ spacing L p v k := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  have h : 0 < p := by linarith
  have hc : 0 < L+v*k := by linarith
  refine ⟨h,hc,?_⟩
  by_contra! hh
  have ht := pow_lt_pow_left₀ hh
    (show 0 ≤ spacing L p v k from (Price.root_pos (by positivity) hc).le) (by decide : 3 ≠ 0)
  rw [spacing_cube h hc,div_lt_iff₀ hc] at ht
  linarith

theorem q_bound (hL : 0 < L) (hp : L/2 ≤ p) (hv : |v*k| ≤ L/2) (hk : |k| ≤ K) :
    clock L p (v*k) ^ 2 - q L p v k ∈ Icc 0 (4*v^2*K^2/L^3) := by
  obtain ⟨hp',hc,_⟩ := range_bounds hL hp hv
  rw [gap_fraction hL hp' hc]
  refine ⟨by positivity,?_⟩
  have h₁ : L/2 ≤ L+v*k := by linarith [(abs_le.mp hv).1]
  have h₂ : k^2 ≤ K^2 := by rw [← sq_abs k]; gcongr
  rw [mul_pow,show 4*v^2*K^2/L^3 = v^2*K^2 / (L/2*L*(L/2)) by ring]
  gcongr

/-- The contribution per original unit of length. U and Q are already
divided by the dilated horizon, with U = B + N − τX. The last argument
selects the noise coefficient. -/
def cost (L p v k U Q a : ℝ) := p / spacing L p v k * (U - a*Q)

theorem cost_gap (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) (U Q : ℝ) :
    cost L p v k U Q (q L p v k) - cost L p v k U Q (clock L p (v*k)^2) =
      (v*k)^2 / (spacing L p v k * (L+v*k) * L) * Q := by
  have h : 0 < spacing L p v k := Price.root_pos (by positivity) hc
  unfold cost
  rw [← mul_sub,sub_sub_sub_cancel_left,← sub_mul,gap_fraction hL hp hc]
  field_simp

theorem cost_bound (hL : 0 < L) (hp : L/2 ≤ p) (hv : |v*k| ≤ L/2)
    (hk : |k| ≤ K) (U : ℝ) {Q : ℝ} (hQ : Q ∈ Icc 0 M) :
    cost L p v k U Q (q L p v k) - cost L p v k U Q (clock L p (v*k)^2)
      ∈ Icc 0 (4*v^2*K^2/L^2 * M) := by
  obtain ⟨hp',hc,ht⟩ := range_bounds hL hp hv
  have ht' : 0 < spacing L p v k := by linarith
  have h₁ : L/2 ≤ L+v*k := by linarith [(abs_le.mp hv).1]
  have h₂ : k^2 ≤ K^2 := by rw [← sq_abs k]; gcongr
  rw [cost_gap hL hp' hc]
  refine ⟨mul_nonneg (by positivity) hQ.1,mul_le_mul ?_ hQ.2 hQ.1 (by positivity)⟩
  rw [mul_pow,show 4*v^2*K^2/L^2 = v^2*K^2 / (1/2*(L/2)*L) by ring]
  gcongr

variable {ι : Type*} [Nonempty ι]

/-- No attainment or continuity of the score over the index set is required. -/
theorem infimum_bound (hL : 0 < L) (hp : L/2 ≤ p) (hv : |v*k| ≤ L/2)
    (hk : |k| ≤ K) {U Q : ι → ℝ} (hQ : ∀ i, Q i ∈ Icc 0 M)
    (hB : BddBelow (range fun i => cost L p v k (U i) (Q i) (clock L p (v*k)^2))) :
    (⨅ i, cost L p v k (U i) (Q i) (q L p v k)) -
      (⨅ i, cost L p v k (U i) (Q i) (clock L p (v*k)^2))
        ∈ Icc 0 (4*v^2*K^2/L^2 * M) := by
  let f := fun i => cost L p v k (U i) (Q i) (q L p v k)
  let g := fun i => cost L p v k (U i) (Q i) (clock L p (v*k)^2)
  have h (i) : f i - g i ∈ Icc 0 (4*v^2*K^2/L^2 * M) :=
    cost_bound hL hp hv hk (U i) (hQ i)
  have hlow (i) : (⨅ j, g j) ≤ f i := (ciInf_le hB i).trans (sub_nonneg.mp (h i).1)
  have hF : BddBelow (range f) := ⟨_,by rintro _ ⟨i,rfl⟩; exact hlow i⟩
  refine ⟨sub_nonneg.mpr (le_ciInf hlow),?_⟩
  change (⨅ i, f i) - (⨅ i, g i) ≤ _
  rw [sub_le_comm]
  refine le_ciInf fun i => ?_
  exact sub_le_comm.mp ((sub_le_sub_right (ciInf_le hF i) _).trans (h i).2)


/-- The envelope M may depend on the path. Its expectation is the
only noise statistic needed in the bound on the expected pressure. -/
theorem expected_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hL : 0 < L) (hp : L/2 ≤ p) (hv : |v*k| ≤ L/2) (hk : |k| ≤ K)
    {U Q : Ω → ι → ℝ} {M : Ω → ℝ} (hi : Integrable M μ)
    (hQ : ∀ᵐ ω ∂μ, ∀ i, Q ω i ∈ Icc 0 (M ω))
    (hB : ∀ᵐ ω ∂μ,
      BddBelow (range fun i => cost L p v k (U ω i) (Q ω i) (clock L p (v*k)^2))) :
    let P := fun a ω => ⨅ i, cost L p v k (U ω i) (Q ω i) a
    Integrable (P (clock L p (v*k)^2)) μ → AEStronglyMeasurable (P (q L p v k)) μ →
      Integrable (P (q L p v k)) μ ∧
      (∫ ω, P (q L p v k) ω ∂μ) - (∫ ω, P (clock L p (v*k)^2) ω ∂μ)
        ∈ Icc 0 (4*v^2*K^2/L^2 * ∫ ω, M ω ∂μ) := by
  intro P hj hm
  let D := fun ω => P (q L p v k) ω - P (clock L p (v*k)^2) ω
  have hd : ∀ᵐ ω ∂μ, D ω ∈ Icc 0 (4*v^2*K^2/L^2 * M ω) := by
    filter_upwards [hQ,hB] with ω h₁ h₂
    exact infimum_bound hL hp hv hk h₁ h₂
  have hu := hi.const_mul (4*v^2*K^2/L^2)
  have hid : Integrable D μ := by
    refine Integrable.mono' hu (hm.sub hj.aestronglyMeasurable) ?_
    filter_upwards [hd] with ω h
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hif : Integrable (P (q L p v k)) μ := by
    convert hid.add hj using 1
    ext ω
    simp [D]
  refine ⟨hif,?_⟩
  rw [← integral_sub hif hj,← integral_const_mul]
  exact ⟨integral_nonneg_of_ae (hd.mono fun _ h => h.1),
    integral_mono_ae hid hu (hd.mono fun _ h => h.2)⟩

/-- Uniformly bounded mean envelopes and tilts of magnitude at most
one make the price correction negligible on the L-scaled risk scale. -/
theorem negligible {L v M D : ℕ → ℝ} {C : ℝ}
    (hL : Tendsto L atTop atTop) (hv : ∀ᶠ n in atTop, |v n| ≤ 1)
    (hM : ∀ᶠ n in atTop, M n ≤ C)
    (hd : ∀ᶠ n in atTop, D n ∈ Icc 0 (4*(v n)^2*K^2/(L n)^2 * M n)) :
    Tendsto (fun n => L n * D n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 4*K^2*|C|/L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hd,hL.eventually (eventually_ge_atTop 0)] with n h hn
    exact mul_nonneg hn h.1
  filter_upwards [hd,hv,hM,hL.eventually (eventually_gt_atTop 0)] with n h h₁ h₂ hn
  have hx : (v n)^2 * M n ≤ |C| := by
    rcases le_or_gt 0 (M n) with hp|hp
    · have hb : (v n)^2 ≤ 1 := by nlinarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]
      exact (mul_le_of_le_one_left hp hb).trans (h₂.trans (le_abs_self _))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hp.le).trans (abs_nonneg C)
  apply (mul_le_mul_of_nonneg_left h.2 hn.le).trans
  rw [show L n * (4*(v n)^2*K^2/L n^2 * M n) =
      4*K^2*((v n)^2*M n)/L n by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hn.le

end OracleCount.Penalised.Extreme.Fast.LossTilt

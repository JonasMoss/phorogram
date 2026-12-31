import BiasShare.Quantile
import SharpRisk.BlockLimit
import Mathlib.Tactic

/-! # The block comparison with weights on bias and noise

`weighted_compare` is the block comparison of `SharpRisk` for q² times the bias plus t² times the
noise. It follows from the comparison without weights. Let F be the distribution function of f and
F_n that of the sample. Then

  Φ = t F_n + (q-t) F + (1-q) x   and   F̃ = q F + (1-q) x

satisfy Φ - F̃ = t (F_n - F), and a histogram of f̃ = q f + 1 - q has q² times the bias of f. So the
weighted loss is the loss of a sample with distribution function Φ from f̃. Large samples have
nearly this distribution function, and the comparison holds for every sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.BiasShare
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {q t : ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- q² times the bias plus t² times the noise of the bin (l,r). -/
def cell (q t : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  q^2 * bias f l r + t^2 * (massErr f X l r^2/(r-l))

/-- The weighted loss of the histogram with bins B. -/
def lossW (q t : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ := ∑ e ∈ B, cell q t f X e.1 e.2

/-- The least weighted loss on block J with knots on the mesh. -/
def optW (q t : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J : ℕ) : ℝ :=
  opt (fun i j => cell q t f X (node N m J i) (node N m J j)) m

/-- The weights that a mixture of the sample and of densities can realise. -/
structure Allowed (f : ℝ → ℝ) (q t : ℝ) : Prop where
  q0 : 0 ≤ q
  q1 : q ≤ 1
  t0 : 0 ≤ t
  rest : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (q-t)*f x + (1-q)

/-- The density q f + 1 - q. -/
def flat (q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := q*f x + (1-q)

theorem flat_dens (hD : Dens f g) (h0 : 0 ≤ q) (h1 : q ≤ 1) : Dens (flat q f) (fun x => q*g x) where
  cont := (hD.cont.const_mul q).add continuous_const
  nonneg x := add_nonneg (mul_nonneg h0 (hD.nonneg x)) (by linarith)
  int a b := (hD.int a b).const_mul q
  sq a b := by simpa only [mul_pow] using (hD.sq a b).const_mul (q^2)
  ftc a b := by rw [intervalIntegral.integral_const_mul, ← hD.ftc]; unfold flat; ring
  mass := by
    unfold flat
    rw [intervalIntegral.integral_add ((hD.cont.const_mul q).intervalIntegrable _ _) (by simp),
      intervalIntegral.integral_const_mul, hD.mass]; simp

theorem flat_prim (hf : Continuous f) (r : ℝ) : prim (flat q f) r = q*prim f r + (1-q)*r := by
  unfold prim flat
  rw [intervalIntegral.integral_add ((hf.const_mul q).intervalIntegrable _ _) (by simp),
    intervalIntegral.integral_const_mul]; simp; ring

theorem flat_bias (hf : Continuous f) {l r : ℝ} (h : l < r) :
    bias (flat q f) l r = q^2 * bias f l r := by
  have hw : r-l ≠ 0 := (sub_pos.2 h).ne'
  unfold bias
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext x
  rw [flat_prim hf, flat_prim hf, flat]
  have : (q*prim f r + (1-q)*r - (q*prim f l + (1-q)*l))/(r-l) =
      q*((prim f r - prim f l)/(r-l)) + (1-q) := by field_simp; ring
  rw [this]; ring

/-- Samples whose count errors for q f + 1 - q are t times those of X, up to 2/m. -/
theorem exists_mixed (hD : Dens f g) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hn : 0 < n) (h : Allowed f q t)
    {m : ℕ} (hm : 0 < m) : ∃ Y : Fin m → ℝ, (∀ i, 0 ≤ Y i) ∧ ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 →
      |massErr (flat q f) Y l r - t*massErr f X l r| ≤ 2/m := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let ψ : ℝ → ℝ := fun r => (q-t)*prim f r + (1-q)*r
  let Φ : ℝ → ℝ := fun r => t*leftCDF X r + ψ r
  have c0 : leftCDF X 0 = 0 := by
    unfold leftCDF
    rw [Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt.2 (hX i).1), zero_div]
  have c1 : leftCDF X 1 = 1 := by
    unfold leftCDF
    rw [Finset.sum_congr rfl fun i _ => ite_eq_left (hX i).2]
    simp [hn']
  have hψ : Continuous ψ := by
    have : Continuous (prim f) := continuous_iff_continuousAt.2 fun x => (prim_deriv hD.cont x).continuousAt
    exact (this.const_mul _).add (continuous_id.const_mul _)
  have hψm : MonotoneOn ψ (Icc 0 1) := fun a ha b hb hab => by
    have e : ψ b - ψ a = ∫ x in a..b, ((q-t)*f x + (1-q)) := by
      rw [intervalIntegral.integral_add ((hD.cont.const_mul _).intervalIntegrable _ _) (by simp),
        intervalIntegral.integral_const_mul, ← prim_sub hD.cont]
      simp only [ψ, intervalIntegral.integral_const, smul_eq_mul]; ring
    have := intervalIntegral.integral_nonneg (μ := volume) hab
      fun x hx => h.rest x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    linarith
  obtain ⟨Y, h1, h2⟩ := exists_sample (Φ := Φ)
    (by simp only [Φ, ψ, c0, prim_zero]; ring) (by simp only [Φ, ψ, c1, hD.prim_one]; ring)
    (fun a ha b hb hab => add_le_add (mul_le_mul_of_nonneg_left (leftCDF_mono X hab) h.t0)
      (hψm ha hb hab)) (fun r hr v hv => by
      have e1 : ∀ᶠ s in 𝓝[<] r, leftCDF X s = leftCDF X r := by
        have : ∀ᶠ s in 𝓝[<] r, ∀ i, (X i < s ↔ X i < r) := by
          refine eventually_all.2 fun i => ?_
          by_cases hi : X i < r
          · filter_upwards [Ioo_mem_nhdsLT hi] with s hs
            exact ⟨fun _ => hi, fun _ => hs.1⟩
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact ⟨fun h => h.trans hs, fun h => absurd h hi⟩
        filter_upwards [this] with s hs
        simp only [leftCDF, hs]
      have e2 : Tendsto (fun s => t*leftCDF X r + ψ s) (𝓝[<] r) (𝓝 (t*leftCDF X r + ψ r)) :=
        ((hψ.tendsto r).mono_left nhdsWithin_le_nhds).const_add _
      obtain ⟨s, ⟨a1, a2⟩, a3⟩ := ((e1.and (e2.eventually_const_lt hv)).and
        (Ico_mem_nhdsLT hr.1)).exists
      exact ⟨s, a3, by simp only [Φ]; rwa [a1]⟩) hm
  refine ⟨Y, h1, fun l r hl hlr hr => ?_⟩
  have k1 := h2 l ⟨hl, hlr.trans hr⟩
  have k2 := h2 r ⟨hl.trans hlr, hr⟩
  have e : massErr (flat q f) Y l r - t*massErr f X l r =
      (leftCDF Y r - Φ r) - (leftCDF Y l - Φ l) := by
    unfold massErr
    rw [sampleMass_eq Y hlr, sampleMass_eq X hlr, flat_prim hD.cont, flat_prim hD.cont]
    simp only [Φ, ψ]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  calc _ ≤ 1/(m:ℝ) + 1/m := add_le_add k2 k1
    _ = _ := by ring

end OracleCount.BiasShare

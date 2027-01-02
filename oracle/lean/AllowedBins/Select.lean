module
public import AllowedBins.Noise
public import AllowedBins.Refine
public import AllowedBins.Squares
import Mathlib.Tactic

/-! The deterministic step. On a calm sample, a fit whose score minus price is nearly the best has
small loss and few bins. The two scores enter only through the two properties in `Fair`. -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised SharpRisk Penalised.Extreme.Fast.Bias

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C P : Bins} {a M K : ℝ}

/-- What is needed of a score `sc` (per observation). First, it is a constant b plus noise and
bias. Second, its gain from refining bins controls the gain of the square score, as long as no
height exceeds H. -/
structure Fair (f g : ℝ → ℝ) (X : Fin n → ℝ) (K₁ K₂ H : ℝ) (sc : Bins → ℝ) : Prop where
  near : ∃ b, ∀ (C : Bins) (R : ℝ × ℝ → ℝ) (h : ℝ), FreePartition C → Controls f X C R →
    (∀ c ∈ C, c.2-c.1 ≤ h) → |sc C - b| ≤ K₁*(noiseOf R C + h^2*slopeEnergy g)
  gain : ∀ B C : Bins, Refines C B → FreePartition B → FreePartition C →
    (∀ b ∈ B, sampleHeight X b.1 b.2 ≤ H) → (∀ c ∈ C, sampleHeight X c.1 c.2 ≤ H) →
    energy X C - energy X B ≤ K₂*(sc C - sc B)

theorem height_le (hf : Dens f g) (hfM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hC : FreePartition C)
    {R : ℝ × ℝ → ℝ} (hR : Controls f X C R) {q : ℝ} (hq : ∀ c ∈ C, 0 ≤ R c ∧ R c ≤ q*(c.2-c.1)) :
    ∀ c ∈ C, sampleHeight X c.1 c.2 ≤ M+q := by
  intro c hc
  have hw := sub_pos.2 (hC.proper c hc).2.1
  obtain ⟨z, hz, hz'⟩ := avg_attained hf.cont (hC.proper c hc)
  have h1 := hfM z ⟨(hC.proper c hc).1.trans hz.1.le, hz.2.le.trans (hC.proper c hc).2.2⟩
  have h2 := (le_abs_self _).trans ((hR c hc _ (right_mem_Icc.2 (hC.proper c hc).2.1.le)).trans (hq c hc).2)
  rw [hz', avg, div_le_iff₀ hw] at h1
  rw [sampleHeight, div_le_iff₀ hw]
  unfold massErr at h2
  linarith

theorem select (hf : Dens f g) (hfM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hn : 0 < n) (hK : 0 ≤ K)
    (hX : Calm f a M K X) {K₁ K₂ β price τ h₀ cB cP : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    {sc : Bins → ℝ} (hs : Fair f g X K₁ K₂ (M+heightError a M) sc)
    (hτ : 0 < τ) (hsτ : a*log n/n ≤ τ)
    (hB : FreePartition B) (hBs : ∀ e ∈ B, a*log n/n ≤ e.2-e.1)
    (hBc : B.card + variation B ≤ β*cB)
    (hP : FreePartition P) (hPs : ∀ e ∈ P, a*log n/n ≤ e.2-e.1)
    (hPc : P.card + variation P ≤ β*cP) (hPh : ∀ e ∈ P, e.2-e.1 ≤ h₀)
    (hbest : n*sc P - price*cP ≤ n*sc B - price*cB + 1)
    (hprice : 2*K*β*(1+K₁*K₂)*cB + cB ≤ 2*K₂*price*cB) :
    n*ise f X B + cB ≤ 8*(n*τ^2)*slopeEnergy g + 2*K*(1/τ+log n) +
      2*K₂*(K₁*(2*K*(1/τ+log n) + K*β*cP + (4*(n*τ^2)+n*h₀^2)*slopeEnergy g) + price*cP + 1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨C, hC, href, hcut, hCh⟩ := exists_cut hB hτ
  have self {Q : Bins} : Cut τ Q Q := fun c hc => ⟨c, hc, ⟨le_rfl, le_rfl⟩, .inl rfl⟩
  obtain ⟨R₁, r1, r2, r3⟩ := hX τ B C hτ ⟨hB, hBs, hsτ, hC, hcut⟩
  obtain ⟨R₂, p1, -, p3⟩ := hX τ P P hτ ⟨hP, hPs, hsτ, hP, self⟩
  obtain ⟨R₃, q1, q2, -⟩ := hX τ B B hτ ⟨hB, hBs, hsτ, hB, self⟩
  change n*noiseOf R₁ C ≤ _ at r3
  change n*noiseOf R₂ P ≤ _ at p3
  obtain ⟨b, hb⟩ := hs.near
  have u1 := (abs_le.1 (hb C R₁ (2*τ) hC r1 hCh)).2
  have u2 := (abs_le.1 (hb P R₂ h₀ hP p1 hPh)).1
  have u3 := hs.gain B C href hB hC (height_le hf hfM hB q1 q2) (height_le hf hfM hC r1 r2)
  have u4 := risk_refinement href hB hC hf.cont X
  have u5 := ise_le hf hC r1 hCh
  set E := slopeEnergy g
  set W := 1/τ+log n with hW
  have v1 : n*noiseOf R₁ C ≤ K*β*cB + K*W := by
    refine r3.trans ?_
    have := mul_le_mul_of_nonneg_left hBc hK
    linarith
  have v2 : n*noiseOf R₂ P ≤ K*β*cP + K*W := by
    refine p3.trans ?_
    have := mul_le_mul_of_nonneg_left hPc hK
    linarith
  have w1 : n*(sc C-sc B) ≤ K₁*(n*noiseOf R₁ C + n*noiseOf R₂ P + (4*(n*τ^2)+n*h₀^2)*E) +
      price*cP - price*cB + 1 := by
    have h1 : sc C - sc P ≤ K₁*(noiseOf R₁ C + (2*τ)^2*E) + K₁*(noiseOf R₂ P + h₀^2*E) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn'.le
    have h3 : (n:ℝ)*(K₁*(noiseOf R₁ C + (2*τ)^2*E) + K₁*(noiseOf R₂ P + h₀^2*E)) =
      K₁*(n*noiseOf R₁ C + n*noiseOf R₂ P + (4*(n*τ^2)+n*h₀^2)*E) := by ring
    linarith
  have w2 : n*(sc C-sc B) ≤ K₁*(K*β*cB + K*W + (K*β*cP+K*W) + (4*(n*τ^2)+n*h₀^2)*E) +
      price*cP - price*cB + 1 := by
    refine w1.trans ?_
    gcongr
  have w3 := mul_le_mul_of_nonneg_left w2 hK₂
  have w4 := mul_le_mul_of_nonneg_left u4 hn'.le
  have w5 := mul_le_mul_of_nonneg_left u5 hn'.le
  have w6 := mul_le_mul_of_nonneg_left u3 hn'.le
  linarith

/-- A bound that holds for every sample. -/
theorem crude (hf : Dens f g) (hfM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hB : FreePartition B) {s : ℝ} (hs : 0 < s) (hBs : ∀ e ∈ B, s ≤ e.2-e.1) (X : Fin n → ℝ) :
    ise f X B ≤ 2*M^2 + 2/s ∧ (B.card:ℝ) ≤ 1/s := by
  refine ⟨?_, by rw [le_div_iff₀ hs]; exact wide_card hB subset_rfl hBs⟩
  have h1 (e) (he : e ∈ B) : ∫ x in e.1..e.2, (f x-sampleHeight X e.1 e.2)^2 ≤
      2*M^2*(e.2-e.1) + 2/s*sampleMass X e.1 e.2 := by
    have hw := sub_pos.2 (hB.proper e he).2.1
    have hle := (hB.proper e he).2.1.le
    have h2 : ∫ x in e.1..e.2, (f x-sampleHeight X e.1 e.2)^2 ≤
        ∫ _ in e.1..e.2, (2*M^2 + 2*sampleHeight X e.1 e.2^2) := by
      refine intervalIntegral.integral_mono_on hle
        (((hf.cont.sub continuous_const).pow 2).intervalIntegrable _ _) intervalIntegrable_const ?_
      intro x hx
      have h3 := pow_le_pow_left₀ (hf.nonneg x) (hfM x ⟨(hB.proper e he).1.trans hx.1,
        hx.2.trans (hB.proper e he).2.2⟩) 2
      nlinarith [sq_nonneg (f x+sampleHeight X e.1 e.2)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    refine h2.trans ?_
    have hm := mass_bounds X e.1 e.2
    have h4 : (e.2-e.1)*sampleHeight X e.1 e.2^2 ≤ 1/s*sampleMass X e.1 e.2 := by
      calc _ = sampleMass X e.1 e.2*sampleMass X e.1 e.2/(e.2-e.1) := by
            unfold sampleHeight; field_simp
        _ ≤ 1*sampleMass X e.1 e.2/s := by
            have := hm.1
            have := hm.2
            have := hBs e he
            gcongr
        _ = _ := by ring
    have : 2/s*sampleMass X e.1 e.2 = 2*(1/s*sampleMass X e.1 e.2) := by ring
    linarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have hu := (unit_partition (G := 1) (by decide)).free
  have h3 := (refines_unit hB).sum_sampleMass hu hB (b := (0,1)) (by simp) X
  have h4 := (refines_unit hB).sum_width hu hB (b := (0,1)) (by simp)
  rw [children_unit hB] at h3 h4
  rw [h3, h4] at h2
  have h5 := mul_le_mul_of_nonneg_left (mass_bounds X 0 1).2 (show 0 ≤ 2/s by positivity)
  unfold ise
  simp only [sub_zero, mul_one] at h2 h5
  linarith

end OracleCount.AllowedBins

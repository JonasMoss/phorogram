import NumberPrice.Mean
import NumberPrice.Top

/-! # Bounds for loss and gap that hold for all numbers of bins at once -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ} {n : ℕ} {w C a τ Λ δ : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}

/-- The error of `evenErr` in units of 1/(n w), twice. -/
def err (f : ℝ → ℝ) (w : ℝ) (k : ℕ) (X : Fin n → ℝ) : ℝ := 2*(n*w)*evenErr f k X

/-- The gap minus its common term, in units of 1/(n w). -/
def cgap (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (k : Numbers w)
    (X : Fin n → ℝ) : ℝ := n*w*(gapOf f X (cutBins (c k X)) - 2*center f X)

theorem err_small (h : FactorFour.Density f) {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Numbers (w n), δ ≤ k*w n →
      Integrable (err (n := n) f (w n) k) (sampleLaw f n) ∧
        ∫ X, |err f (w n) k X| ∂sampleLaw f n ≤ ε := by
  obtain ⟨L, hL0, hL⟩ := exists_lip h
  obtain ⟨F', hF'⟩ := density_bound h.h1
  let F := max F' 1
  have hF : ∀ x, ext f x ≤ F := fun x => (hF' x).trans (le_max_left _ _)
  have hF1 : 1 ≤ F := le_max_right _ _
  let K := 4*F*L^2*(c^3+1)/δ^2
  have hK : 0 ≤ K := by positivity
  filter_upwards [width_window hc (show 0 < ε^2/(K+1) by positivity) hw,
    (cube_limit hw).eventually (gt_mem_nhds (lt_add_one _))] with n hn hcub k hk
  obtain ⟨n2, hpos, hle, hone, -⟩ := hn
  change (n:ℝ)*w n^3 < c^3+1 at hcub
  generalize w n = w at *
  have := sampleLaw_prob h.h1 n
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
  obtain ⟨m1, -, m3⟩ := evenErr_sq (n := n) h.h1 hF hL0 hL hn0 k.2.1
  have l1 : MemLp (err (n := n) f w k) 2 (sampleLaw f n) := m1.const_mul (2*(n*w))
  have b1 : ∫ X, err f w k X^2 ∂sampleLaw f n ≤ ε^2 := by
    have e1 : ∫ X, err f w k X^2 ∂sampleLaw f n =
        (2*(n*w))^2*∫ X, evenErr f k X^2 ∂sampleLaw f n := by
      rw [← integral_const_mul]; simp only [err, mul_pow]
    have e2 : 1/((k:ℕ):ℝ)^2 ≤ w^2/δ^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc δ^2 ≤ (k*w)^2 := pow_le_pow_left₀ hδ.le hk 2
        _ = _ := by ring
    rw [e1]
    calc _ ≤ (2*(n*w))^2*(F*(L^2/(k:ℕ)^2)/n) := by gcongr
      _ = 4*F*L^2*n*w^2*(1/((k:ℕ):ℝ)^2) := by field_simp; ring
      _ ≤ 4*F*L^2*n*w^2*(w^2/δ^2) := by gcongr
      _ = 4*F*L^2*(n*w^3)/δ^2*w := by ring
      _ ≤ K*w := by simp only [K]; gcongr
      _ ≤ K*(ε^2/(K+1)) := by gcongr
      _ ≤ ε^2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
  refine ⟨l1.integrable one_le_two, ?_⟩
  have pt : ∀ X : Fin n → ℝ, |err f w k X| ≤ ε/2 + 1/(2*ε)*err f w k X^2 := fun X => by
    have : ε/2 + 1/(2*ε)*err f w k X^2 - |err f w k X| = (|err f w k X| - ε)^2/(2*ε) := by
      rw [← sq_abs (err f w k X)]; field_simp; ring
    have := div_nonneg (sq_nonneg (|err f w k X| - ε)) (show 0 ≤ 2*ε by positivity)
    linarith
  have i2 := l1.integrable_sq
  refine (integral_mono (l1.integrable one_le_two).abs
    ((integrable_const _).add (i2.const_mul _)) pt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (i2.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have : 1/(2*ε)*∫ X, err f w k X^2 ∂sampleLaw f n ≤ 1/(2*ε)*ε^2 := by gcongr
  have e : 1/(2*ε)*ε^2 = ε/2 := by field_simp
  linarith

/-- **Loss and gap under one envelope** E, a variable with a bounded second moment. The last part holds
for every number k. The left side is a lower bound for score plus common term. -/
theorem bounds (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (hδ : 0 < δ) :
    ∃ A a₁ V : ℝ, 0 < A ∧ 0 < a₁ ∧ 0 < V ∧ ∀ᶠ n : ℕ in atTop, ∃ E : (Fin n → ℝ) → ℝ, (∀ X, 1 ≤ E X) ∧
      Integrable E (sampleLaw f n) ∧ Integrable (fun X => E X^2) (sampleLaw f n) ∧
      ∫ X, E X^2 ∂sampleLaw f n ≤ V ∧ ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d → 0 ≤ τ →
      n*w n*τ ≤ 1 → (∀ k, Integrable (listLoss f d k) (sampleLaw f n)) ∧
        (∀ k, Integrable (fun X => gapOf f X (cutBins (d k X))) (sampleLaw f n)) ∧
        (∀ k X, a₁ ≤ (k*w n)^2*(n*w n*listLoss f d k X)) ∧ ∀ᵐ X ∂sampleLaw f n,
        (∀ k : Numbers (w n), δ ≤ k*w n → n*w n*listLoss f d k X ≤ A*E X) ∧
        ∀ k j : Numbers (w n), δ ≤ j*w n →
          cgap f d k X ≤ n*w n*listLoss f d k X/2 + (A*E X + |err f (w n) j X|) ∧
          -(A*E X + |err f (w n) j X|) ≤ cgap f d k X + n*w n*listLoss f d k X/2 := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  obtain ⟨L, hL0, hL⟩ := exists_lip h
  let Λ := c^3+1
  have hΛ : 0 < Λ := by positivity
  let A₁ := C + C*Λ/δ^2
  let A₂ := 2*(4*C + Λ/4) + 2*(C + (L^2/δ^2+1)*Λ)
  have h1 : 0 < A₁ := by positivity
  have h2 : 0 < A₂ := by positivity
  refine ⟨A₁ + A₂, a*(c^3/2), 2*C+2, by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [width_window hc (show 0 < min w₀ (1/2) by positivity) hw,
    (cube_limit hw).eventually (gt_mem_nhds (show c^3 < Λ from lt_add_one _)),
    (cube_limit hw).eventually (lt_mem_nhds (show c^3/2 < c^3 by linarith [show 0 < c^3 by positivity]))]
    with n hn hcub hlow
  obtain ⟨n2, hpos, hle, hone, -⟩ := hn
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  change (n:ℝ)*w n^3 < Λ at hcub
  change c^3/2 < (n:ℝ)*w n^3 at hlow
  obtain ⟨R, Z, H⟩ := hctl n n2 (w n) hpos w1 hone
  generalize w n = w at *
  have := sampleLaw_prob h.h1 n
  have e0 : (n:ℝ)*w*w^2 = n*w^3 := by ring
  have hs (τ : ℝ) (t0 : 0 ≤ τ) (t1 : n*w*τ ≤ 1) : Scale n w τ Λ :=
    ⟨hpos, w2, hone, t0, t1, by rw [e0]; exact hcub.le⟩
  have hs1 := hs 0 le_rfl (by simp)
  obtain ⟨i1, i2, -, v2⟩ := env_moments H h.h1 hC hs1
  have hE1 := env_ge H hs1
  have hs0 : 0 < n*w := zero_lt_one.trans_le hone
  refine ⟨env w Z, hE1, i1, i2, v2, fun τ d hd hτ0 hτ => ⟨H.loss_int h.h1 hpos hC hd, fun k => ?_,
    fun k X => ?_, ?_⟩⟩
  · have e : (fun X => gapOf f X (cutBins (d k X))) = fun X => 2*R X + 2*dev f R d k X := by
      funext X; simp only [dev]; ring
    rw [e]; exact (H.ref_int.const_mul 2).add ((H.dev_int h.h1 hpos hC hd k).const_mul 2)
  · have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
    have h3 := H.low X k (d k X) ((hd.near k X).wide.cuts hpos)
    calc a*(c^3/2) ≤ a*(n*w^3) := by gcongr
      _ = (k*w)^2*(n*w*(a/((k:ℕ):ℝ)^2)) := by field_simp
      _ ≤ _ := by
        have : a/((k:ℕ):ℝ)^2 ≤ listLoss f d k X := h3
        gcongr
  have q : ∀ k : ℕ, 0 < k → δ ≤ k*w → n*w*(1/(k:ℝ)^2) ≤ Λ/δ^2 := fun k hk hkw => by
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    have h4 : 1/(k:ℝ)^2 ≤ w^2/δ^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc δ^2 ≤ (k*w)^2 := pow_le_pow_left₀ hδ.le hkw 2
        _ = _ := by ring
    calc _ ≤ n*w*(w^2/δ^2) := by gcongr
      _ = n*w^3/δ^2 := by ring
      _ ≤ _ := by gcongr
  filter_upwards [H.loss_le h.h1 hpos hC hd, H.dev_le h.h1 hpos hC hd (show (0:ℝ) < 1/4 by norm_num),
    H.other] with X hX hdev hoth
  have hE := hE1 X
  have z0 : 0 ≤ n*w*Z X := mul_nonneg hs0.le (H.nonneg X)
  refine ⟨fun k hk => ?_, fun k j hj => ?_⟩
  · have h5 := mul_le_mul_of_nonneg_left (hX k) hs0.le
    have h6 : n*w*(C*(τ + Z X + 1/((k:ℕ):ℝ)^2)) ≤ C*env w Z X + C*Λ/δ^2 := by
      calc _ = C*(n*w*τ + n*w*Z X + n*w*(1/((k:ℕ):ℝ)^2)) := by ring
        _ ≤ C*(1 + n*w*Z X + Λ/δ^2) := by
          have := q k k.2.1 hk
          gcongr
        _ = _ := by unfold env; ring
    have h7 := mul_le_mul_of_nonneg_left hE (show 0 ≤ C*Λ/δ^2 by positivity)
    have h8 : 0 ≤ A₂*env w Z X := by positivity
    have e : (A₁+A₂)*env w Z X = C*env w Z X + C*Λ/δ^2*env w Z X + A₂*env w Z X := by
      simp only [A₁]; ring
    rw [e]; linarith
  · -- the reference against the mean of f over j equal bins
    have hj0 : (0:ℝ) < (j:ℕ) := by exact_mod_cast j.2.1
    have hst : 0 ≤ stepLoss f (evenCuts j) (avg f (evenCuts j)) := stepLoss_nonneg (evenCuts_cuts j.2.1)
    have hst2 := avg_loss hL0 hL h.h1 j.2.1
    have r1 := Control.root hC one_pos (add_nonneg hst (sq_nonneg w)) (H.nonneg X)
      ((hoth j (evenCuts j) (avg f (evenCuts j)) (evenCuts_wide j.2.1 j.2.2)).trans_eq (by rw [← mul_add]))
    have r2 : n*w*(stepLoss f (evenCuts j) (avg f (evenCuts j)) + w^2) ≤ (L^2/δ^2+1)*Λ := by
      have h3 : n*w*stepLoss f (evenCuts j) (avg f (evenCuts j)) ≤ L^2*(Λ/δ^2) := by
        calc _ ≤ n*w*(L^2/((j:ℕ):ℝ)^2) := by gcongr
          _ = L^2*(n*w*(1/((j:ℕ):ℝ)^2)) := by ring
          _ ≤ _ := by have := q j j.2.1 hj; gcongr
      have e : (L^2/δ^2+1)*Λ = L^2*(Λ/δ^2) + Λ := by ring
      rw [e, mul_add, e0]; linarith
    have r3 := mul_le_mul_of_nonneg_left r1 hs0.le
    have r4 := mul_le_mul_of_nonneg_left (hdev k) hs0.le
    set x := ∑ i, avg f (evenCuts j) i * massErr f X (evenCuts j i.castSucc) (evenCuts j i.succ)
    have e1 : cgap f d k X = 2*(n*w*dev f R d k X) - 2*(n*w*(x - R X)) + err f w j X := by
      simp only [cgap, dev, err, evenErr, x]; ring
    have s1 : n*w*|x - R X| ≤ (C + (L^2/δ^2+1)*Λ)*env w Z X := by
      have p1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ (L^2/δ^2+1)*Λ by positivity)
      have e : n*w*(C/1*Z X + 1*(stepLoss f (evenCuts j) (avg f (evenCuts j)) + w^2)) =
          C*(n*w*Z X) + n*w*(stepLoss f (evenCuts j) (avg f (evenCuts j)) + w^2) := by ring
      rw [e] at r3
      have e3 : C*(n*w*Z X) = C*env w Z X - C := by unfold env; ring
      linarith
    have s2 : n*w*|dev f R d k X| ≤ (4*C + Λ/4)*env w Z X + n*w*listLoss f d k X/4 := by
      have e : n*w*(C/(1/4)*Z X + 1/4*(listLoss f d k X + w^2)) =
          4*C*(n*w*Z X) + n*w*listLoss f d k X/4 + n*w^3/4 := by ring
      rw [e] at r4
      have p1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ Λ/4 by positivity)
      have e3 : 4*C*(n*w*Z X) = 4*C*env w Z X - 4*C := by unfold env; ring
      linarith
    have s3 := abs_le.mp ((abs_mul (n*w) (x - R X)).trans_le (by rw [abs_of_pos hs0]))
    have s4 := abs_le.mp ((abs_mul (n*w) (dev f R d k X)).trans_le (by rw [abs_of_pos hs0]))
    have s5 := abs_le.mp (le_refl |err f w j X|)
    have p2 : 0 ≤ A₁*env w Z X := by positivity
    have e4 : (A₁+A₂)*env w Z X = A₁*env w Z X + 2*((4*C + Λ/4)*env w Z X) +
        2*((C + (L^2/δ^2+1)*Λ)*env w Z X) := by simp only [A₂]; ring
    rw [e1, e4]
    constructor <;> linarith [s3.1, s3.2, s4.1, s4.2, s5.1, s5.2]

end OracleCount.CountCurve

import CountCurve.HalfGap
import CountCurve.Critical

/-! # The choice by two halves, at one sample size

Two disjoint parts of the sample, of size b each, are fitted with least width v. Their split gap at
m k bins, times b v/(n w), corrects the score of k bins on the full sample. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {n b : ℕ} {w v τ σ C a Λ l₀ : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {R' Z' : (Fin b → ℝ) → ℝ} {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}
  {d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ} {m : Numbers w → Numbers v}
  {s : Fin b ⊕ Fin b → Fin n} {K : (Fin n → ℝ) → Numbers w}

/-- The two parts of a sample. -/
def part₁ (s : Fin b ⊕ Fin b → Fin n) (X : Fin n → ℝ) : Fin b → ℝ := fun i => X (s (.inl i))
def part₂ (s : Fin b ⊕ Fin b → Fin n) (X : Fin n → ℝ) : Fin b → ℝ := fun i => X (s (.inr i))

/-- The choice by two halves: K minimises the score on the full sample plus the scaled split gap
of the fits with m k bins on the two parts. -/
structure HalvesChoice (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ) (s : Fin b ⊕ Fin b → Fin n)
    (m : Numbers w → Numbers v) (K : (Fin n → ℝ) → Numbers w) : Prop where
  meas : ∀ k, MeasurableSet {X | K X = k}
  best : ∀ X k, score X (cutBins (c (K X) X)) +
      b*v/(n*w)*splitGap (d (m (K X))) (part₁ s X) (part₂ s X) ≤
    score X (cutBins (c k X)) + b*v/(n*w)*splitGap (d (m k)) (part₁ s X) (part₂ s X)

theorem parts_pi (P : Measure ℝ) [IsProbabilityMeasure P] (hs : Function.Injective s) :
    MeasurePreserving (fun X => (part₁ s X, part₂ s X)) (Measure.pi fun _ : Fin n => P)
      ((Measure.pi fun _ : Fin b => P).prod (Measure.pi fun _ : Fin b => P)) := by
  have h1 : ProbabilityTheory.iIndepFun (fun i (X : Fin n → ℝ) => X i)
      (Measure.pi fun _ : Fin n => P) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ x => x)
      fun _ => aemeasurable_id
  have h2 := h1.precomp hs
  have h3 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (s i)).aemeasurable)).mp h2
  have h4 : ∀ i, (Measure.pi fun _ : Fin n => P).map (fun X : Fin n → ℝ => X i) = P := fun i =>
    (measurePreserving_eval (fun _ : Fin n => P) i).map_eq
  have h5 : MeasurePreserving (fun (X : Fin n → ℝ) i => X (s i)) (Measure.pi fun _ : Fin n => P)
      (Measure.pi fun _ => P) := ⟨by fun_prop, by
    refine h3.trans ?_
    congr 1; funext i; exact h4 _⟩
  have h6 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin b ⊕ Fin b => ℝ) (fun _ => P)
  exact h6.comp h5

theorem scaled_abs {r x y : ℝ} (hr : 0 < r) (h : r*|x| ≤ y) : -y ≤ r*x ∧ r*x ≤ y := by
  rw [← abs_le, abs_mul, abs_of_pos hr]; exact h

/-- The parts of a sample are independent samples. -/
theorem parts_law (h : H1Density f) (hs : Function.Injective s) :
    MeasurePreserving (fun X => (part₁ s X, part₂ s X)) (sampleLaw f n)
      ((sampleLaw f b).prod (sampleLaw f b)) := by
  have := h.prob
  exact parts_pi (densLaw f) hs

theorem pull_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [IsFiniteMeasure ν] {T : α → β} (hT : MeasurePreserving T μ ν) (S : Set β) :
    μ.real (T ⁻¹' S) ≤ ν.real S := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [← hT.map_eq]; exact Measure.le_map_apply hT.measurable.aemeasurable S

theorem pull_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (fun x => g (T x)) μ ∧ ∫ x, g (T x) ∂μ = ∫ y, g y ∂ν := by
  refine ⟨hT.integrable_comp_of_integrable hg, ?_⟩
  rw [← hT.map_eq, integral_map hT.measurable.aemeasurable]
  rw [hT.map_eq]; exact hg.aestronglyMeasurable

/-- One variable that bounds the losses on the sample and on its parts. -/
def envs (w v : ℝ) (Z : (Fin n → ℝ) → ℝ) (Z' : (Fin b → ℝ) → ℝ) (s : Fin b ⊕ Fin b → Fin n)
    (X : Fin n → ℝ) : ℝ := env w Z X + (env v Z' (part₁ s X) + env v Z' (part₂ s X))

variable (H : Control f n w C a R Z) (H' : Control f b v C a R' Z') (h : H1Density f) (hC : 0 < C)
  (ha : 0 < a) (hw : Scale n w τ Λ) (hv : Scale b v σ Λ) (hs : Function.Injective s)

include H H' h hC hw hv hs in
theorem envs_moments : Measurable (envs w v Z Z' s) ∧ Integrable (envs w v Z Z' s) (sampleLaw f n) ∧
    Integrable (fun X => envs w v Z Z' s X ^ 2) (sampleLaw f n) ∧
    ∫ X, envs w v Z Z' s X ∂sampleLaw f n ≤ 9*(2*C+2) ∧
    ∫ X, envs w v Z Z' s X ^ 2 ∂sampleLaw f n ≤ 9*(2*C+2) := by
  have := sampleLaw_prob h n
  have := sampleLaw_prob h b
  obtain ⟨a1, a2, a3, a4⟩ := env_moments H h hC hw
  obtain ⟨b1, b2, b3, b4⟩ := env_moments H' h hC hv
  have P := parts_law (n := n) h hs
  have P₁ : MeasurePreserving (part₁ s) (sampleLaw f n) (sampleLaw f b) :=
    measurePreserving_fst.comp P
  have P₂ : MeasurePreserving (part₂ s) (sampleLaw f n) (sampleLaw f b) :=
    measurePreserving_snd.comp P
  have m0 : Measurable (env w Z) := (H.meas.const_mul _).add_const 1
  have m1 : Measurable (env v Z') := (H'.meas.const_mul _).add_const 1
  have mE : Measurable (envs w v Z Z' s) :=
    m0.add ((m1.comp P₁.measurable).add (m1.comp P₂.measurable))
  obtain ⟨c1, e1⟩ := pull_int P₁ b2
  obtain ⟨c2, e2⟩ := pull_int P₂ b2
  obtain ⟨c3, -⟩ := pull_int P₁ b1
  obtain ⟨c4, -⟩ := pull_int P₂ b1
  have iS : Integrable (fun X => 3*(env w Z X^2 + (env v Z' (part₁ s X)^2 + env v Z' (part₂ s X)^2)))
      (sampleLaw f n) := (a2.add (c1.add c2)).const_mul 3
  have hle : ∀ X, envs w v Z Z' s X ^ 2 ≤
      3*(env w Z X^2 + (env v Z' (part₁ s X)^2 + env v Z' (part₂ s X)^2)) := fun X => by
    unfold envs
    nlinarith [sq_nonneg (env w Z X - env v Z' (part₁ s X)), sq_nonneg (env w Z X - env v Z' (part₂ s X)),
      sq_nonneg (env v Z' (part₁ s X) - env v Z' (part₂ s X))]
  have i2 : Integrable (fun X => envs w v Z Z' s X ^ 2) (sampleLaw f n) :=
    iS.mono' (mE.pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle X)
  have i1 : Integrable (envs w v Z Z' s) (sampleLaw f n) :=
    a1.add (c3.add c4)
  have hge : ∀ X, 1 ≤ envs w v Z Z' s X := fun X => by
    unfold envs
    linarith [env_ge H hw X, env_ge H' hv (part₁ s X), env_ge H' hv (part₂ s X)]
  have key : ∫ X, envs w v Z Z' s X ^ 2 ∂sampleLaw f n ≤ 9*(2*C+2) := by
    refine (integral_mono i2 iS hle).trans ?_
    have e3 := integral_add a2 (c1.add c2)
    have e4 := integral_add c1 c2
    simp only [Pi.add_apply] at e3 e4
    rw [integral_const_mul, e3, e4, e1, e2]
    linarith
  exact ⟨mE, i1, i2, (integral_mono i1 i2 fun X => by
    have := hge X
    change envs w v Z Z' s X ≤ envs w v Z Z' s X ^ 2
    nlinarith).trans key, key⟩

variable (hc : Fits w τ c) (hd : Fits v σ d) (hm : ∀ k, |m k*v - k*w| ≤ v)

include hm in
theorem half_count (hv0 : 0 < v) (k : Numbers w) : k*w ≤ 2*(m k*v) := by
  have h1 := (abs_le.mp (hm k)).1
  have h2 : (1:ℝ) ≤ (m k : ℕ) := by exact_mod_cast (m k).2.1
  nlinarith

/-- The size of the errors against the loss. -/
def errRate (C a Λ l₀ : ℝ) : ℝ := 1/(32*(1 + C*Λ/(a*l₀)))

/-- The factor in the bound for all corrected gaps. -/
def errSize (C a Λ l₀ : ℝ) : ℝ := 2*C/errRate C a Λ l₀ + Λ + C + 2

include H H' h hC ha hw hv hs hc hd hm in
/-- The gap of every fit minus its correction, with the common term apart. -/
theorem corrected_env (hΛ : 0 ≤ Λ) (hl : 0 < l₀) (hlow : l₀ ≤ n*w*w^2) :
    ∀ᵐ X ∂sampleLaw f n, ∀ k, |n*w*(gapOf f X (cutBins (c k X)) -
      b*v/(n*w)*splitGap (d (m k)) (part₁ s X) (part₂ s X)) - 2*(n*w*R X)| ≤
        errSize C a Λ l₀*envs w v Z Z' s X + n*w*listLoss f c k X/2 := by
  let e := errRate C a Λ l₀
  have he : 0 < e := by simp only [e, errRate]; positivity
  have := sampleLaw_prob h b
  have hw0 := hw.pos
  have hv0 := hv.pos
  have hs0 : 0 < n*w := zero_lt_one.trans_le hw.one
  have hs1 : 0 < b*v := zero_lt_one.trans_le hv.one
  obtain ⟨S, hS, hsplit⟩ := H'.split_le h hC hv hd he
  have P := parts_law (n := n) h hs
  have P₁ : MeasurePreserving (part₁ s) (sampleLaw f n) (sampleLaw f b) :=
    measurePreserving_fst.comp P
  have P₂ : MeasurePreserving (part₂ s) (sampleLaw f n) (sampleLaw f b) :=
    measurePreserving_snd.comp P
  have he1 : e ≤ 1/32 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [show 0 ≤ C*Λ/(a*l₀) by positivity])
  have he2 : e*(16*(C*Λ/(a*l₀))) + 16*e = 1/2 := by simp only [e, errRate]; field_simp; ring
  filter_upwards [H.dev_le h hw0 hC hc he, P₁.quasiMeasurePreserving.ae hS,
    P₂.quasiMeasurePreserving.ae hS] with X h1 h4 h5 k
  have h6 := hsplit _ h4 _ h5
  set Y := env v Z' (part₁ s X) + env v Z' (part₂ s X) with hY
  have hY2 : 2 ≤ Y := by linarith [env_ge H' hv (part₁ s X), env_ge H' hv (part₂ s X)]
  have hz : 0 ≤ n*w*Z X := mul_nonneg hs0.le (H.nonneg X)
  -- the correction is small against the loss
  have few : 4*C*(b*v/((m k:ℕ):ℝ)^2) ≤ 16*(C*Λ/(a*l₀))*(n*w*listLoss f c k X) := by
    have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
    have hm0 : (0:ℝ) < (m k:ℕ) := by exact_mod_cast (m k).2.1
    have q1 := H.low X k (c k X) ((hc.near k X).wide.cuts hw0)
    have q2 : b*v/((m k:ℕ):ℝ)^2 ≤ 4*Λ/(k*w)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ (by positivity) (half_count hm hv0 k) 2
      calc b*v*(k*w)^2 ≤ b*v*(2*(m k*v))^2 := by gcongr
        _ = 4*(b*v*v^2)*((m k:ℕ):ℝ)^2 := by ring
        _ ≤ _ := by gcongr; exact hv.bound
    have q3 : a*l₀/(k*w)^2 ≤ n*w*listLoss f c k X := by
      calc _ ≤ a*(n*w*w^2)/(k*w)^2 := by gcongr
        _ = n*w*(a/((k:ℕ):ℝ)^2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left q1 hs0.le
    calc _ ≤ 4*C*(4*Λ/(k*w)^2) := by gcongr
      _ = 16*(C*Λ/(a*l₀))*(a*l₀/(k*w)^2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have pen : b*v*|splitGap (d (m k)) (part₁ s X) (part₂ s X)| ≤
      2*(C/e*Y) + e*(4*Λ + 2*C*Y) + e*(16*(C*Λ/(a*l₀)))*(n*w*listLoss f c k X) := by
    refine (h6 (m k)).trans ?_
    have := mul_le_mul_of_nonneg_left few he.le
    have r1 : 2*C/e*Y = 2*(C/e*Y) := by ring
    linarith
  have dv : n*w*|dev f R c k X| ≤ C/e*(n*w*Z X) + e*(n*w*listLoss f c k X) + e*Λ := by
    refine (mul_le_mul_of_nonneg_left (h1 k) hs0.le).trans ?_
    have := mul_le_mul_of_nonneg_left hw.bound he.le
    linarith
  have l0 : 0 ≤ n*w*listLoss f c k X := mul_nonneg hs0.le (histLoss_nonneg _ _ _)
  have d1 := scaled_abs hs0 dv
  have d3 := scaled_abs hs1 pen
  have e0 : n*w*(gapOf f X (cutBins (c k X)) -
      b*v/(n*w)*splitGap (d (m k)) (part₁ s X) (part₂ s X)) - 2*(n*w*R X) =
      2*(n*w*dev f R c k X) - b*v*splitGap (d (m k)) (part₁ s X) (part₂ s X) := by
    have := hs0.ne'
    have e1 : ∀ x y : ℝ, n*w*(x - b*v/(n*w)*y) = n*w*x - b*v*y := fun x y => by
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ this]
    rw [e1]; unfold dev; ring
  rw [e0]
  set q := e*(16*(C*Λ/(a*l₀)))
  set L := n*w*listLoss f c k X
  have eK : q*L + 16*(e*L) = L/2 := by linear_combination L*he2
  have pK : 0 ≤ e*L := by positivity
  have pe1 : e*Λ ≤ 1/32*Λ := mul_le_mul_of_nonneg_right he1 hΛ
  have pe2 : e*(C*Y) ≤ 1/32*(C*Y) := mul_le_mul_of_nonneg_right he1 (by positivity)
  generalize hz' : n*w*Z X = z at *
  have hE : envs w v Z Z' s X = z + 1 + Y := by rw [← hz']; rfl
  have t1 : 0 ≤ C*z := by positivity
  have t3 : 0 ≤ Λ*(z+Y) := by positivity
  have t4 : 0 ≤ C*Y := by positivity
  have t5 : 0 ≤ C/e := by positivity
  have e9 : errSize C a Λ l₀*(z+1+Y) = 2*(C/e*z) + 2*(C/e) + 2*(C/e*Y) + Λ*(z+Y) + Λ +
      C*z + C + C*Y + 2*(z+1+Y) := by simp only [errSize]; ring
  rw [hE, e9, abs_le]
  constructor <;> linarith [d1.1, d1.2, d3.1, d3.2]

/-- The factor in the bound for the loss of the choice. -/
def lossSize (C a Λ l₀ : ℝ) : ℝ := 3*C*(1 + 4*Λ) + 4*errSize C a Λ l₀

include hC ha in
theorem lossSize_pos (hΛ : 0 ≤ Λ) (hl : 0 < l₀) : 0 < lossSize C a Λ l₀ := by
  unfold lossSize errSize errRate; positivity

/-- One member of the list has a small loss. -/
theorem exists_low (H : Control f n w C a R Z) (h : H1Density f) (hC : 0 < C) (hw : Scale n w τ Λ)
    (hc : Fits w τ c) (hΛ : 0 ≤ Λ) (hge : ∀ X, env w Z X ≤ envs w v Z Z' s X) :
    ∃ o : Numbers w, ∀ᵐ X ∂sampleLaw f n,
      n*w*listLoss f c o X ≤ C*(1 + 4*Λ)*envs w v Z Z' s X := by
  have hw0 := hw.pos
  have hs0 : 0 < n*w := zero_lt_one.trans_le hw.one
  let o : Numbers w := ⟨⌊1/w⌋₊, Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ hw0]; linarith [hw.le]), by
    have := Nat.floor_le (show 0 ≤ 1/w by positivity)
    rwa [le_div_iff₀ hw0] at this⟩
  have ho2 : 1/((o:ℕ):ℝ)^2 ≤ 4*w^2 := by
    have hk := Nat.lt_floor_add_one (1/w)
    change 1/w < ((o:ℕ):ℝ) + 1 at hk
    have h2w : 2 ≤ 1/w := by rw [le_div_iff₀ hw0]; linarith [hw.le]
    have h1 : 1/w/2 ≤ ((o:ℕ):ℝ) := by linarith
    calc _ ≤ 1/(1/w/2)^2 := by gcongr
      _ = _ := by field_simp; norm_num
  refine ⟨o, ?_⟩
  filter_upwards [H.loss_le h hw0 hC hc] with X h2
  have hz : 0 ≤ n*w*Z X := mul_nonneg hs0.le (H.nonneg X)
  have lo : n*w*listLoss f c o X ≤ C*(1 + n*w*Z X + 4*Λ) := by
    calc _ ≤ n*w*(C*(τ + Z X + 1/((o:ℕ):ℝ)^2)) := mul_le_mul_of_nonneg_left (h2 o) hs0.le
      _ ≤ n*w*(C*(τ + Z X + 4*w^2)) := by gcongr
      _ = C*(n*w*τ + n*w*Z X + 4*(n*w*w^2)) := by ring
      _ ≤ _ := by gcongr; exacts [hw.small, hw.bound]
  have h3 := hge X
  unfold env at h3
  calc _ ≤ C*(1 + n*w*Z X + 4*Λ) := lo
    _ ≤ C*((1 + 4*Λ)*envs w v Z Z' s X) := by
        gcongr
        nlinarith [mul_nonneg hΛ hz]
    _ = _ := by ring

/-- From a small regret against one member of the list to a bound for the loss. -/
theorem loss_of_regret {LK LO gK gO r P E A : ℝ} (hreg : LK - LO ≤ gK - gO)
    (hK : |gK - r| ≤ P*E + LK/2) (hO : |gO - r| ≤ P*E + LO/2) (hLO : LO ≤ A*E) :
    LK ≤ (3*A + 4*P)*E := by
  have h1 := (abs_le.mp hK).2
  have h2 := (abs_le.mp hO).1
  linarith

include H H' hw hv in
theorem envs_ge (X : Fin n → ℝ) : env w Z X ≤ envs w v Z Z' s X ∧ 3 ≤ envs w v Z Z' s X := by
  unfold envs
  constructor <;>
    linarith [env_ge H hw X, env_ge H' hv (part₁ s X), env_ge H' hv (part₂ s X)]

include H H' h hC ha hw hv hs hc hd hm in
/-- The loss of the choice by two halves. -/
theorem halves_env (hK : HalvesChoice c d s m K) (hΛ : 0 ≤ Λ) (hl : 0 < l₀) (hlow : l₀ ≤ n*w*w^2) :
    ∀ᵐ X ∂sampleLaw f n, n*w*listLoss f c (K X) X ≤ lossSize C a Λ l₀*envs w v Z Z' s X := by
  have hs0 : 0 < n*w := zero_lt_one.trans_le hw.one
  obtain ⟨o, ho⟩ := exists_low H h hC hw hc hΛ fun X => (envs_ge (s := s) H H' hw hv X).1
  filter_upwards [corrected_env H H' h hC ha hw hv hs hc hd hm hΛ hl hlow, ho] with X h1 h2
  refine (loss_of_regret ?_ (h1 (K X)) (h1 o) h2).trans_eq (by unfold lossSize; ring)
  have := mul_le_mul_of_nonneg_left (hK.best X o) hs0.le
  unfold gapOf listLoss; linarith

end OracleCount.CountCurve

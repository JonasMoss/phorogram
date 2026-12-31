module

public import TautString.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Events of two small regions are nearly independent

Let A and B be disjoint sets of probability at most r ≤ 1/2, and let φ depend only on the
observations in A and ψ only on those in B. Then |Cov(φ, ψ)| ≤ r (Var φ + Var ψ), for every sample
size (`cov_le`). So two events of this kind are independent up to 2r (`event_cov`).

For one observation φ is constant outside A and ψ is constant outside B, and this is the
Cauchy-Schwarz inequality. For more observations the bound adds up along the law of total variance. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n : ℕ} {A B : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {r M : ℝ}

/-- X and Y have the same observations in A. -/
def SameOn (A : Set ℝ) (X Y : Fin n → ℝ) : Prop := ∀ i, X i = Y i ∨ (X i ∉ A ∧ Y i ∉ A)

/-- The variance. -/
def vari {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → ℝ) : ℝ :=
  ∫ ω, φ ω^2 ∂P - (∫ ω, φ ω ∂P)^2

theorem bdd_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {φ : Ω → ℝ}
    (h : Measurable φ) (hM : ∀ ω, |φ ω| ≤ M) : Integrable φ P :=
  (integrable_const M).mono' h.aestronglyMeasurable (ae_of_all _ hM)

/-- A function that is constant outside A has a mean close to this constant. -/
theorem mean_shift (hA : MeasurableSet A) (hr : 0 < r) (hr2 : r ≤ 1/2) (hμ : μ.real A ≤ r)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hM : ∀ x, |φ x| ≤ M) {a : ℝ} (ha : ∀ x ∉ A, φ x = a) :
    (∫ x, φ x ∂μ - a)^2 ≤ 2*r*vari μ φ := by
  have i1 := bdd_int (P := μ) hφ hM
  have i2 : Integrable (fun x => φ x^2) μ := bdd_int (M := M^2) (hφ.pow_const 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  have i3 : Integrable (A.indicator fun _ => (1:ℝ)) μ := (integrable_const 1).indicator hA
  have e3 : ∫ x, A.indicator (fun _ => (1:ℝ)) x ∂μ = μ.real A := by
    rw [integral_indicator_const _ hA]; simp
  set m := ∫ x, φ x ∂μ
  have h1 : 0 ≤ ∫ x, (φ x - a - (m-a)/r * A.indicator (fun _ => (1:ℝ)) x)^2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have e (x : ℝ) : (φ x - a - (m-a)/r * A.indicator (fun _ => (1:ℝ)) x)^2 =
      (φ x^2 - 2*a*φ x + a^2) - 2*((m-a)/r)*(φ x - a) +
        ((m-a)/r)^2 * A.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]; ring
    · rw [indicator_of_notMem hx, ha x hx]; ring
  simp only [e] at h1
  have j1 : Integrable (fun x => φ x^2 - 2*a*φ x) μ := i2.sub (i1.const_mul _)
  have j2 : Integrable (fun x => φ x^2 - 2*a*φ x + a^2) μ := j1.add (integrable_const _)
  have j3 : Integrable (fun x => 2*((m-a)/r)*(φ x - a)) μ :=
    (i1.sub (integrable_const _)).const_mul _
  have j4 : Integrable (fun x => φ x^2 - 2*a*φ x + a^2 - 2*((m-a)/r)*(φ x - a)) μ := j2.sub j3
  rw [integral_add j4 (i3.const_mul _), integral_sub j2 j3, integral_add j1 (integrable_const _),
    integral_sub i2 (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub i1 (integrable_const _), integral_const_mul, e3] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h2 : ((m-a)/r)^2 * μ.real A ≤ ((m-a)/r)^2 * r := by gcongr
  have h3 : ((m-a)/r)^2 * r = (m-a)^2/r := by field_simp
  have h4 : 2*((m-a)/r)*(m-a) = 2*((m-a)^2/r) := by ring
  have h5 : (m-a)^2/r ≤ vari μ φ + (m-a)^2 := by
    unfold vari; change _ ≤ ∫ x, φ x^2 ∂μ - m^2 + (m-a)^2
    change 0 ≤ ∫ x, φ x^2 ∂μ - 2*a*m + a^2 - 2*((m-a)/r)*(m-a) + _ at h1
    rw [h4] at h1; rw [h3] at h2; nlinarith
  rw [div_le_iff₀ hr] at h5
  nlinarith [sq_nonneg (m-a)]

/-- One observation. -/
theorem cov_one (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (hr : 0 < r)
    (hr2 : r ≤ 1/2) (h1 : μ.real A ≤ r) (h2 : μ.real B ≤ r) {φ ψ : ℝ → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) (hM : ∀ x, |φ x| ≤ M) (hM' : ∀ x, |ψ x| ≤ M) {a b : ℝ}
    (ha : ∀ x ∉ A, φ x = a) (hb : ∀ x ∉ B, ψ x = b) :
    |∫ x, φ x * ψ x ∂μ - (∫ x, φ x ∂μ) * ∫ x, ψ x ∂μ| ≤ r*(vari μ φ + vari μ ψ) := by
  have i1 := bdd_int (P := μ) hφ hM
  have i2 := bdd_int (P := μ) hψ hM'
  have e (x : ℝ) : φ x * ψ x = b*φ x + a*ψ x - a*b := by
    by_cases hx : x ∈ A
    · rw [hb x fun h => disjoint_left.1 hAB hx h]; ring
    · rw [ha x hx]; ring
  have e2 : ∫ x, φ x * ψ x ∂μ = b*(∫ x, φ x ∂μ) + a*(∫ x, ψ x ∂μ) - a*b := by
    simp only [e]
    have j : Integrable (fun x => b*φ x + a*ψ x) μ := (i1.const_mul _).add (i2.const_mul _)
    rw [integral_sub j (integrable_const _),
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    simp
  have h3 := mean_shift hA hr hr2 h1 hφ hM ha
  have h4 := mean_shift hB hr hr2 h2 hψ hM' hb
  rw [e2, abs_le]
  constructor <;> nlinarith [sq_nonneg ((∫ x, φ x ∂μ - a) - (∫ x, ψ x ∂μ - b)),
    sq_nonneg ((∫ x, φ x ∂μ - a) + (∫ x, ψ x ∂μ - b))]

/-- The first observation and the others. -/
theorem integral_cons {F : (Fin (n+1) → ℝ) → ℝ} (hF : Measurable F) (hM : ∀ X, |F X| ≤ M) :
    ∫ X, F X ∂iidLaw μ (n+1) = ∫ Y, ∫ t, F (Fin.cons t Y) ∂μ ∂iidLaw μ n := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have e (p : ℝ × (Fin n → ℝ)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p =
      Fin.cons p.1 p.2 := by simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  unfold iidLaw
  have i : Integrable (fun p => F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    bdd_int (M := M) (hF.comp (MeasurableEquiv.measurable _)) fun p => hM _
  rw [← h.integral_comp', integral_prod_symm _ i]
  simp only [e]

theorem cons_measurable : Measurable fun p : (Fin n → ℝ) × ℝ => (Fin.cons p.2 p.1 : Fin (n+1) → ℝ) :=
  measurable_pi_iff.2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_snd
    · simp only [Fin.cons_succ]; fun_prop

/-- **Two disjoint small regions are nearly uncorrelated.** -/
theorem cov_le (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (hr : 0 < r)
    (hr2 : r ≤ 1/2) (h1 : μ.real A ≤ r) (h2 : μ.real B ≤ r) : ∀ {n : ℕ} {φ ψ : (Fin n → ℝ) → ℝ},
    Measurable φ → Measurable ψ → (∀ X, |φ X| ≤ 1) → (∀ X, |ψ X| ≤ 1) →
    (∀ X Y, SameOn A X Y → φ X = φ Y) → (∀ X Y, SameOn B X Y → ψ X = ψ Y) →
    |∫ X, φ X * ψ X ∂iidLaw μ n - (∫ X, φ X ∂iidLaw μ n) * ∫ X, ψ X ∂iidLaw μ n| ≤
      r*(vari (iidLaw μ n) φ + vari (iidLaw μ n) ψ) := by
  intro n
  induction n with
  | zero =>
    intro φ ψ hφ hψ hM hM' ha hb
    have e (F : (Fin 0 → ℝ) → ℝ) : ∫ X, F X ∂iidLaw μ 0 = F default := by
      rw [integral_congr_ae (g := fun _ => F default)
        (ae_of_all _ fun X => congrArg F (Subsingleton.elim _ _))]
      simp
    simp only [vari, e]; simp
  | succ n ih =>
    intro φ ψ hφ hψ hM hM' ha hb
    have m {F : (Fin (n+1) → ℝ) → ℝ} (hF : Measurable F) :
        Measurable fun p : (Fin n → ℝ) × ℝ => F (Fin.cons p.2 p.1) := hF.comp cons_measurable
    have m1 {F : (Fin (n+1) → ℝ) → ℝ} (hF : Measurable F) (Y : Fin n → ℝ) :
        Measurable fun t => F (Fin.cons t Y) := (m hF).comp measurable_prodMk_left
    have m2 {F : (Fin (n+1) → ℝ) → ℝ} (hF : Measurable F) :
        Measurable fun Y => ∫ t, F (Fin.cons t Y) ∂μ :=
      (m hF).stronglyMeasurable.integral_prod_right.measurable
    have b1 {F : (Fin (n+1) → ℝ) → ℝ} (hF : ∀ X, |F X| ≤ 1) (Y : Fin n → ℝ) :
        |∫ t, F (Fin.cons t Y) ∂μ| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun t => F (Fin.cons t Y)) (C := 1)
        (ae_of_all _ fun t => hF _)
      simpa using this
    have q {F : (Fin (n+1) → ℝ) → ℝ} (hF : ∀ X, |F X| ≤ 1) (X) : |F X^2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hF X)
    let Φ (Y : Fin n → ℝ) : ℝ := ∫ t, φ (Fin.cons t Y) ∂μ
    let Ψ (Y : Fin n → ℝ) : ℝ := ∫ t, ψ (Fin.cons t Y) ∂μ
    have sc {S : Set ℝ} {Y Z : Fin n → ℝ} (h : SameOn S Y Z) (t : ℝ) :
        SameOn S (Fin.cons t Y : Fin (n+1) → ℝ) (Fin.cons t Z) := fun i => by
      refine Fin.cases (.inl rfl) (fun j => ?_) i
      simpa only [Fin.cons_succ] using h j
    have st {S : Set ℝ} (Y : Fin n → ℝ) {s t : ℝ} (hs : s ∉ S) (ht : t ∉ S) :
        SameOn S (Fin.cons s Y : Fin (n+1) → ℝ) (Fin.cons t Y) := fun i => by
      refine Fin.cases (.inr ⟨hs, ht⟩) (fun j => .inl ?_) i
      simp only [Fin.cons_succ]
    have h3 := ih (φ := Φ) (ψ := Ψ) (m2 hφ) (m2 hψ) (b1 hM) (b1 hM')
      (fun Y Z h => integral_congr_ae (ae_of_all _ fun t => ha _ _ (sc h t)))
      (fun Y Z h => integral_congr_ae (ae_of_all _ fun t => hb _ _ (sc h t)))
    -- the first observation
    have h4 (Y : Fin n → ℝ) : |∫ t, φ (Fin.cons t Y) * ψ (Fin.cons t Y) ∂μ - Φ Y * Ψ Y| ≤
        r*((∫ t, φ (Fin.cons t Y)^2 ∂μ - Φ Y^2) + (∫ t, ψ (Fin.cons t Y)^2 ∂μ - Ψ Y^2)) := by
      have pick {S : Set ℝ} (hS : μ.real S ≤ r) : ∃ t, t ∉ S := by
        by_contra h
        have : S = univ := eq_univ_of_forall fun t => by_contra fun h' => h ⟨t, h'⟩
        rw [this, probReal_univ] at hS; linarith
      obtain ⟨a, ha'⟩ := pick h1
      obtain ⟨b, hb'⟩ := pick h2
      exact cov_one hA hB hAB hr hr2 h1 h2 (m1 hφ Y) (m1 hψ Y) (fun t => hM _) (fun t => hM' _)
        (a := φ (Fin.cons a Y)) (b := ψ (Fin.cons b Y)) (fun t ht => ha _ _ (st Y ht ha'))
        (fun t ht => hb _ _ (st Y ht hb'))
    have i {F : (Fin (n+1) → ℝ) → ℝ} (hF : Measurable F) (h : ∀ X, |F X| ≤ 1) :
        Integrable (fun Y => ∫ t, F (Fin.cons t Y) ∂μ) (iidLaw μ n) := bdd_int (m2 hF) (b1 h)
    have hp (X) : |φ X * ψ X| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (hM X) (hM' X) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have iΦ : Integrable (fun Y => Φ Y^2) (iidLaw μ n) := bdd_int (M := 1) ((m2 hφ).pow_const 2)
      fun Y => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (b1 hM Y)
    have iΨ : Integrable (fun Y => Ψ Y^2) (iidLaw μ n) := bdd_int (M := 1) ((m2 hψ).pow_const 2)
      fun Y => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (b1 hM' Y)
    have iP : Integrable (fun Y => Φ Y * Ψ Y) (iidLaw μ n) :=
      bdd_int (M := 1) ((m2 hφ).mul (m2 hψ)) fun Y => by
        rw [abs_mul]; exact (mul_le_mul (b1 hM Y) (b1 hM' Y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have i1 : Integrable (fun Y => ∫ t, φ (Fin.cons t Y) * ψ (Fin.cons t Y) ∂μ) (iidLaw μ n) :=
      i (hφ.mul hψ) hp
    have i2 := i (hφ.pow_const 2) (q hM)
    have i3 := i (hψ.pow_const 2) (q hM')
    have h5 := (abs_integral_le_integral_abs (μ := iidLaw μ n)
      (f := fun Y => ∫ t, φ (Fin.cons t Y) * ψ (Fin.cons t Y) ∂μ - Φ Y * Ψ Y)).trans
      (integral_mono (i1.sub iP).abs (((i2.sub iΦ).add (i3.sub iΨ)).const_mul r) h4)
    rw [integral_const_mul] at h5
    simp only [Pi.add_apply, Pi.sub_apply] at h5
    have j1 : Integrable (fun Y => ∫ t, φ (Fin.cons t Y)^2 ∂μ - Φ Y^2) (iidLaw μ n) := i2.sub iΦ
    have j2 : Integrable (fun Y => ∫ t, ψ (Fin.cons t Y)^2 ∂μ - Ψ Y^2) (iidLaw μ n) := i3.sub iΨ
    rw [integral_sub i1 iP, integral_add j1 j2, integral_sub i2 iΦ,
      integral_sub i3 iΨ] at h5
    unfold vari at h3 ⊢
    rw [integral_cons (F := fun X => φ X * ψ X) (hφ.mul hψ) hp, integral_cons hφ hM, integral_cons hψ hM',
      integral_cons (F := fun X => φ X^2) (hφ.pow_const 2) (q hM),
      integral_cons (F := fun X => ψ X^2) (hψ.pow_const 2) (q hM')]
    rw [abs_le] at h3 h5 ⊢
    constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

/-- **Two events of disjoint small regions are nearly independent.** -/
theorem event_cov (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (hr : 0 < r)
    (hr2 : r ≤ 1/2) (h1 : μ.real A ≤ r) (h2 : μ.real B ≤ r) {R T : Set (Fin n → ℝ)}
    (hR : MeasurableSet R) (hT : MeasurableSet T) (hRA : ∀ X Y, SameOn A X Y → (X ∈ R ↔ Y ∈ R))
    (hTB : ∀ X Y, SameOn B X Y → (X ∈ T ↔ Y ∈ T)) :
    |(iidLaw μ n).real (R ∩ T) - (iidLaw μ n).real R * (iidLaw μ n).real T| ≤ 2*r := by
  classical
  have b (S : Set (Fin n → ℝ)) (X) : |S.indicator (fun _ => (1:ℝ)) X| ≤ 1 := by
    by_cases h : X ∈ S <;> simp [h]
  have e {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
      ∫ X, S.indicator (fun _ => (1:ℝ)) X ∂iidLaw μ n = (iidLaw μ n).real S := by
    rw [integral_indicator_const _ hS]; simp
  have h := cov_le hA hB hAB hr hr2 h1 h2 (measurable_const.indicator hR)
    (measurable_const.indicator hT) (b R) (b T)
    (fun X Y h => by by_cases h' : X ∈ R <;> simp [h', ← hRA X Y h])
    (fun X Y h => by by_cases h' : X ∈ T <;> simp [h', ← hTB X Y h])
  have e2 (X) : R.indicator (fun _ => (1:ℝ)) X * T.indicator (fun _ => (1:ℝ)) X =
      (R ∩ T).indicator (fun _ => (1:ℝ)) X := by
    by_cases h1 : X ∈ R <;> by_cases h2 : X ∈ T <;> simp [h1, h2]
  have e3 (S : Set (Fin n → ℝ)) (X) : S.indicator (fun _ => (1:ℝ)) X^2 =
      S.indicator (fun _ => (1:ℝ)) X := by by_cases h : X ∈ S <;> simp [h]
  simp only [e2, vari, e3] at h
  rw [e hR, e hT, e (hR.inter hT)] at h
  refine h.trans ?_
  have p1 : (iidLaw μ n).real R ≤ 1 := measureReal_le_one
  have p2 : (iidLaw μ n).real T ≤ 1 := measureReal_le_one
  nlinarith [sq_nonneg ((iidLaw μ n).real R), sq_nonneg ((iidLaw μ n).real T)]

end OracleCount.TautString

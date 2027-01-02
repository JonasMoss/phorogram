module

public import RegularSecond.Sharp.Bilinear

/-! # The noise of a quadratic form in the sample

Split the sample in two halves and take the second difference with an independent copy. Constants
and linear terms vanish, and an odd bilinear sum remains. -/

open MeasureTheory Set Real
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Put the two halves of a sample together. -/
def glue (p : ι → Prop) [DecidablePred p] (z : ({i // p i} → Ω) × ({i // ¬p i} → Ω)) : ι → Ω :=
  fun i => if h : p i then z.1 ⟨i, h⟩ else z.2 ⟨i, h⟩

theorem glue_mp (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (glue (Ω := Ω) p) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      (Measure.pi fun _ => μ) :=
  (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p).symm

theorem glue_sum (p : ι → Prop) [DecidablePred p] (z : ({i // p i} → Ω) × ({i // ¬p i} → Ω))
    (g : Ω → ℝ) : ∑ i, g (glue p z i) = ∑ a, g (z.1 a) + ∑ b, g (z.2 b) := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by simp [glue, a.2]
  · exact Finset.sum_congr rfl fun a _ => by simp [glue, a.2]

/-- The second difference of a kernel. -/
def dd (K : Ω → Ω → ℝ) (x y : Ω × Ω) : ℝ :=
  K x.1 y.1 - K x.2 y.1 - K x.1 y.2 + K x.2 y.2

/-- A quadratic form with a linear term. -/
def quad (c : ℝ) (K : Ω → Ω → ℝ) (l : Ω → ℝ) (X : ι → Ω) : ℝ :=
  c * ∑ a, ∑ b, K (X a) (X b) - ∑ a, l (X a)

theorem quad_glue (p : ι → Prop) [DecidablePred p] {c : ℝ} {K : Ω → Ω → ℝ} {l : Ω → ℝ}
    (hs : ∀ x y, K x y = K y x) (z : ({i // p i} → Ω) × ({i // ¬p i} → Ω)) :
    quad c K l (glue p z) = quad c K l z.1 + quad c K l z.2 +
      2 * c * ∑ a, ∑ b, K (z.1 a) (z.2 b) := by
  have h1 (x : Ω) := glue_sum p z fun y => K x y
  have h2 := glue_sum p z fun x => ∑ a, K x (z.1 a) + ∑ b, K x (z.2 b)
  simp only [quad, h1, h2, glue_sum p z l, Finset.sum_add_distrib]
  have h3 : ∑ b, ∑ a, K (z.2 b) (z.1 a) = ∑ a, ∑ b, K (z.1 a) (z.2 b) := by
    rw [Finset.sum_comm]; simp only [fun a b => hs (z.2 b) (z.1 a)]
  rw [h3]; ring

theorem measurable_quad {c : ℝ} {K : Ω → Ω → ℝ} {l : Ω → ℝ}
    (hK : Measurable fun p : Ω × Ω => K p.1 p.2) (hl : Measurable l) :
    Measurable (quad c K l : (ι → Ω) → ℝ) := by
  refine ((Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_).const_mul
    c).sub (Finset.measurable_sum _ fun a _ => hl.comp (measurable_pi_apply a))
  exact hK.comp (g := fun p : Ω × Ω => K p.1 p.2) (f := fun X : ι → Ω => (X a, X b))
    ((measurable_pi_apply a).prodMk (measurable_pi_apply b))

theorem quad_bdd {c : ℝ} {K : Ω → Ω → ℝ} {l : Ω → ℝ} {B D : ℝ} (hK : ∀ x y, |K x y| ≤ B)
    (hl : ∀ x, |l x| ≤ D) (X : ι → Ω) :
    |quad c K l X| ≤ |c| * (∑ _a : ι, ∑ _b : ι, B) + ∑ _a : ι, D := by
  refine (abs_sub _ _).trans (add_le_add ?_
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hl _)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => hK _ _))) (abs_nonneg c)

/-- One of the four mixed samples. -/
theorem mix_mp (p : ι → Prop) [DecidablePred p] {s t : Ω × Ω → Ω}
    (hs : MeasurePreserving s (μ.prod μ) μ) (ht : MeasurePreserving t (μ.prod μ) μ) :
    MeasurePreserving (fun z : ({i // p i} → Ω × Ω) × ({i // ¬p i} → Ω × Ω) =>
      glue p (fun a => s (z.1 a), fun b => t (z.2 b)))
      ((Measure.pi fun _ => μ.prod μ).prod (Measure.pi fun _ => μ.prod μ))
      (Measure.pi fun _ : ι => μ) :=
  (glue_mp p).comp ((measurePreserving_pi _ _ fun _ => hs).prod
    (measurePreserving_pi _ _ fun _ => ht))

theorem integral_add4 {T : Type*} [MeasurableSpace T] {ν : Measure T} {a b c d : T → ℝ}
    (ha : Integrable a ν) (hb : Integrable b ν) (hc : Integrable c ν) (hd : Integrable d ν) :
    ∫ z, (a z + b z + c z + d z) ∂ν = ∫ z, a z ∂ν + ∫ z, b z ∂ν + ∫ z, c z ∂ν + ∫ z, d z ∂ν := by
  rw [integral_add (f := fun z => a z + b z + c z) ((ha.add hb).add hc) hd,
    integral_add (f := fun z => a z + b z) (ha.add hb) hc, integral_add ha hb]

theorem decouple (p : ι → Prop) [DecidablePred p] {c : ℝ} (hc : 0 ≤ c) {K : Ω → Ω → ℝ}
    {l : Ω → ℝ} (hK : Measurable fun p : Ω × Ω => K p.1 p.2) (hl : Measurable l)
    {B D : ℝ} (hB : ∀ x y, |K x y| ≤ B) (hD : ∀ x, |l x| ≤ D) (hs : ∀ x y, K x y = K y x) :
    c * ∫ ω : {i // p i} → Ω × Ω, ∫ ρ : {i // ¬p i} → Ω × Ω, |∑ a, ∑ b, dd K (ω a) (ρ b)|
        ∂Measure.pi (fun _ => μ.prod μ) ∂Measure.pi (fun _ => μ.prod μ) ≤
      2 * ∫ X : ι → Ω, |quad c K l X| ∂Measure.pi (fun _ => μ) := by
  set P := Measure.pi fun _ : {i // p i} => μ.prod μ
  set R := Measure.pi fun _ : {i // ¬p i} => μ.prod μ
  set I := ∫ X : ι → Ω, |quad c K l X| ∂Measure.pi (fun _ => μ)
  let φ (s t : Ω × Ω → Ω) (z : ({i // p i} → Ω × Ω) × ({i // ¬p i} → Ω × Ω)) : ℝ :=
    quad c K l (glue p (fun a => s (z.1 a), fun b => t (z.2 b)))
  have mq := measurable_quad (ι := ι) (c := c) hK hl
  have h1 : MeasurePreserving (Prod.fst : Ω × Ω → Ω) (μ.prod μ) μ := measurePreserving_fst
  have h2 : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (μ.prod μ) μ := measurePreserving_snd
  have e {s t : Ω × Ω → Ω} (hs : MeasurePreserving s (μ.prod μ) μ)
      (ht : MeasurePreserving t (μ.prod μ) μ) : ∫ z, |φ s t z| ∂P.prod R = I :=
    mp_integral (mix_mp p hs ht) mq.abs
  have i {s t : Ω × Ω → Ω} (hs : MeasurePreserving s (μ.prod μ) μ)
      (ht : MeasurePreserving t (μ.prod μ) μ) : Integrable (fun z => |φ s t z|) (P.prod R) :=
    integrable_of_bdd (mq.comp (mix_mp (μ := μ) p hs ht).measurable).abs fun z => by
      rw [abs_abs]; exact quad_bdd hB hD _
  have key (z : ({i // p i} → Ω × Ω) × ({i // ¬p i} → Ω × Ω)) :
      2 * c * |∑ a, ∑ b, dd K (z.1 a) (z.2 b)| ≤
        |φ Prod.fst Prod.fst z| + |φ Prod.snd Prod.fst z| + |φ Prod.fst Prod.snd z| +
          |φ Prod.snd Prod.snd z| := by
    have h3 : 2 * c * ∑ a, ∑ b, dd K (z.1 a) (z.2 b) =
        φ Prod.fst Prod.fst z - φ Prod.snd Prod.fst z - φ Prod.fst Prod.snd z +
          φ Prod.snd Prod.snd z := by
      simp only [φ, quad_glue p hs, dd, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * c), ← abs_mul, h3]
    exact (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans
      (add_le_add_left (abs_sub _ _) _)) _)
  have mdd : Measurable fun z : ({i // p i} → Ω × Ω) × ({i // ¬p i} → Ω × Ω) =>
      ∑ a, ∑ b, dd K (z.1 a) (z.2 b) := by
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    have hk (s t : Ω × Ω → Ω) (hs : Measurable s) (ht : Measurable t) :
        Measurable fun z : ({i // p i} → Ω × Ω) × ({i // ¬p i} → Ω × Ω) =>
          K (s (z.1 a)) (t (z.2 b)) :=
      hK.comp (g := fun p : Ω × Ω => K p.1 p.2)
        (f := fun z : ({i // p i} → Ω × Ω) × ({i // ¬p i} → Ω × Ω) => (s (z.1 a), t (z.2 b)))
        ((hs.comp ((measurable_pi_apply a).comp measurable_fst)).prodMk
          (ht.comp ((measurable_pi_apply b).comp measurable_snd)))
    exact (((hk _ _ measurable_fst measurable_fst).sub (hk _ _ measurable_snd measurable_fst)).sub
      (hk _ _ measurable_fst measurable_snd)).add (hk _ _ measurable_snd measurable_snd)
  have isum := (((i h1 h1).add (i h2 h1)).add (i h1 h2)).add (i h2 h2)
  have idd : Integrable (fun z => |∑ a, ∑ b, dd K (z.1 a) (z.2 b)|) (P.prod R) := by
    refine integrable_of_bdd mdd.abs (B := ∑ _a : {i // p i}, ∑ _b : {i // ¬p i}, (4 * B))
      fun z => ?_
    rw [abs_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    have b1 := abs_le.mp (hB (z.1 a).1 (z.2 b).1)
    have b2 := abs_le.mp (hB (z.1 a).2 (z.2 b).1)
    have b3 := abs_le.mp (hB (z.1 a).1 (z.2 b).2)
    have b4 := abs_le.mp (hB (z.1 a).2 (z.2 b).2)
    rw [dd, abs_le]; constructor <;> linarith
  have h5 := integral_mono (idd.const_mul (2 * c)) isum key
  simp only [Pi.add_apply] at h5
  rw [integral_const_mul, integral_add4 (i h1 h1) (i h2 h1) (i h1 h2) (i h2 h2), e h1 h1, e h2 h1,
    e h1 h2, e h2 h2, integral_prod _ idd] at h5
  linarith

/-- **Noise.** A symmetric kernel that lives on S × S and has size one often enough gives a
quadratic form that no linear term can cancel. -/
theorem noise_lower {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c) {K : Ω → Ω → ℝ} {l : Ω → ℝ}
    (hK : Measurable fun p : Ω × Ω => K p.1 p.2) (hl : Measurable l) {B D : ℝ}
    (hB : ∀ x y, |K x y| ≤ B) (hD : ∀ x, |l x| ≤ D) (hs : ∀ x y, K x y = K y x)
    {S A : Set Ω} (hS : MeasurableSet S) (hA : MeasurableSet A) (h0 : ∀ x ∉ S, ∀ y, K x y = 0)
    (hS2 : μ.real S ≤ 1/2) {q r : ℝ} (hq0 : 0 ≤ q) (hr0 : 0 ≤ r) (hr : r ≤ μ.real A)
    (hq : ∀ y ∈ A, q ≤ μ.real {x | 1 ≤ |K x y|}) (hq1 : 6 ≤ n * q) (hr1 : 6 ≤ n * r) :
    c * (n * √(q * r)) ≤ 192 * ∫ X : Fin n → Ω, |quad c K l X| ∂Measure.pi (fun _ => μ) := by
  let p : Fin n → Prop := fun i => i.val < n / 2
  have hd := decouple (μ := μ) p hc hK hl hB hD hs
  have c0 : Fintype.card {i // p i} = n / 2 := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt]; omega
  have c0' : Fintype.card {i // ¬p i} = n - n / 2 := by
    rw [Fintype.card_subtype_compl, c0, Fintype.card_fin]
  have c1 : (n:ℝ) / 3 ≤ Fintype.card {i // p i} := by
    have : n ≤ 3 * (n / 2) := by omega
    have : (n:ℝ) ≤ 3 * (n / 2 : ℕ) := by exact_mod_cast this
    rw [c0]; linarith
  have c2 : (n:ℝ) / 3 ≤ Fintype.card {i // ¬p i} := by
    have : n ≤ 3 * (n - n / 2) := by omega
    have : (n:ℝ) ≤ 3 * (n - n / 2 : ℕ) := by exact_mod_cast this
    rw [c0']; linarith
  have hSc : 1/2 ≤ μ.real Sᶜ := by rw [probReal_compl_eq_one_sub hS]; linarith
  have h0' : ∀ y ∉ S, ∀ x, K x y = 0 := fun y hy x => by rw [hs, h0 y hy]
  have hp (U : Set Ω) : μ.real U / 2 ≤ (μ.prod μ).real (U ×ˢ Sᶜ) := by
    rw [measureReal_prod_prod]; nlinarith [measureReal_nonneg (μ := μ) (s := U)]
  have ht := two_level (ι := {i // p i}) (κ := {i // ¬p i}) (μ := μ.prod μ) (σ := Prod.swap)
    (Measure.measurePreserving_swap) (K := dd K) (B := 4 * B) (A := A ×ˢ Sᶜ) (q := q / 2)
    (r := r / 2) ?_ ?_ ?_ ?_ (hA.prod hS.compl) ?_ ?_ ?_ ?_
  · have h6 : (n:ℝ) / 6 * √(q * r) ≤
        √(Fintype.card {i // p i} * (q / 2)) * √(Fintype.card {i // ¬p i} * (r / 2)) := by
      rw [← sqrt_mul (by positivity)]
      refine le_sqrt_of_sq_le ?_
      rw [mul_pow, sq_sqrt (by positivity)]
      have : (n:ℝ) / 3 * (n / 3) ≤ Fintype.card {i // p i} * Fintype.card {i // ¬p i} := by
        gcongr
      nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hq0 hr0)]
    have h7 := mul_le_mul_of_nonneg_left (h6.trans ht) hc
    nlinarith
  · have hk (s t : Ω × Ω → Ω) (hs : Measurable s) (ht : Measurable t) :
        Measurable fun z : (Ω × Ω) × (Ω × Ω) => K (s z.1) (t z.2) :=
      hK.comp (g := fun p : Ω × Ω => K p.1 p.2)
        (f := fun z : (Ω × Ω) × (Ω × Ω) => (s z.1, t z.2))
        ((hs.comp measurable_fst).prodMk (ht.comp measurable_snd))
    exact (((hk _ _ measurable_fst measurable_fst).sub (hk _ _ measurable_snd measurable_fst)).sub
      (hk _ _ measurable_fst measurable_snd)).add (hk _ _ measurable_snd measurable_snd)
  · intro x y
    have b1 := abs_le.mp (hB x.1 y.1)
    have b2 := abs_le.mp (hB x.2 y.1)
    have b3 := abs_le.mp (hB x.1 y.2)
    have b4 := abs_le.mp (hB x.2 y.2)
    rw [dd, abs_le]; constructor <;> linarith
  · intro x y; simp only [dd, Prod.fst_swap, Prod.snd_swap]; ring
  · intro x y; simp only [dd, Prod.fst_swap, Prod.snd_swap]; ring
  · rintro y ⟨hy1, hy2⟩
    have h8 := hq _ hy1
    refine le_trans (by linarith [hp {x | 1 ≤ |K x y.1|}]) (measureReal_mono
      (s₁ := {x | 1 ≤ |K x y.1|} ×ˢ Sᶜ) ?_)
    rintro x ⟨hx1, hx2⟩
    simp only [mem_ofPred_eq, dd, h0 _ hx2, h0' _ hy2]
    simpa using hx1
  · linarith [hp A]
  · nlinarith
  · nlinarith

end OracleCount.RegularSecond

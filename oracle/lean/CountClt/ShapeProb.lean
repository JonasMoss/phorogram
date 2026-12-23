module

public import CountClt.OnePoint
public import CountClt.Envelope
public import CountClt.Cutter
public import CountClt.Force
public import Mathlib.Tactic

/-! # The shape has positive probability

`shape_prob`: each block has, with a probability bounded below, an observation x in its middle half
with the shape of `forced_knot`. The event and x depend on the counts in the block only. One local
unit is n^(-1/3) for every block, and heights are multiplied by Λ. So the shape does not depend on
the density. On the event the path also stays close to one Lipschitz curve in the whole block. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-! ### Paths from an observation -/

/-- Compensated number of observations before y. -/
def compL (F : ℝ → ℝ) (n : ℕ) (w : Batch) (y : ℝ) : ℝ := countIn (Iio y) w - n*F y

/-- Compensated number of observations up to y. -/
def compU (F : ℝ → ℝ) (n : ℕ) (w : Batch) (y : ℝ) : ℝ := countIn (Iic y) w - n*F y

/-- The path from x in local units, left values. -/
def pathL (F : ℝ → ℝ) (Λ : ℝ) (n : ℕ) (T : ℝ) (w : Batch) (x t : ℝ) : ℝ :=
  Λ*((compL F n w (x+t/T) - compL F n w x)/T)

/-- The path from x in local units, right values. -/
def pathU (F : ℝ → ℝ) (Λ : ℝ) (n : ℕ) (T : ℝ) (w : Batch) (x t : ℝ) : ℝ :=
  Λ*((compU F n w (x+t/T) - compL F n w x)/T)

section Paths
variable {F g : ℝ → ℝ} {δ T c d x y : ℝ} {n : ℕ} {w : Batch} {J : Set ℝ}

theorem mark_right (h : IsMark F g δ n T c d J w x) (h1 : x ≤ y) (h2 : y < d) :
    g (T*(y-x)) ≤ (compU F n w y - compL F n w x)/T ∧
      (compU F n w y - compL F n w x)/T ≤ g (T*(y-x)) + δ := by
  have h3 := h.2.2.1 y h1 h2
  have h4 : (countIn (Iic y) w : ℝ) = countIn (Iio x) w + 1 + countIn (Ioc x y) w := by
    have e1 := count_ioc_sub w x y
    have e2 := count_point_sub w x
    have e3 := countIn_mono (Iic_subset_Iic.mpr h1) w
    rw [h.2.1] at e2
    exact_mod_cast (by omega : countIn (Iic y) w = countIn (Iio x) w + 1 + countIn (Ioc x y) w)
  have h5 : compU F n w y - compL F n w x = 1 + countIn (Ioc x y) w - n*(F y - F x) := by
    rw [compU, compL, h4]; ring
  rwa [h5]

theorem mark_left (h : IsMark F g δ n T c d J w x) (h1 : c ≤ y) (h2 : y ≤ x) :
    g (T*(y-x)) ≤ (compL F n w y - compL F n w x)/T ∧
      (compL F n w y - compL F n w x)/T ≤ g (T*(y-x)) + δ := by
  have h3 := h.2.2.2 y h1 h2
  have h4 : (countIn (Iio x) w : ℝ) = countIn (Iio y) w + countIn (Ico y x) w := by
    have e1 := count_ico_sub w y x
    have e3 := countIn_mono (Iio_subset_Iio h2) w
    exact_mod_cast (by omega : countIn (Iio x) w = countIn (Iio y) w + countIn (Ico y x) w)
  have h5 : compL F n w y - compL F n w x = n*(F x - F y) - countIn (Ico y x) w := by
    rw [compL, compL, h4]; ring
  rwa [h5]

/-- Left values to the right of x, by a limit from the left. -/
theorem mark_right' (h : IsMark F g δ n T c d J w x) (hF : Continuous F) (hg : Continuous g)
    (h1 : x < y) (h2 : y ≤ d) : g (T*(y-x)) ≤ (compL F n w y - compL F n w x)/T ∧
      (compL F n w y - compL F n w x)/T ≤ g (T*(y-x)) + δ := by
  have e : ∀ᶠ v in 𝓝[<] y, g (T*(v-x)) ≤ (countIn (Iio y) w - n*F v - compL F n w x)/T ∧
      (countIn (Iio y) w - n*F v - compL F n w x)/T ≤ g (T*(v-x)) + δ := by
    filter_upwards [count_left w y, Ioo_mem_nhdsLT h1] with v hv hv'
    have := mark_right h hv'.1.le (hv'.2.trans_le h2)
    rwa [compU, hv] at this
  have l1 : Tendsto (fun v => (countIn (Iio y) w - n*F v - compL F n w x)/T) (𝓝[<] y)
      (𝓝 ((compL F n w y - compL F n w x)/T)) :=
    ((show Continuous fun v => (countIn (Iio y) w - n*F v - compL F n w x)/T by
      fun_prop).tendsto y).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun v => g (T*(v-x))) (𝓝[<] y) (𝓝 (g (T*(y-x)))) :=
    ((show Continuous fun v => g (T*(v-x)) by fun_prop).tendsto y).mono_left nhdsWithin_le_nhds
  exact ⟨le_of_tendsto_of_tendsto l2 l1 (e.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto l1 (l2.add_const δ) (e.mono fun _ h => h.2)⟩

/-- Right values to the left of x, by a limit from the right. -/
theorem mark_left' (h : IsMark F g δ n T c d J w x) (hF : Continuous F) (hg : Continuous g)
    (h1 : c ≤ y) (h2 : y < x) : g (T*(y-x)) ≤ (compU F n w y - compL F n w x)/T ∧
      (compU F n w y - compL F n w x)/T ≤ g (T*(y-x)) + δ := by
  have e : ∀ᶠ v in 𝓝[>] y, g (T*(v-x)) ≤ (countIn (Iic y) w - n*F v - compL F n w x)/T ∧
      (countIn (Iic y) w - n*F v - compL F n w x)/T ≤ g (T*(v-x)) + δ := by
    filter_upwards [count_right w y, Ioo_mem_nhdsGT h2] with v hv hv'
    have := mark_left h (h1.trans hv'.1.le) hv'.2.le
    rwa [compL, hv.1] at this
  have l1 : Tendsto (fun v => (countIn (Iic y) w - n*F v - compL F n w x)/T) (𝓝[>] y)
      (𝓝 ((compU F n w y - compL F n w x)/T)) :=
    ((show Continuous fun v => (countIn (Iic y) w - n*F v - compL F n w x)/T by
      fun_prop).tendsto y).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun v => g (T*(v-x))) (𝓝[>] y) (𝓝 (g (T*(y-x)))) :=
    ((show Continuous fun v => g (T*(v-x)) by fun_prop).tendsto y).mono_left nhdsWithin_le_nhds
  exact ⟨le_of_tendsto_of_tendsto l2 l1 (e.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto l1 (l2.add_const δ) (e.mono fun _ h => h.2)⟩

/-! ### The target curve -/

/-- It climbs from 0 to M, falls after 1, and follows -|t|/4 from 1+ρ on. -/
def target (C₁ M ρ t : ℝ) : ℝ :=
  max (-|t|/4) (min (C₁*|t|) (M - (M+1)/ρ*(|t|-1)))

variable {C₁ M ρ γ Λ : ℝ}

theorem target_zero (hM : 0 < M) (hρ : 0 < ρ) : target C₁ M ρ 0 = 0 := by
  have : 0 < (M+1)/ρ := by positivity
  rw [target, abs_zero, mul_zero, neg_zero, zero_div,
    min_eq_left (by linarith : (0:ℝ) ≤ M - (M+1)/ρ*(0-1)), max_self]

theorem target_near (hM : 0 < M) (hρ : 0 < ρ) {t : ℝ} (ht : |t| ≤ 1) :
    min (C₁*|t|) M ≤ target C₁ M ρ t := by
  have : 0 < (M+1)/ρ := by positivity
  exact (min_le_min_left _ (by nlinarith)).trans (le_max_right _ _)

theorem target_ge (t : ℝ) : -|t|/4 ≤ target C₁ M ρ t := le_max_left _ _

theorem target_far (hM : 0 < M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {t : ℝ} (ht : 1+ρ ≤ |t|) :
    target C₁ M ρ t = -|t|/4 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  have h1 : 1 ≤ (M+1)/ρ := by rw [le_div_iff₀ hρ]; linarith
  have h2 : (M+1)/ρ*ρ = M+1 := div_mul_cancel₀ _ hρ.ne'
  nlinarith

theorem target_lip (hC : 0 < C₁) (hM : 0 < M) (hρ : 0 < ρ) :
    LipK (C₁ + (M+1)/ρ + 1) (target C₁ M ρ) := by
  intro s t
  have hK : 0 < (M+1)/ρ := by positivity
  unfold target
  set k := (M+1)/ρ
  have h := abs_abs_sub_abs_le s t
  have h0 := abs_nonneg (|s|-|t|)
  have h1 : |(-|s|/4) - (-|t|/4)| ≤ (C₁+k+1) * |(|s|-|t|)| := by
    rw [show (-|s|/4) - (-|t|/4) = (-(1/4))*(|s|-|t|) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [abs_neg, abs_of_pos (by norm_num)]; linarith
  have h2 : |(C₁*|s| - C₁*|t|)| ≤ (C₁+k+1) * |(|s|-|t|)| := by
    rw [← mul_sub, abs_mul, abs_of_pos hC]
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  have h3 : |(M - k*(|s|-1)) - (M - k*(|t|-1))| ≤ (C₁+k+1) * |(|s|-|t|)| := by
    rw [show (M - k*(|s|-1)) - (M - k*(|t|-1)) = -k*(|s|-|t|) by ring, abs_mul, abs_neg,
      abs_of_pos hK]
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  exact ((abs_max_sub_max_le_max _ _ _ _).trans (max_le h1
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le h2 h3)))).trans
      (mul_le_mul_of_nonneg_left h (by positivity))

/-! ### The shape at a mark -/

/-- At a mark the path is close to the target in the whole block. -/
theorem mark_close (hΛ : 0 < Λ) (hT : 0 < T) (hF : Continuous F)
    (hG : Continuous (target C₁ M ρ))
    (h : IsMark F (fun t => target C₁ M ρ t/Λ) (γ/Λ) n T c d J w x) {t : ℝ} (h0 : t ≠ 0)
    (h1 : c ≤ x+t/T) :
    (x+t/T ≤ d → target C₁ M ρ t ≤ pathL F Λ n T w x t ∧
      pathL F Λ n T w x t ≤ target C₁ M ρ t + γ) ∧
    (x+t/T < d → target C₁ M ρ t ≤ pathU F Λ n T w x t ∧
      pathU F Λ n T w x t ≤ target C₁ M ρ t + γ) := by
  have hg : Continuous fun t => target C₁ M ρ t/Λ := hG.div_const _
  have e : T*(x+t/T-x) = t := by rw [add_sub_cancel_left, mul_div_cancel₀ _ hT.ne']
  have conv {z : ℝ} (h : target C₁ M ρ (T*(x+t/T-x))/Λ ≤ z ∧
      z ≤ target C₁ M ρ (T*(x+t/T-x))/Λ + γ/Λ) :
      target C₁ M ρ t ≤ Λ*z ∧ Λ*z ≤ target C₁ M ρ t + γ := by
    rw [e, ← add_div, div_le_iff₀ hΛ, le_div_iff₀ hΛ] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rcases h0.lt_or_gt with h0 | h0
  · have h2 : x+t/T < x := by linarith [div_neg_of_neg_of_pos h0 hT]
    exact ⟨fun _ => conv (mark_left h h1 h2.le), fun _ => conv (mark_left' h hF hg h1 h2)⟩
  · have h2 : x < x+t/T := by linarith [div_pos h0 hT]
    exact ⟨fun h3 => conv (mark_right' h hF hg h2 h3), fun h3 => conv (mark_right h h2.le h3)⟩

theorem pathL_zero : pathL F Λ n T w x 0 = 0 := by simp [pathL]

theorem pathU_zero (h : countIn {x} w = 1) : pathU F Λ n T w x 0 = Λ/T := by
  have h1 : (countIn (Iic x) w : ℝ) = countIn (Iio x) w + 1 := by
    have := count_point_sub w x
    exact_mod_cast (by omega : countIn (Iic x) w = countIn (Iio x) w + 1)
  rw [pathU, zero_div, add_zero, compU, compL, h1]; ring

theorem mark_shape (hΛ : 0 < Λ) (hT : 0 < T) (hF : Continuous F) (hC : 0 < C₁) (hM : 0 < M)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ : 0 < γ)
    (h : IsMark F (fun t => target C₁ M ρ t/Λ) (γ/Λ) n T c d J w x) {R : ℝ} (hR : 2 ≤ R)
    (h1 : c ≤ x - R/T) (h2 : x + R/T < d) :
    CountClt.Shape (pathL F Λ n T w x) (pathU F Λ n T w x) C₁ M R ρ γ := by
  have key (t : ℝ) (h0 : 0 < |t|) (ht : |t| ≤ R) :
      ∀ z ∈ ({pathL F Λ n T w x t, pathU F Λ n T w x t} : Set ℝ),
        target C₁ M ρ t ≤ z ∧ z ≤ target C₁ M ρ t + γ := by
    have h3 := abs_le.mp ht
    have h4 : t/T ≤ R/T := div_le_div_of_nonneg_right h3.2 hT.le
    have h5 : -(R/T) ≤ t/T := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right h3.1 hT.le
    obtain ⟨h6, h7⟩ := mark_close hΛ hT hF (target_lip hC hM hρ).cont h (abs_pos.mp h0)
      (by linarith)
    rintro z (rfl | rfl)
    · exact h6 (by linarith)
    · exact h7 (by linarith)
  refine ⟨pathL_zero, ?_, fun t h3 h4 z hz => ?_, fun t h3 h4 z hz => ?_, fun t h3 h4 z hz => ?_⟩
  · rw [pathU_zero h.2.1]; positivity
  · exact (target_near hM hρ h4.le).trans (key t h3 (by linarith) z hz).1
  · have := (key t (by linarith) (by linarith) z hz).1
    linarith [target_ge (C₁ := C₁) (M := M) (ρ := ρ) t]
  · have := key t (by linarith) h4 z hz
    rw [target_far hM hρ hρ1 h3] at this
    exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩

end Paths

/-! ### The event for a block -/

/-- Block [c,d) has an observation with the shape. The distance to the target is at most γ. -/
def shapeEvent (F : ℝ → ℝ) (Λ C₁ M ρ γ b : ℝ) (n : ℕ) (c d : ℝ) : Set Batch :=
  markEvent F (fun t => target C₁ M ρ t/Λ) (γ/Λ) n ((n:ℝ)^(1/3:ℝ)) c d (min (1/2) (b/8))

/-- The observation with the shape. -/
def shapeMark (F : ℝ → ℝ) (Λ C₁ M ρ γ b : ℝ) (n : ℕ) (c d : ℝ) (w : Batch) : ℝ :=
  sInf {x | IsMark F (fun t => target C₁ M ρ t/Λ) (γ/Λ) n ((n:ℝ)^(1/3:ℝ)) c d
    (strip ((n:ℝ)^(1/3:ℝ)) c d (min (1/2) (b/8))) w x}

/-- **Lemma 3.** The event uses the data in the block only and has probability at least q. The
position x of the mark uses these data only and lies in the middle half. The path from x has the
shape of `forced_knot`, and it is close to the target up to both ends of the block. The number q
and the bound for n serve all laws between lo and hi. -/
theorem shape_prob_unif {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) {Λ C₁ M ρ γ b : ℝ}
    (hΛ : 0 < Λ) (hC : 0 < C₁) (hM : 0 < M) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hγ : 0 < γ) (hb : 0 < b) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ n : ℕ in atTop, ∀ (μ : Measure ℝ)
      [IsProbabilityMeasure μ] [NullSingletonClass μ], Steady μ lo hi → ∀ c d, IsBlock n b c d →
      MeasurableSet[countField (Ico c d)] (shapeEvent (lawTime μ) Λ C₁ M ρ γ b n c d) ∧
      q ≤ (poissonSample μ n).real (shapeEvent (lawTime μ) Λ C₁ M ρ γ b n c d) ∧
      (∀ w w' : Batch, (∀ S, MeasurableSet S → S ⊆ Ico c d → countIn S w' = countIn S w) →
        shapeMark (lawTime μ) Λ C₁ M ρ γ b n c d w' =
          shapeMark (lawTime μ) Λ C₁ M ρ γ b n c d w) ∧
      ∀ w ∈ shapeEvent (lawTime μ) Λ C₁ M ρ γ b n c d,
        let x := shapeMark (lawTime μ) Λ C₁ M ρ γ b n c d w
        let L := pathL (lawTime μ) Λ n ((n:ℝ)^(1/3:ℝ)) w x
        let U := pathU (lawTime μ) Λ n ((n:ℝ)^(1/3:ℝ)) w x
        (3*c + d)/4 ≤ x ∧ x ≤ (c + 3*d)/4 ∧ countIn {x} w = 1 ∧
        (∀ R, 2 ≤ R → R < b/4 → CountClt.Shape L U C₁ M R ρ γ) ∧
        ∀ t, t ≠ 0 → c ≤ x + t/(n:ℝ)^(1/3:ℝ) →
          (x + t/(n:ℝ)^(1/3:ℝ) ≤ d → target C₁ M ρ t ≤ L t ∧ L t ≤ target C₁ M ρ t + γ) ∧
          (x + t/(n:ℝ)^(1/3:ℝ) < d → target C₁ M ρ t ≤ U t ∧ U t ≤ target C₁ M ρ t + γ) := by
  have hK : 0 < (C₁ + (M+1)/ρ + 1)/Λ := by positivity
  have hlip := target_lip hC hM hρ
  have hg : LipK ((C₁ + (M+1)/ρ + 1)/Λ) fun t => target C₁ M ρ t/Λ := fun s t => by
    rw [← sub_div, abs_div, abs_of_pos hΛ, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hlip s t) hΛ.le
  set j := min (1/2) (b/8)
  have hj : 0 < j := by positivity
  obtain ⟨q, N, hq, h⟩ := curve_prob_unif hlo hhi hK hb (show 0 < γ/Λ by positivity) hj
    (min_le_right _ _)
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨q, hq, ?_⟩
  filter_upwards [h1.eventually_ge_atTop 1, h1.eventually_ge_atTop N] with n hT1 hN μ _ _ hμ c d hB
  obtain ⟨hc, hd, hb1, hb2⟩ := hB
  have hn : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  unfold shapeEvent shapeMark
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by linarith
  have hFc := continuous_lawTime μ
  have hjb : j ≤ b/8 := min_le_right _ _
  have hpos (t : ℝ) (h0 : 0 < |t|) (ht : |t| ≤ j) : 0 < target C₁ M ρ t/Λ :=
    div_pos ((lt_min (mul_pos hC h0) hM).trans_le (target_near hM hρ
      (ht.trans ((min_le_left _ _).trans (by norm_num))))) hΛ
  have hjT : T*(j/T) = j := mul_div_cancel₀ _ hT.ne'
  -- the strip is in the middle of the block
  have hmid (x) (hx : x ∈ strip T c d j) : (3*c+d)/4 ≤ x ∧ x ≤ (c+3*d)/4 := by
    have h3 : c < d := by by_contra! h4; nlinarith
    have h4 : j/T ≤ (d-c)/8 := by rw [div_le_iff₀ hT]; linarith
    constructor <;> linarith [hx.1, hx.2]
  have hcd : c < d := by by_contra! h4; nlinarith
  have hJ : strip T c d j ⊆ Ico c d := fun x hx => by
    obtain ⟨h3, h4⟩ := hmid x hx
    exact ⟨by linarith, by linarith⟩
  refine ⟨markEvent_field hFc hg.cont hT hJ, h μ hμ _ n T c d hg (by
    rw [target_zero hM hρ, zero_div]) hpos hT hN hn hc hd hb1 hb2, fun w w' hw => ?_,
    fun w hw => ?_⟩
  · congr 1; ext x; exact isMark_congr hJ hw
  obtain ⟨y, hy⟩ := hw
  have hs : {x | IsMark (lawTime μ) (fun t => target C₁ M ρ t/Λ) (γ/Λ) n T c d (strip T c d j) w x}
      = {y} := by
    ext x
    refine ⟨fun hx => mark_unique hJ hT hFc hg.cont (fun x hx y hy => ?_) hpos hx hy,
      fun hx => hx ▸ hy⟩
    have := mul_le_mul_of_nonneg_left (show y - x ≤ j/T by linarith [hx.1, hy.2]) hT.le
    linarith
  rw [hs, csInf_singleton]
  obtain ⟨h3, h4⟩ := hmid y hy.1
  refine ⟨h3, h4, hy.2.1, fun R hR hRb => ?_, fun t h0 h1 =>
    mark_close hΛ hT hFc hlip.cont hy h0 h1⟩
  have h5 : R/T < (d-c)/4 := by rw [div_lt_iff₀ hT]; linarith
  exact mark_shape hΛ hT hFc hC hM hρ hρ1 hγ hy hR (by linarith) (by linarith)

/-- **Lemma 3** for one law. -/
theorem shape_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {lo hi : ℝ}
    (hμ : Steady μ lo hi) {Λ C₁ M ρ γ b : ℝ}
    (hΛ : 0 < Λ) (hC : 0 < C₁) (hM : 0 < M) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hγ : 0 < γ) (hb : 0 < b) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ n : ℕ in atTop, ∀ c d, IsBlock n b c d →
      MeasurableSet[countField (Ico c d)] (shapeEvent (lawTime μ) Λ C₁ M ρ γ b n c d) ∧
      q ≤ (poissonSample μ n).real (shapeEvent (lawTime μ) Λ C₁ M ρ γ b n c d) ∧
      (∀ w w' : Batch, (∀ S, MeasurableSet S → S ⊆ Ico c d → countIn S w' = countIn S w) →
        shapeMark (lawTime μ) Λ C₁ M ρ γ b n c d w' =
          shapeMark (lawTime μ) Λ C₁ M ρ γ b n c d w) ∧
      ∀ w ∈ shapeEvent (lawTime μ) Λ C₁ M ρ γ b n c d,
        let x := shapeMark (lawTime μ) Λ C₁ M ρ γ b n c d w
        let L := pathL (lawTime μ) Λ n ((n:ℝ)^(1/3:ℝ)) w x
        let U := pathU (lawTime μ) Λ n ((n:ℝ)^(1/3:ℝ)) w x
        (3*c + d)/4 ≤ x ∧ x ≤ (c + 3*d)/4 ∧ countIn {x} w = 1 ∧
        (∀ R, 2 ≤ R → R < b/4 → CountClt.Shape L U C₁ M R ρ γ) ∧
        ∀ t, t ≠ 0 → c ≤ x + t/(n:ℝ)^(1/3:ℝ) →
          (x + t/(n:ℝ)^(1/3:ℝ) ≤ d → target C₁ M ρ t ≤ L t ∧ L t ≤ target C₁ M ρ t + γ) ∧
          (x + t/(n:ℝ)^(1/3:ℝ) < d → target C₁ M ρ t ≤ U t ∧ U t ≤ target C₁ M ρ t + γ) := by
  obtain ⟨q, hq, h⟩ := shape_prob_unif hμ.pos hμ.hi_pos hΛ hC hM hρ hρ1 hγ hb
  exact ⟨q, hq, h.mono fun n h => h μ hμ⟩

/-- The densities of the class satisfy the hypothesis on the law. -/
theorem Bounds.steady {f : ℝ → ℝ} {lo hi Λ : ℝ} (h : Bounds f lo hi Λ) (hf : Continuous f)
    (hd : H1Density f) : Steady (densLaw f) lo hi where
  pos := h.lo_pos
  low x y hx hxy hy := by rw [densLaw_time hd hx hxy hy]; exact (h.mass hf hx hxy hy).1
  high x y hx hxy hy := by rw [densLaw_time hd hx hxy hy]; exact (h.mass hf hx hxy hy).2

end OracleCount.CLT

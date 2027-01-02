import CountCurve.AnchorLimit
import CountCurve.HalvesLimit

/-! # Equal bins added to the list, at one sample size

The list has a fit with k bins and k equal bins for every k with k w ≤ 1. The correction is the
scaled split gap for the first kind and 2k/n for the second. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {n b : ℕ} {w v τ σ C a Λ l₀ : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {R' Z' : (Fin b → ℝ) → ℝ} {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}
  {d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ} {m : Numbers w → Numbers v}
  {s : Fin b ⊕ Fin b → Fin n} {K : (Fin n → ℝ) → Numbers w ⊕ Numbers w}

/-- The number of bins of a member of the joint list. -/
def jointSize : Numbers w ⊕ Numbers w → ℕ
  | .inl k => k
  | .inr k => k

/-- The joint list: the fits c, and equal bins. -/
def joint (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) :
    ∀ i : Numbers w ⊕ Numbers w, (Fin n → ℝ) → Fin (jointSize i + 1) → ℝ
  | .inl k => c k
  | .inr k => fun _ => evenCuts k

/-- The correction: the scaled split gap for the fits, and 2k/n for k equal bins. -/
def jointCorrection (d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ)
    (s : Fin b ⊕ Fin b → Fin n) (m : Numbers w → Numbers v) (X : Fin n → ℝ) :
    Numbers w ⊕ Numbers w → ℝ
  | .inl k => b*v/(n*w)*splitGap (d (m k)) (part₁ s X) (part₂ s X)
  | .inr k => 2*(k:ℕ)/n

/-- K minimises the score plus the correction over the joint list. -/
structure JointChoice (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ) (s : Fin b ⊕ Fin b → Fin n)
    (m : Numbers w → Numbers v) (K : (Fin n → ℝ) → Numbers w ⊕ Numbers w) : Prop where
  meas : ∀ i, MeasurableSet {X | K X = i}
  best : ∀ X i, score X (cutBins (joint c (K X) X)) + jointCorrection d s m X (K X) ≤
    score X (cutBins (joint c i X)) + jointCorrection d s m X i

theorem joint_cuts (hc : Fits w τ c) (i : Numbers w ⊕ Numbers w) (X : Fin n → ℝ) :
    WideCuts w (joint c i X) := by
  rcases i with k | k
  · exact (hc.near k X).wide
  · exact evenCuts_wide k.2.1 k.2.2

theorem joint_meas (h : H1Density f) (hw : 0 < w) (hc : Fits w τ c) (i : Numbers w ⊕ Numbers w) :
    Measurable (listLoss f (joint c) i) := by
  rcases i with k | k
  · exact hc.loss_meas hw h k
  · exact loss_meas_fixed (ClassRule.h1_cont h) measurable_const fun X =>
      (evenCuts_wide k.2.1 k.2.2).cuts hw

variable (H : Control f n w C a R Z) (H' : Control f b v C a R' Z') (h : H1Density f) (hC : 0 < C)
  (ha : 0 < a) (hw : Scale n w τ Λ) (hv : Scale b v σ Λ) (hs : Function.Injective s)
  (hc : Fits w τ c) (hd : Fits v σ d) (hm : ∀ k, |m k*v - k*w| ≤ v)
include H H' h hC ha hw hv hs hc hd hm

/-- The loss of the choice from the joint list. -/
theorem joint_env (hK : JointChoice c d s m K) (hΛ : 0 ≤ Λ) (hl : 0 < l₀) (hlow : l₀ ≤ n*w*w^2) :
    ∀ᵐ X ∂sampleLaw f n, n*w*listLoss f (joint c) (K X) X ≤
      lossSize C a Λ l₀*envs w v Z Z' s X := by
  have hs0 : 0 < n*w := zero_lt_one.trans_le hw.one
  have hn : (0:ℝ) < n := (pos_iff_pos_of_mul_pos hs0).mpr hw.pos
  let e := errRate C a Λ l₀
  have he : 0 < e := by simp only [e, errRate]; positivity
  have he1 : e ≤ 1/32 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [show 0 ≤ C*Λ/(a*l₀) by positivity])
  obtain ⟨o, ho⟩ := exists_low H h hC hw hc hΛ fun X => (envs_ge (s := s) H H' hw hv X).1
  filter_upwards [corrected_env H H' h hC ha hw hv hs hc hd hm hΛ hl hlow, H.cross_le h hw.pos hC he,
    ho] with X h1 h3 h2
  have bound : ∀ i, |n*w*(gapOf f X (cutBins (joint c i X)) - jointCorrection d s m X i) -
      2*(n*w*R X)| ≤ errSize C a Λ l₀*envs w v Z Z' s X + n*w*listLoss f (joint c) i X/2 := by
    rintro (k | k)
    · exact h1 k
    have hW : WideCuts w (evenCuts k) := evenCuts_wide k.2.1 k.2.2
    have h4 := h3 k (evenCuts k) X hW
    rw [← half_gap' h (hW.cuts hw.pos)] at h4
    change |_| ≤ _ + e*(listLoss f (joint c) (.inr k) X + w^2) at h4
    change |n*w*(gapOf f X (cutBins (evenCuts k)) - 2*(k:ℕ)/n) - 2*(n*w*R X)| ≤ _
    have l0 : 0 ≤ n*w*listLoss f (joint c) (.inr k) X := mul_nonneg hs0.le (histLoss_nonneg _ _ _)
    set L := listLoss f (joint c) (.inr k) X
    have h5 : n*w*|gapOf f X (cutBins (evenCuts k))/2 - R X| ≤
        C/e*(n*w*Z X) + e*(n*w*L) + e*Λ := by
      refine (mul_le_mul_of_nonneg_left h4 hs0.le).trans ?_
      have := mul_le_mul_of_nonneg_left hw.bound he.le
      linarith
    have h6 := scaled_abs hs0 h5
    have e1 : n*w*(gapOf f X (cutBins (evenCuts k)) - 2*(k:ℕ)/n) - 2*(n*w*R X) =
        2*(n*w*(gapOf f X (cutBins (evenCuts k))/2 - R X)) - 2*((k:ℕ)*w) := by
      have : n*w*(2*(k:ℕ)/n) = 2*((k:ℕ)*w) := by field_simp
      rw [mul_sub, this]; ring
    have hz : 0 ≤ n*w*Z X := mul_nonneg hs0.le (H.nonneg X)
    obtain ⟨g1, g2⟩ := envs_ge (s := s) H H' hw hv X
    unfold env at g1
    set E := envs w v Z Z' s X
    have p1 : C/e*(n*w*Z X) ≤ C/e*E := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have p2 : e*(n*w*L) ≤ 1/32*(n*w*L) := mul_le_mul_of_nonneg_right he1 l0
    have p3 : e*Λ ≤ 1/32*Λ := mul_le_mul_of_nonneg_right he1 hΛ
    have p4 : Λ*1 ≤ Λ*E := mul_le_mul_of_nonneg_left (by linarith) hΛ
    have p5 : 0 ≤ C*E := by positivity
    have e2 : errSize C a Λ l₀*E = 2*(C/e*E) + Λ*E + C*E + 2*E := by simp only [errSize]; ring
    have k1 : (k:ℕ)*w ≤ 1 := k.2.2
    have k0 : 0 ≤ (k:ℕ)*w := mul_nonneg (Nat.cast_nonneg _) hw.pos.le
    rw [e1, e2, abs_le]
    constructor <;> linarith [h6.1, h6.2]
  refine (loss_of_regret ?_ (bound (K X)) (bound (.inl o)) h2).trans_eq
    (by unfold lossSize; ring)
  have := mul_le_mul_of_nonneg_left (hK.best X (.inl o)) hs0.le
  change n*w*histLoss f X _ - n*w*histLoss f X _ ≤ _
  unfold gapOf
  linarith

theorem joint_int (hK : JointChoice c d s m K) (hΛ : 0 ≤ Λ) (hl : 0 < l₀) (hlow : l₀ ≤ n*w*w^2) :
    Integrable (fun X => listLoss f (joint c) (K X) X) (sampleLaw f n) ∧
    Integrable (hindsight f (joint c)) (sampleLaw f n) ∧
    a*w^2 ≤ ∫ X, hindsight f (joint c) X ∂sampleLaw f n ∧
    ∫ X, hindsight f (joint c) X ∂sampleLaw f n ≤
      ∫ X, listLoss f (joint c) (K X) X ∂sampleLaw f n := by
  have := sampleLaw_prob h n
  have := numbers_finite hw.pos
  have hs0 : 0 < n*w := zero_lt_one.trans_le hw.one
  obtain ⟨-, m1, -, -, -⟩ := envs_moments H H' h hC hw hv hs
  have hm1 : Measurable fun X => listLoss f (joint c) (K X) X := by
    intro t ht
    have e : (fun X => listLoss f (joint c) (K X) X) ⁻¹' t =
        ⋃ i, {X | K X = i} ∩ listLoss f (joint c) i ⁻¹' t := by ext X; simp
    rw [e]
    exact MeasurableSet.iUnion fun i => (hK.meas i).inter (joint_meas h hw.pos hc i ht)
  have l0 : ∀ i X, 0 ≤ listLoss f (joint c) i X := fun i X => histLoss_nonneg _ _ _
  have i1 : Integrable (fun X => listLoss f (joint c) (K X) X) (sampleLaw f n) := by
    refine ((m1.const_mul (lossSize C a Λ l₀)).div_const (n*w)).mono' hm1.aestronglyMeasurable ?_
    filter_upwards [joint_env H H' h hC ha hw hv hs hc hd hm hK hΛ hl hlow] with X hX
    rw [Real.norm_of_nonneg (l0 _ _), le_div_iff₀ hs0]; linarith
  have hle : ∀ X, hindsight f (joint c) X ≤ listLoss f (joint c) (K X) X := fun X =>
    ciInf_le ⟨0, forall_mem_range.mpr fun i => l0 i X⟩ _
  have hlo : ∀ X, a*w^2 ≤ hindsight f (joint c) X := fun X => by
    have : Nonempty (Numbers w ⊕ Numbers w) := ⟨K X⟩
    refine le_ciInf fun i => ?_
    have h1 := H.low X (jointSize i) (joint c i X) ((joint_cuts hc i X).cuts hw.pos)
    have h2 : 1 ≤ jointSize i ∧ (jointSize i:ℝ)*w ≤ 1 := by
      rcases i with k | k <;> exact k.2
    have h3 : (0:ℝ) < jointSize i := by exact_mod_cast h2.1
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    calc a*w^2*(jointSize i:ℝ)^2 = a*((jointSize i:ℝ)*w)^2 := by ring
      _ ≤ a*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg h3.le hw.pos.le) h2.2) ha.le
      _ = a := mul_one a
  have i2 : Integrable (hindsight f (joint c)) (sampleLaw f n) :=
    i1.mono' (Measurable.iInf fun i => joint_meas h hw.pos hc i).aestronglyMeasurable
      (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (le_trans (by have := hw.pos; positivity) (hlo X))]; exact hle X)
  refine ⟨i1, i2, ?_, integral_mono i2 i1 hle⟩
  simpa using integral_mono (integrable_const (a*w^2)) i2 hlo

theorem joint_regret (hK : JointChoice c d s m K) (hΛ : 0 ≤ Λ) (hl : 0 < l₀)
    (hlow : l₀ ≤ n*w*w^2) {G : ℝ → ℝ} {δ t q : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hq : 0 < q)
    (hvδ : v ≤ δ/2)
    (full : (sampleLaw f n).real (gapBad f c G (fun k => m k*v) δ t) ≤ t)
    (half : (sampleLaw f b).real (gapBad f d G (fun j => j*v) (δ/2) t) ≤ t)
    (cross : ((sampleLaw f b).prod (sampleLaw f b)).real (crossBad f d (δ/2) t) ≤ t)
    (even : (sampleLaw f n).real (evenBad f n w δ t) ≤ t) :
    n*w*(∫ X, listLoss f (joint c) (K X) X ∂sampleLaw f n -
        ∫ X, hindsight f (joint c) X ∂sampleLaw f n) ≤
      8*t + lossSize C a Λ l₀*(q*(9*(2*C+2)) +
        (6*t + lossSize C a Λ l₀*(9*(2*C+2))/(a*l₀/δ^2))/q) := by
  have := sampleLaw_prob h n
  have := sampleLaw_prob h b
  have hw0 := hw.pos
  have hv0 := hv.pos
  have := numbers_finite hw0
  have hs0 : 0 < n*w := zero_lt_one.trans_le hw.one
  have hs1 : 0 < b*v := zero_lt_one.trans_le hv.one
  obtain ⟨m0, m1, m2, m3, m4⟩ := envs_moments H H' h hC hw hv hs
  obtain ⟨i1, i2, -, -⟩ := joint_int H H' h hC ha hw hv hs hc hd hm hK hΛ hl hlow
  have P := parts_law (n := n) h hs
  have P₁ : MeasurePreserving (part₁ s) (sampleLaw f n) (sampleLaw f b) :=
    measurePreserving_fst.comp P
  have P₂ : MeasurePreserving (part₂ s) (sampleLaw f n) (sampleLaw f b) :=
    measurePreserving_snd.comp P
  have P' : MeasurePreserving (fun X => (part₂ s X, part₁ s X)) (sampleLaw f n)
      ((sampleLaw f b).prod (sampleLaw f b)) := Measure.measurePreserving_swap.comp P
  let U := gapBad f c G (fun k => m k*v) δ t ∪ (evenBad f n w δ t ∪
    (part₁ s ⁻¹' gapBad f d G (fun j => j*v) (δ/2) t ∪
    (part₂ s ⁻¹' gapBad f d G (fun j => j*v) (δ/2) t ∪
    ((fun X => (part₁ s X, part₂ s X)) ⁻¹' crossBad f d (δ/2) t ∪
      (fun X => (part₂ s X, part₁ s X)) ⁻¹' crossBad f d (δ/2) t))))
  have hU : (sampleLaw f n).real U ≤ 6*t := by
    have u1 := (pull_le P₁ _).trans half
    have u2 := (pull_le P₂ _).trans half
    have u3 := (pull_le P _).trans cross
    have u4 := (pull_le P' _).trans cross
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add full ((measureReal_union_le _ _).trans (add_le_add even
      ((measureReal_union_le _ _).trans (add_le_add u1 ((measureReal_union_le _ _).trans
        (add_le_add u2 ((measureReal_union_le _ _).trans (add_le_add u3 u4)))))))))
          |>.trans_eq (by ring)
  refine list_regret (L := fun i => listLoss f (joint c) i) (z := fun i => jointSize i*w) (δ := δ)
    (g := fun i X => gapOf f X (cutBins (joint c i X)) - jointCorrection d s m X i) (U := U)
    (Y := envs w v Z Z' s) (t := 8*t) (A := a*l₀/δ^2) hs0 (by positivity) (by positivity)
    (lossSize_pos hC ha hΛ hl) hq
    (fun i X => histLoss_nonneg _ _ _) i1 i2 (fun X o => ?_)
    (fun X => by linarith [(envs_ge (s := s) H H' hw hv X).2]) m0 m1 m2 m3 m4
    (joint_env H H' h hC ha hw hv hs hc hd hm hK hΛ hl hlow) (ae_of_all _ fun X i hi => ?_) hU
    fun X hX i j hi hj => ?_
  · have := hK.best X o
    unfold gapOf listLoss; linarith
  · have hk0 : (0:ℝ) < jointSize i := by
      rcases i with k | k <;> exact_mod_cast k.2.1
    have h3 := H.low X (jointSize i) (joint c i X) ((joint_cuts hc i X).cuts hw0)
    have h4 : w^2/δ^2 ≤ 1/(jointSize i:ℝ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc _ = ((jointSize i:ℝ)*w)^2 := by ring
        _ ≤ δ^2 := pow_le_pow_left₀ (by positivity) hi.le 2
    calc a*l₀/δ^2 ≤ a*(n*w*w^2)/δ^2 := by gcongr
      _ = n*w*a*(w^2/δ^2) := by ring
      _ ≤ n*w*a*(1/(jointSize i:ℝ)^2) := by gcongr
      _ = n*w*(a/(jointSize i:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hs0.le
  · obtain ⟨x1, x2⟩ := not_or.mp hX
    obtain ⟨x0, x2⟩ := not_or.mp x2
    obtain ⟨x2, x3⟩ := not_or.mp x2
    obtain ⟨x3, x4⟩ := not_or.mp x3
    obtain ⟨x4, x5⟩ := not_or.mp x4
    suffices key : ∀ i, δ ≤ jointSize i*w → |n*w*(gapOf f X (cutBins (joint c i X)) -
        jointCorrection d s m X i) - 2*(n*w*center f X)| ≤ 4*t by
      have a1 := abs_le.mp (key i hi)
      have a2 := abs_le.mp (key j hj)
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    rintro (k | k) hk
    · have hk : δ ≤ (k:ℕ)*w := hk
      have low : δ/2 ≤ m k*v := by linarith [(abs_le.mp (hm k)).1]
      change |n*w*(gapOf f X (cutBins (c k X)) -
        b*v/(n*w)*splitGap (d (m k)) (part₁ s X) (part₂ s X)) - _| ≤ _
      have y1 : |n*w*(gapOf f X (cutBins (c k X)) - 2*center f X) - G (m k*v)| ≤ t := by
        by_contra hlt; exact x1 ⟨k, hk, not_le.mp hlt⟩
      have y : ∀ V, V ∉ gapBad f d G (fun j => j*v) (δ/2) t →
          |b*v*(gapOf f V (cutBins (d (m k) V)) - 2*center f V) - G (m k*v)| ≤ t := fun V hV => by
        by_contra hlt; exact hV ⟨m k, low, not_le.mp hlt⟩
      have z : ∀ V W, (V, W) ∉ crossBad f d (δ/2) t →
          |b*v*(crossErr f V W (d (m k) V) - center f W)| ≤ t := fun V W hV => by
        rw [abs_mul, abs_of_pos hs1]
        by_contra hlt; exact hV ⟨m k, low, (not_le.mp hlt).le⟩
      have cut : ∀ i V, BinNumber.Cuts (d i V) := fun i V => (hd.near i V).wide.cuts hv0
      have y2 := y _ x2
      have y3 := y _ x3
      have z1 := z _ _ x4
      have z3 := z _ _ x5
      rw [splitGap_eq h (cut _ _) (cut _ _)]
      generalize part₁ s X = V at *
      generalize part₂ s X = W at *
      have e : ∀ x y : ℝ, n*w*(x - b*v/(n*w)*y) = n*w*x - b*v*y := fun x y => by
        have := hs0.ne'
        rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ this]
      rw [e]
      rw [abs_le] at y1 y2 y3 z1 z3 ⊢
      constructor <;> linarith [y1.1, y1.2, y2.1, y2.2, y3.1, y3.2, z1.1, z1.2, z3.1, z3.2]
    · have y1 : n*w*|gapOf f X (cutBins (evenCuts k)) - 2*center f X - 2*(k:ℕ)/n| ≤ t := by
        by_contra hlt; exact x0 ⟨k, hk, (not_le.mp hlt).le⟩
      have y2 := scaled_abs hs0 y1
      change |n*w*(gapOf f X (cutBins (evenCuts k)) - 2*(k:ℕ)/n) - _| ≤ _
      rw [abs_le]; constructor <;> linarith [y2.1, y2.2]

end OracleCount.CountCurve

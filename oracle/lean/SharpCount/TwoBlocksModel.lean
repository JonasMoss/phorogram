module

public import SharpCount.InnerStep
public import SharpRisk.BlockLimit

/-! # The gain from a tube penalty in the model

The gain is the change of the optimum divided by η. Here it is written as a bounded continuous
function of the normalized counts of a block, as `SharpRisk.vecCost` does for the cost. The mean of
the gain at the limit law is a difference quotient of `tiltRisk`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {m : ℕ} {a a₁ b δ η : ℝ}

/-- Pairs i < j ≤ m. -/
def steps (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m+1) ×ˢ Finset.range (m+1)).filter fun p => p.1 < p.2

theorem mem_steps {p : ℕ × ℕ} : p ∈ steps m ↔ p.1 < p.2 ∧ p.2 ≤ m := by
  simp only [steps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Change of an optimum per unit of η, when η r is added to the cost c. -/
def gain (η : ℝ) (c r : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  (opt (fun i j => c i j + η * r i j) m - opt c m) / η

theorem gain_bound (hη : η ≠ 0) {c r : ℕ → ℕ → ℝ} {K : ℝ}
    (h : ∀ i j, i < j → j ≤ m → |r i j| ≤ K) : |gain η c r m| ≤ (steps m).card * K := by
  have h0 : 0 < |η| := abs_pos.mpr hη
  rw [gain, abs_div, div_le_iff₀ h0]
  refine (opt_lip_lt _ _ m).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (K*|η|) fun p hp => ?_).trans_eq
    (by rw [nsmul_eq_mul]; unfold steps; ring)
  have hp := mem_steps.mp hp
  rw [add_sub_cancel_left, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ _ hp.1 hp.2) h0.le

/-- The gain is stable under small changes of the cost and of the tube mass. -/
theorem gain_near (hη : η ≠ 0) (c r c' r' : ℕ → ℕ → ℝ) (m : ℕ) :
    |gain η c r m - gain η c' r' m| ≤ ∑ p ∈ steps m,
      (2/|η| * |c p.1 p.2 - c' p.1 p.2| + |r p.1 p.2 - r' p.1 p.2|) := by
  have h0 : 0 < |η| := abs_pos.mpr hη
  have h1 := opt_lip_lt (fun i j => c i j + η * r i j) (fun i j => c' i j + η * r' i j) m
  have h2 := opt_lip_lt c c' m
  have e : gain η c r m - gain η c' r' m =
      ((opt (fun i j => c i j + η * r i j) m - opt (fun i j => c' i j + η * r' i j) m) -
        (opt c m - opt c' m)) / η := by unfold gain; ring
  rw [e, abs_div, div_le_iff₀ h0, Finset.sum_mul]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h3 : |c p.1 p.2 + η * r p.1 p.2 - (c' p.1 p.2 + η * r' p.1 p.2)| ≤
      |c p.1 p.2 - c' p.1 p.2| + |η| * |r p.1 p.2 - r' p.1 p.2| := by
    rw [← abs_mul]
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1; ring
  have h4 : (2/|η| * |c p.1 p.2 - c' p.1 p.2| + |r p.1 p.2 - r' p.1 p.2|) * |η| =
      2 * |c p.1 p.2 - c' p.1 p.2| + |η| * |r p.1 p.2 - r' p.1 p.2| := by field_simp
  rw [h4]; linarith

/-! ### Tube mass as a function of the normalized counts -/

/-- Argument of the kernel at the cell l of the step i → j, with normalized counts ξ. -/
def vecArg (a₁ δ : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) (i j l : ℕ) : ℝ :=
  √δ * ((∑ p ∈ Finset.Ico i l, vecExt ξ p) -
    ((l:ℝ)-i)/((j:ℝ)-i) * ∑ p ∈ Finset.Ico i j, vecExt ξ p) -
      a₁/2 * (((l:ℝ)-i)*δ) * (((j:ℝ)-l)*δ)

/-- Tube mass with normalized counts ξ. -/
def vecTube (a a₁ b δ : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) (i j : ℕ) : ℝ :=
  b * δ * ∑ l ∈ Finset.Ico i j, tri a (vecArg a₁ δ ξ i j l)

theorem vecTube_continuous (a a₁ b δ : ℝ) (i j : ℕ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin m) => vecTube a a₁ b δ ξ i j := by
  have := fun l => vecExt_continuous (m := m) l
  have := tri_cts a
  unfold vecTube vecArg; fun_prop

theorem vecTube_limit (a a₁ : ℝ) (hb : 0 ≤ b) (g : ℕ → ℝ) {i j : ℕ} (hj : j ≤ m) :
    vecTube a a₁ b δ (limitVec b m g) i j = tubeStep a a₁ b δ g i j := by
  have h {l : ℕ} (hl : l ≤ m) :
      ∑ p ∈ Finset.Ico i l, vecExt (limitVec b m g) p = √b * ∑ p ∈ Finset.Ico i l, g p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have : p < m := (Finset.mem_Ico.mp hp).2.trans_le hl
    simp [vecExt, this, limitVec]
  unfold vecTube tubeStep vecArg
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  rw [h hj, h ((Finset.mem_Ico.mp hl).2.le.trans hj), Real.sqrt_mul hb]
  congr 1; ring

theorem tube_top (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (F : ℕ → ℝ) {i j : ℕ} (hj : j ≤ m) :
    |b * δ * ∑ l ∈ Finset.Ico i j, tri a (F l)| ≤ b * δ * (m * (1/a)) := by
  have h0 : 0 ≤ ∑ l ∈ Finset.Ico i j, tri a (F l) := Finset.sum_nonneg fun l _ => tri_pos' ha _
  rw [abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ (1/a) fun l _ => tri_top ha _).trans ?_
  rw [nsmul_eq_mul, Nat.card_Ico]
  have : ((j-i:ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.sub_le j i).trans hj
  gcongr

/-- The gain in the model as a function of the normalized counts. -/
def vecGain (a a₁ b δ η : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  gain η (vecCost a₁ δ ξ) (vecTube a a₁ b δ ξ) m

theorem vecGain_continuous (a a₁ b δ η : ℝ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin m) => vecGain a a₁ b δ η ξ := by
  have h1 := fun i j => vecCost_continuous (m := m) a₁ δ i j
  have h2 := fun i j => vecTube_continuous (m := m) a a₁ b δ i j
  exact ((opt_continuous (fun i j => (h1 i j).add ((h2 i j).const_mul η)) m).sub
    (opt_continuous h1 m)).div_const η

theorem vecGain_bound (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hη : η ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    |vecGain a a₁ b δ η ξ| ≤ (steps m).card * (b * δ * (m * (1/a))) :=
  gain_bound hη fun _ _ _ hj => tube_top ha hb hδ _ hj

/-! ### The mean at the limit law -/

/-- The mean gain in the model with slope a₁, density b, cells of width δ. -/
def gainRisk (a a₁ b δ η : ℝ) (m : ℕ) : ℝ :=
  (tiltRisk a a₁ b δ η m - modelRisk a₁ b δ m) / η

theorem tubeStep_continuous (a a₁ b δ : ℝ) (i j : ℕ) :
    Continuous fun g => tubeStep a a₁ b δ g i j := by
  have := tri_cts a
  unfold tubeStep; fun_prop

theorem gain_mean (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hη : η ≠ 0) :
    ∫ g, gain η (modelCost a₁ b δ g) (tubeStep a a₁ b δ g) m ∂gaussLaw =
      gainRisk a a₁ b δ η m := by
  have hc : Continuous fun g => opt (fun i j => modelCost a₁ b δ g i j +
      η * tubeStep a a₁ b δ g i j) m :=
    opt_continuous (fun i j => (by unfold modelCost; fun_prop : Continuous fun g : ℕ → ℝ =>
      modelCost a₁ b δ g i j).add ((tubeStep_continuous a a₁ b δ i j).const_mul η)) m
  have h1 := modelOpt_integrable a₁ b δ m
  have h2 : Integrable (fun g => opt (fun i j => modelCost a₁ b δ g i j +
      η * tubeStep a a₁ b δ g i j) m) gaussLaw := by
    refine (h1.abs.add (integrable_const (|η| * ((steps m).card * (b*δ*(m*(1/a))))))).mono'
      hc.measurable.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    have h3 := gain_bound (m := m) hη (c := modelCost a₁ b δ g) (r := tubeStep a a₁ b δ g)
      fun i j _ hj => tube_top ha hb hδ _ hj
    rw [gain, abs_div, div_le_iff₀ (abs_pos.mpr hη)] at h3
    have h4 := abs_sub_abs_le_abs_sub (opt (fun i j => modelCost a₁ b δ g i j +
      η * tubeStep a a₁ b δ g i j) m) (opt (modelCost a₁ b δ g) m)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    linarith
  unfold gain gainRisk
  rw [integral_div, integral_sub h2 h1]
  rfl

theorem vecGain_mean (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hη : η ≠ 0) :
    ∫ ξ, vecGain a a₁ b δ η ξ ∂gaussLaw.map (limitVec b m) = gainRisk a a₁ b δ η m := by
  rw [integral_map (limitVec_measurable b m).aemeasurable
    (vecGain_continuous _ _ _ _ _).aestronglyMeasurable, ← gain_mean ha hb hδ hη]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have e1 : opt (vecCost a₁ δ (limitVec b m g)) m = opt (modelCost a₁ b δ g) m :=
    opt_congr fun i j _ hj => vecCost_limit _ _ hb g hj
  have e2 : opt (fun i j => vecCost a₁ δ (limitVec b m g) i j +
      η * vecTube a a₁ b δ (limitVec b m g) i j) m =
      opt (fun i j => modelCost a₁ b δ g i j + η * tubeStep a a₁ b δ g i j) m :=
    opt_congr fun i j _ hj => by rw [vecCost_limit _ _ hb g hj, vecTube_limit _ _ hb g hj]
  simp only [vecGain, gain, e1, e2]

/-! ### The sign of the slope -/

theorem gaussLaw_neg : gaussLaw.map (fun g l => -g l) = gaussLaw := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => gaussianReal 0 1)
    (f := fun _ y => -y) (fun _ => measurable_neg)
  have h1 : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by
    simp [gaussianReal_map_neg]
  simp only [h1] at h
  exact h

theorem tri_neg (a x : ℝ) : tri a (-x) = tri a x := by unfold tri; rw [abs_neg]

theorem modelCost_neg (a₁ b δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) :
    modelCost (-a₁) b δ (fun l => -g l) i j = modelCost a₁ b δ g i j := by
  unfold modelCost; rw [Finset.sum_neg_distrib, neg_sq, neg_sq]

theorem tubeStep_neg (a a₁ b δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) :
    tubeStep a (-a₁) b δ (fun l => -g l) i j = tubeStep a a₁ b δ g i j := by
  unfold tubeStep
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [← tri_neg]
  simp only [Finset.sum_neg_distrib]
  congr 1; ring

theorem gainRisk_neg (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hη : η ≠ 0) (a₁ : ℝ) (m : ℕ) :
    gainRisk a (-a₁) b δ η m = gainRisk a a₁ b δ η m := by
  have hc : Continuous fun g => gain η (modelCost (-a₁) b δ g) (tubeStep a (-a₁) b δ g) m := by
    have h1 (i j) : Continuous fun g : ℕ → ℝ => modelCost (-a₁) b δ g i j := by
      unfold modelCost; fun_prop
    exact ((opt_continuous (fun i j => (h1 i j).add
      ((tubeStep_continuous a (-a₁) b δ i j).const_mul η)) m).sub
        (opt_continuous h1 m)).div_const η
  rw [← gain_mean ha hb hδ hη, ← gain_mean ha hb hδ hη]
  conv_lhs => rw [← gaussLaw_neg]
  have hm : Measurable fun (g : ℕ → ℝ) l => -g l := by fun_prop
  rw [integral_map hm.aemeasurable hc.measurable.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [gain, modelCost_neg, tubeStep_neg]
  rw [show modelCost (-a₁) b δ (fun l => -g l) = modelCost a₁ b δ g from
    funext₂ (modelCost_neg a₁ b δ g)]

theorem gainRisk_abs (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hη : η ≠ 0) (a₁ : ℝ) (m : ℕ) :
    gainRisk a |a₁| b δ η m = gainRisk a a₁ b δ η m := by
  rcases abs_choice a₁ with h | h <;> rw [h]
  exact gainRisk_neg ha hb hδ hη a₁ m

end OracleCount.SharpCount

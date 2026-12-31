import Greedy.Observed
import Greedy.Refit

/-! # Transfer to the sample law, in the original risk units -/

open Filter MeasureTheory OracleCount OracleCount.GeneralPilot GreedyLimits
  GreedyCoverage GreedySufficiency GreedyRisk GreedyGeometry GreedyEmpirical
open scoped Topology
noncomputable section
namespace GreedyBridge

abbrev Grid := ∀ n : ℕ, ℕ → Sample n → ℝ
abbrev Estimator := ∀ n : ℕ, Sample n → ℝ → ℝ

def scaled (L : Loss) : Loss := fun n X => (n:ℝ)^(2/3:ℝ) * L n X

def scaledGrid (g : Grid) : Grid := fun n m X => (n:ℝ)^(2/3:ℝ) * g n m X

def lossAt (f : ℝ → ℝ) (H : Estimator) : Loss := fun n X => sqDist (H n X) f

def risk (f : ℝ → ℝ) (L : Loss) (n : ℕ) : ℝ :=
  (n:ℝ)^(2/3:ℝ) * ∫ X, L n X ∂sampleLaw f n

def free (f : ℝ → ℝ) : Loss := fun _ X => oracleLoss f X

/-- Both conclusions in the original normalization, with the excess
taken inside the expectation on the very same observations. -/
def Conclusion (f : ℝ → ℝ) (L : Loss) (C : ℝ) : Prop :=
  Tendsto (risk f L) atTop (𝓝 C) ∧
  Tendsto (risk f (fun n X => L n X - oracleLoss f X)) atTop (𝓝 0)

structure Laws (f : ℝ → ℝ) (g : Grid) (C : ℝ) : Prop where
  grid : ∀ n : ℕ, 0 < n → ∀ G : ℕ, 0 < G →
    Integrable (g n G) (sampleLaw f n) ∧ ∀ X, 0 ≤ g n G X
  oracle : Tendsto (risk f (free f)) atTop (𝓝 C)
  fine : ∀ G : ℕ → ℕ, Tendsto (fun n => (G n:ℝ)/scale n) atTop atTop →
    Tendsto (risk f (fun n => g n (G n))) atTop (𝓝 C)

variable {f : ℝ → ℝ} {js : ℕ → List ℕ} {F : Trees} {g : Grid} {C : ℝ} {L : Loss}

structure Admissible (f : ℝ → ℝ) (L : Loss) : Prop where
  int : ∀ᶠ n in atTop, Integrable (L n) (sampleLaw f n)
  lower : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, oracleLoss f X ≤ L n X

/-- The comparison with every fixed grid, at the level of the bounds for the sites, gives both limits. -/
theorem conclude (hf : H1Density f) (laws : Laws f g C)
    (hc : SiteConditions (sampleLaw f) (scaled L) (scaledGrid g)) (ha : Admissible f L) :
    Conclusion f L C := by
  have hp := sampleLaw_prob hf
  obtain ⟨_,_,hi⟩ := oracle_risk hf
  have hi' : ∀ᶠ n in atTop, Integrable (scaled L n) (sampleLaw f n) :=
    ha.int.mono fun _ h => h.const_mul _
  have hb : ∀ᶠ n in atTop, ∀ m : ℕ, 0 < m →
      Integrable (scaledGrid g n m) (sampleLaw f n) ∧
      0 ≤ ∫ X, scaledGrid g n m X ∂sampleLaw f n := by
    filter_upwards [eventually_gt_atTop 0] with n hn m hm
    obtain ⟨h1,h2⟩ := laws.grid n hn m hm
    exact ⟨h1.const_mul _,integral_nonneg fun X => mul_nonneg (by positivity) (h2 X)⟩
  have hfine (G : ℕ → ℕ) (hG : Tendsto (fun n => (G n:ℝ)/scale n) atTop atTop) :
      Tendsto (fun n => ∫ X, scaledGrid g n (G n) X ∂sampleLaw f n) atTop (𝓝 C) := by
    simp only [scaledGrid,integral_const_mul]
    exact laws.fine G hG
  have hlo : ∀ᶠ n in atTop, risk f (free f) n ≤ ∫ X, scaled L n X ∂sampleLaw f n := by
    filter_upwards [eventually_gt_atTop 0,ha.int,ha.lower] with n hn h1 h2
    unfold scaled risk free
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae (hi n hn).1 h1 h2) (by positivity)
  obtain ⟨hlim,he⟩ := sharp laws.oracle hfine hlo (comparison hi' hb hc)
  refine ⟨?_,he.congr' ?_⟩
  · simp only [scaled,integral_const_mul] at hlim
    exact hlim
  · filter_upwards [eventually_gt_atTop 0,ha.int] with n hn h1
    unfold risk scaled free
    rw [integral_const_mul,integral_sub h1 (hi n hn).1,mul_sub]

theorem recovery (hf : H1Density f) (laws : Laws f g C) (hs : Small js) (hd : Diverse js)
    (ht : Regular (sampleLaw f) js F)
    (hg : Grids (sampleLaw f) F (scaled L) (scaledGrid g))
    (ha : Admissible f L) :
    Conclusion f L C :=
  have := sampleLaw_prob hf
  conclude hf laws (conditions hs hd ht hg) ha

/-- Once integrability and the oracle lower bound hold, no tail or
moment condition appears in the inputs about the rounded grid sites. -/
theorem recovery_one (hf : H1Density f) (laws : Laws f g C)
    (hs : Small js) (hd : Diverse js) (h1 : ∀ᶠ n in atTop, 1 ∈ js n)
    (ht : TreeWindows (sampleLaw f) js F)
    (hg : Observed f F (scaled L) (scaledGrid g)) (ha : Admissible f L) :
    Conclusion f L C := by
  have hp := sampleLaw_prob hf
  exact recovery hf laws hs hd ht.regular ((hg.windows hf).grids h1 ht) ha

/-- The comparison fit P can use the unknown target. H need only beat
it for the pilot, using the same observations and candidate pool. -/
theorem refit {q P H : Estimator} (hf : H1Density f) (laws : Laws f g C)
    (hq : PilotRisk f q) (ha : Admissible f (lossAt f P))
    (hP : Conclusion f (lossAt f P) C)
    (hcmp : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      MemLp (P n X) 2 unitVol ∧ MemLp (H n X) 2 unitVol ∧
      sqDist (H n X) (q n X) ≤ sqDist (P n X) (q n X) ∧
      oracleLoss f X ≤ sqDist (H n X) f)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (lossAt f H n) (sampleLaw f n)) :
    Conclusion f (lossAt f H) C :=
  GreedyRefit.pilot_transfer hf hq ha.int hcmp hm laws.oracle hP.1

end GreedyBridge

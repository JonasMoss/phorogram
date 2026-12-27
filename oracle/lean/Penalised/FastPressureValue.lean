module
public import Penalised.FastAttainedLower
public import Penalised.FastOuterSkip
import Mathlib.Tactic

/-! An exact pressure for the realised long-bin loss. The supremum runs over all valid partitions and the original fitted partition is only tested at zero tilt. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureValue
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedFamily OuterCode
open scoped Classical

variable {n : ℕ} {f : ℝ → ℝ} {w α γ p h L v B : ℝ} {D : Bins}

def charge (γ : ℝ) (f : ℝ → ℝ) (h L : ℝ) (X : Fin n → ℝ) (D : Bins) :=
  (h⁻¹)^2 * powerLoss γ (mix γ n) (ext f) X (longs D (h/L^6))

def scoreAt (α γ : ℝ) (f : ℝ → ℝ) (h L p v : ℝ) (X : Fin n → ℝ) (D : Bins) :=
  h * criterion α p X D - v * charge γ f h L X D

def value (α γ : ℝ) (f : ℝ → ℝ) (w h L p v : ℝ) (X : Fin n → ℝ) :=
  sSup {s | ∃ D, Valid w D ∧ scoreAt α γ f h L p v X D = s}

def pressure (α γ : ℝ) (f : ℝ → ℝ) (n : ℕ) (w h L p v : ℝ) :=
  ∫ X, value α γ f w h L p v X ∂data f n

def Bounded (n : ℕ) (α γ : ℝ) (f : ℝ → ℝ) (w h L p v : ℝ) :=
  ∃ B : ℝ, ∀ (X : Fin n → ℝ) D, Valid w D → |scoreAt α γ f h L p v X D| ≤ B

private theorem filtered (g : (Fin n → ℝ) → ℝ × ℝ → ℝ)
    (hg : Measurable (fun q : (Fin n → ℝ) × ℝ × ℝ => g q.1 q.2)) (t : ℝ) :
    Measurable fun q : (Fin n → ℝ) × Code => ∑ e ∈ longs (decode q.2) t, g q.1 e := by
  simp_rw [longs,Finset.sum_filter]
  refine sum_meas measurable_snd (g := fun q e =>
    if ¬ e.2-e.1 ≤ t then g q.1 e else 0) ?_
  intro e he
  exact Measurable.ite (measurableSet_le (he.snd.sub he.fst) measurable_const).compl
    (hg.comp (measurable_fst.prodMk he)) measurable_const

private theorem charge_meas (hf : Continuous (ext f)) (hg : 0 ≤ γ) (n : ℕ) (h L : ℝ) :
    Measurable fun q : (Fin n → ℝ) × Code => charge γ f h L q.1 (decode q.2) :=
  (filtered (MarkedBase.cell γ (ext f)) (MarkedMeas.cell_meas (n := n) hf hg)
    (h/L^6)).const_mul ((h⁻¹)^2)

theorem code (hf : Continuous (ext f)) (hg : 0 ≤ γ) (n : ℕ) (α h L p v : ℝ) :
    Measurable fun q : (Fin n → ℝ) × Code => scoreAt α γ f h L p v q.1 (decode q.2) :=
  ((criterion_meas α p n).const_mul h).sub ((charge_meas hf hg n h L).const_mul v)

theorem major (hb : Bounded n α γ f w h L p v) (X : Fin n → ℝ) (hd : Valid w D) :
    scoreAt α γ f h L p v X D ≤ value α γ f w h L p v X := by
  obtain ⟨M,hM⟩ := hb
  refine le_csSup ⟨M,?_⟩ ⟨D,hd,rfl⟩
  rintro _ ⟨E,hE,rfl⟩
  exact (le_abs_self _).trans (hM X E hE)

theorem below (X : Fin n → ℝ) (hd : Valid w D)
    (hb : ∀ E, Valid w E → scoreAt α γ f h L p v X E ≤ B) :
    value α γ f w h L p v X ≤ B := by
  refine csSup_le ⟨_,D,hd,rfl⟩ ?_
  rintro _ ⟨E,hE,rfl⟩
  exact hb E hE

theorem measurable {μ : Measure (Fin n → ℝ)} [SFinite μ] (hf : Continuous (ext f))
    (hg : 0 ≤ γ) (hu : w ≤ 1) (hb : Bounded n α γ f w h L p v) :
    AEMeasurable (value α γ f w h L p v) μ := by
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Ioi
  intro t
  let S := {q : (Fin n → ℝ) × Code |
    Valid w (decode q.2) ∧ t < scoreAt α γ f h L p v q.1 (decode q.2)}
  have hs : MeasurableSet S := (measurable_snd (valid_meas w)).inter
    (measurableSet_lt measurable_const (code hf hg n α h L p v))
  have eq : (value α γ f w h L p v) ⁻¹' Ioi t = {X | ∃ c, (X,c) ∈ S} := by
    ext X
    change t < value α γ f w h L p v X ↔ _
    constructor
    · intro ht
      by_contra h
      refine ht.not_ge (below X (OuterSkip.unit_fits hu le_rfl le_rfl).1 ?_)
      intro E he
      exact le_of_not_gt fun a => h ⟨encode E,by simpa [S] using And.intro he a⟩
    rintro ⟨c,hc,ht⟩
    exact ht.trans_le (major hb X hc)
  rw [eq]
  exact ScanWinMeas.projects S hs

theorem integrable {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hf : Continuous (ext f))
    (hg : 0 ≤ γ) (hu : w ≤ 1) (hb : Bounded n α γ f w h L p v) :
    Integrable (value α γ f w h L p v) μ := by
  have hm := measurable (μ := μ) hf hg hu hb
  obtain ⟨M,hM⟩ := hb
  have hd := (OuterSkip.unit_fits hu le_rfl le_rfl).1
  refine (integrable_const M).mono' hm.aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(abs_le.mp (hM X _ hd)).1.trans (major ⟨M,hM⟩ X hd),
    below X hd fun E he => (le_abs_self _).trans (hM X E he)⟩


theorem support_point (X : Fin n → ℝ) (hh : 0 ≤ h)
    (hb : Bounded n α γ f w h L p v) (hf : NearMax w 1 (criterion α p X) D) :
    value α γ f w h L p 0 X ≤ value α γ f w h L p v X + v * charge γ f h L X D + h := by
  refine below X hf.valid fun E he => ?_
  have hu := major hb X hf.valid
  unfold scoreAt at *
  linarith only [hu,mul_le_mul_of_nonneg_left (hf.bound E he) hh]

theorem bounds {N : ℕ → ℕ} {L h W : ℕ → ℝ} {S : Bins} {b U : ℝ}
    (reg : Regime atTop N L h W) (hf : H1Density f) (P : Conditions f D S b U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∀ᶠ i in atTop, ∀ p v, Bounded (N i) α γ f (W i) (h i) (L i) p v := by
  obtain ⟨_,H⟩ := model hf P
  obtain ⟨C,_,k,hb⟩ := MarkedCrude.polynomial reg H.dens H.positive hg
  filter_upwards [hb,reg.pos_w] with i hi hw p v
  obtain ⟨M,hM⟩ := OuterSkip.score_bound (N i) hw ha p 1
  simp only [one_rpow,div_one] at hM
  refine ⟨|h i| * M + |v| * |(h i)⁻¹^2| * (C*(N i:ℝ)^k + C*(N i:ℝ)^k),?_⟩
  intro X E hv
  have he : bins E 1 univ = E := by
    ext e
    rw [MarkedBase.mem_bins]
    refine ⟨And.left,fun h => ?_⟩
    obtain ⟨hl,_,hr⟩ := hv.1.proper e h
    exact ⟨h,by linarith,trivial⟩
  have he' : loss γ (ext f) X E 1 univ =
      powerLoss γ (mix γ (N i)) (ext f) X E := by rw [loss,he]; rfl
  have hh := hi X E 1 univ hv
  rw [he',MarkedSplit.pointwise _ _ _ _ (h i/L i^6)] at hh
  have hs := hi X E (h i/L i^6) univ hv
  refine (abs_sub _ _).trans ?_
  rw [charge,abs_mul,abs_mul,abs_mul,← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (hM X E hv) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hh,abs_le.mp hs])

end OracleCount.Penalised.Extreme.Fast.PressureValue

module
public import HistogramAIC.LikelihoodPrice
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! Conditional concentration across the price mesh in
oracle/notes/likelihood-count.md, "Consistency of the random correction". -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

variable {n b : ℕ} {u R α : ℝ}

/-- A statistic represented by a sum on an auxiliary probability space
after conditioning. Independence is required only before conditioning. -/
def IndependentSum (A : Set (Sample n)) (b : ℕ) (R α : ℝ) (f : Sample n → ℝ) : Prop :=
  Measurable f ∧
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (hit : Set Ω) (X : Ω → Sample n) (Y : Fin b → Ω → ℝ),
    (∀ s, MeasurableSet s → μ.real (hit ∩ X ⁻¹' s) = α*(iid n).real s) ∧
    iIndepFun Y μ ∧ (∀ i, AEMeasurable (Y i) μ) ∧
    (∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Icc (-R) R) ∧
    (∀ i, (∫ ω, Y i ω ∂μ) = 0) ∧
    ∀ᵐ ω ∂μ, ω ∈ hit → X ω ∉ A → f (X ω) = ∑ i, Y i ω

def tailCost (b : ℕ) (R α u : ℝ) :=
  2*Real.exp (-(u^2)/(2*(b*R^2)))/α

theorem IndependentSum.tail {A : Set (Sample n)} {f : Sample n → ℝ}
    (h : IndependentSum A b R α f) (ha : MeasurableSet A)
    (hr : 0 ≤ R) (hp : 0 < α) (hu : 0 ≤ u) :
    (iid n).real ({X | u < |f X|} \ A) ≤ tailCost b R α u := by
  obtain ⟨hm,Ω,m,μ,hμ,hit,X,Y,hx,hi,hy,hb,h0,he⟩ := h
  let c : ℝ≥0 := (‖R - -R‖₊ / 2)^2
  have hg : HasSubgaussianMGF (fun ω => ∑ i, Y i ω) (∑ _ : Fin b, c) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (fun i _ =>
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hy i) (hb i) (h0 i))
  have hc : (↑(∑ _ : Fin b, c) : ℝ) = b*R^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c]
    push_cast
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ R - -R)]
    ring
  unfold tailCost
  have hm' : MeasurableSet {x | u < |f x|} := by
    simp only [← Real.norm_eq_abs]
    exact measurableSet_lt measurable_const hm.norm
  rw [le_div_iff₀ hp,mul_comm,← hx _ (hm'.diff ha)]
  let z := fun ω => ∑ i, Y i ω
  have hsub : μ.real (hit ∩ X ⁻¹' ({x | u < |f x|} \ A)) ≤
      μ.real ({ω | u ≤ z ω} ∪ {ω | u ≤ -z ω}) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [he] with ω hw
    rintro ⟨ho,hu',ha'⟩
    change u < |f (X ω)| at hu'
    rw [hw ho ha'] at hu'
    change u ≤ z ω ∨ u ≤ -z ω
    simpa only [abs_eq_max_neg,le_max_iff,z] using hu'.le
  refine hsub.trans ((measureReal_union_le _ _).trans ?_)
  have ht := add_le_add (hg.measure_ge_le hu) (hg.neg.measure_ge_le hu)
  rw [hc,← two_mul] at ht
  exact ht

theorem uniform_tail {ι : Type} [Fintype ι] {A : Set (Sample n)}
    (ha : MeasurableSet A) (hr : 0 ≤ R) (hp : 0 < α) (hu : 0 ≤ u)
    (f : ι → Sample n → ℝ) (h : ∀ i, IndependentSum A b R α (f i)) :
    ∃ B : Set (Sample n), MeasurableSet B ∧
      (iid n).real B ≤ Fintype.card ι * tailCost b R α u ∧
      ∀ X ∉ A, X ∉ B → ∀ i, |f i X| ≤ u := by
  let S := fun i => {X | u < |f i X|} \ A
  have hm (i) : MeasurableSet (S i) := by
    simp only [S,← Real.norm_eq_abs]
    exact (measurableSet_lt measurable_const (h i).1.norm).diff ha
  refine ⟨⋃ i, S i,MeasurableSet.iUnion hm,?_,?_⟩
  · refine (measureReal_iUnion_fintype_le S).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).tail ha hr hp hu)
  intro X hx hb i
  exact le_of_not_gt fun ht => hb (mem_iUnion.mpr ⟨i,ht,hx⟩)

namespace BlocksAt

def residuals (D : BlocksAt n) (i : ↥D.mesh × Fin 3) (X : Sample n) :=
  if i.2 = 0 then D.base X i.1 - D.w i.1
  else if i.2 = 1 then D.plus X i.1 - D.wp i.1
  else D.minus X i.1 - D.wm i.1

def budget (D : BlocksAt n) (b : ℕ) (R α e : ℝ) :=
  (D.mesh.card:ℝ)*3*tailCost b R α (D.step*e)

theorem concentrate {D : BlocksAt n} {e : ℝ} {A : Set (Sample n)}
    (ha : MeasurableSet A) (hr : 0 ≤ R) (hp : 0 < α) (he : 0 ≤ e)
    (h : ∀ i, IndependentSum A b R α (D.residuals i)) :
    ∃ B : Set (Sample n), MeasurableSet B ∧
      (iid n).real B ≤ D.budget b R α e ∧
      ∀ X ∉ A, X ∉ B →
        (∀ r ∈ D.mesh, |D.base X r-D.w r| ≤ D.step*e) ∧
        (∀ r ∈ D.mesh, D.plus X r ≤ D.wp r+D.step*e) ∧
        (∀ r ∈ D.mesh, D.minus X r ≤ D.wm r+D.step*e) := by
  obtain ⟨B,hm,hb,hu⟩ := uniform_tail ha hr hp (mul_nonneg D.pos.le he) D.residuals h
  refine ⟨B,hm,by simpa [budget] using hb,?_⟩
  intro X hx hx'
  have H := hu X hx hx'
  refine ⟨fun r h => H (⟨r,h⟩,0),?_,?_⟩
  · intro r h
    exact sub_le_iff_le_add'.mp (abs_le.mp (H (⟨r,h⟩,1))).2
  intro r h
  exact sub_le_iff_le_add'.mp (abs_le.mp (H (⟨r,h⟩,2))).2

end BlocksAt

/-- No concentration assumption on the fixed-size sample. Instead supply
independent bounded centred block representations and a numerical budget. -/
def IndependentEvents (c M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, let n := m+1
    ∃ (D : BlocksAt n) (e U : ℝ) (A B : Set (Sample n)) (b : ℕ) (R α : ℝ),
    let a := (iid n).real A + D.budget b R α e
    0 ≤ e ∧ 0 ≤ U ∧ MeasurableSet A ∧ MeasurableSet B ∧
    0 ≤ R ∧ 0 < α ∧ (∀ i, IndependentSum A b R α (D.residuals i)) ∧
    a + (iid n).real B < 1 ∧
    e + (2*n*H n+U+13*e)*a + (2*U+13*e)*(iid n).real B ≤ ε*root n ∧
    (∀ r ∈ D.mesh, SmoothAt D.step e (D.w r) (D.wp r) (D.wm r)) ∧
    ∀ᵐ X ∂iid n, X ∉ A →
      (∀ j, windowAt c M n j → |gap j X| ≤ U) ∧
      (X ∉ B → ∀ j, windowAt c M n j → D.Local X j e)

variable {c M : ℝ}

theorem prices_of_independent (h : IndependentEvents c M) : PriceEvents c M := by
  intro ε he
  filter_upwards [h ε he] with m hm
  obtain ⟨D,e,U,A,B,b,R,α,he',hu,ha,hb,hr,hp,hs,hprob,hcost,hd,hX⟩ := hm
  obtain ⟨C,hc,ht,hgood⟩ := BlocksAt.concentrate ha hr hp he' hs
  have hsum := (measureReal_union_le (μ:=iid (m+1)) A C).trans (add_le_add le_rfl ht)
  refine ⟨D,e,U,A ∪ C,B,he',hu,ha.union hc,hb,
    lt_of_le_of_lt (add_le_add hsum le_rfl) hprob,?_,hd,?_⟩
  · exact le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum
      (by unfold H; positivity))) le_rfl) hcost
  filter_upwards [hX] with X hx
  intro hbad
  obtain ⟨h1,h2⟩ := not_or.mp (show ¬(X ∈ A ∨ X ∈ C) from hbad)
  obtain ⟨h0,hp,hm⟩ := hgood X h1 h2
  exact ⟨(hx h1).1,fun h => ⟨h0,hp,hm,(hx h1).2 h⟩⟩

theorem random_of_independent (hc : 0 < c) (hM : 0 < M) (h : IndependentEvents c M) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  random_of_prices hc hM (prices_of_independent h)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

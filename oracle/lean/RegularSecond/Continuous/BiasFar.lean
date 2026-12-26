module
public import RegularSecond.Continuous.BiasTail
public import RegularSecond.LineFormula.NearXi

/-! # Bias expansion outside a central run of bins -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Bias
open LineFormula

variable {f v g : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {h a η b R : ℝ} {j : ℤ}

def central (h a : ℝ) (M : ℕ) := Ioc (a-M*h) (a+M*h)
def remainder (v : ℝ → ℝ) (h a : ℝ) (M : ℕ) :=
  ∫ x in (central h a M)ᶜ, v x^2
def localErr (f : ℝ → ℝ) (h a : ℝ) (M : ℕ) :=
  ∑ j ∈ mid M, err f h a j

variable {M : ℕ}

theorem mem_central (hh : 0 < h) {x : ℝ} (hx : x ∈ cell h a j) :
    x ∈ central h a M ↔ j ∈ mid M := by
  rw [central,mem_Ioc,mid,Finset.mem_Ico]
  constructor
  · rintro ⟨hx1,hx2⟩
    constructor
    · by_contra! h1
      have h2 : (j:ℝ)+1 ≤ -M := by exact_mod_cast h1
      linarith [hx.2,mul_le_mul_of_nonneg_right h2 hh.le]
    · by_contra! h1
      have h2 : (M:ℝ) ≤ j := by exact_mod_cast h1
      linarith [hx.1,mul_le_mul_of_nonneg_right h2 hh.le]
  · rintro ⟨h1,h2⟩
    have h3 : -(M:ℝ) ≤ j := by exact_mod_cast h1
    have h4 : (j:ℝ)+1 ≤ M := by exact_mod_cast h2
    constructor
    · linarith [hx.1,mul_le_mul_of_nonneg_right h3 hh.le]
    · linarith [hx.2,mul_le_mul_of_nonneg_right h4 hh.le]

theorem central_sum (hh : 0 < h) (hg : Integrable g) (a : ℝ) (M : ℕ) :
    (∫ x in central h a M, g x) = ∑ j ∈ mid M, ∫ x in cell h a j, g x := by
  have he : central h a M = ⋃ j ∈ mid M, cell h a j := by
    ext x
    constructor
    · intro hx
      have hb : x ∈ cell h a (bin h a x) := (bin_eq_iff hh).mp rfl
      exact mem_iUnion₂.mpr ⟨_,(mem_central hh hb).mp hx,hb⟩
    · intro hx
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
      exact (mem_central hh hx).mpr hj
  rw [he]
  exact integral_biUnion_finset _ (fun i _ => measurableSet_cell h a i)
    (fun _ _ _ _ hne => cell_disjoint hh hne) (fun _ _ => hg.integrableOn)

theorem sum_far (hh : 0 < h) (hg : Integrable g) (a : ℝ) (M : ℕ) :
    HasSum (fun j => if j ∈ mid M then 0 else ∫ x in cell h a j, g x)
      (∫ x in (central h a M)ᶜ, g x) := by
  have hc : MeasurableSet (central h a M)ᶜ := measurableSet_Ioc.compl
  have hs := hasSum_cells (a := a) hh (hg.indicator hc)
  rw [integral_indicator hc] at hs
  convert hs using 1
  funext j
  split
  next hj =>
    rw [← setIntegral_congr_fun (measurableSet_cell h a j) (show EqOn (fun _ => (0:ℝ))
      ((central h a M)ᶜ.indicator g) (cell h a j) from fun x hx =>
        (indicator_of_notMem (notMem_compl_iff.mpr ((mem_central hh hx).mpr hj)) g).symm)]
    simp
  next hj =>
    exact setIntegral_congr_fun (measurableSet_cell h a j) fun x hx =>
      (indicator_of_mem (show x ∈ (central h a M)ᶜ from fun h => hj ((mem_central hh hx).mp h)) g).symm

theorem outside_expansion (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (H : Fits Ω h a)
    (hη : 0 < η) (M : ℕ) :
    |bias f h a - localErr f h a M - h^2/12 * remainder v h a M| ≤
      η*h^2 * remainder v h a M + (2+1/η)*h^2 * bias v h a := by
  have hh := H.1
  have h0 := (hf.sq.sub (memLp_avg (a := a) hh hf.sq)).integrable_sq
  have e : bias f h a - localErr f h a M =
      ∫ x in (central h a M)ᶜ, (f x - avg f h a x)^2 := by
    have ho : MeasurableSet (central h a M) := measurableSet_Ioc
    have hu := integral_add_compl ho h0
    rw [central_sum hh h0] at hu
    exact sub_eq_of_eq_add' hu.symm
  rw [e]
  have h1 := sum_far hh h0 a M
  have h2 := sum_far hh hf.slope.integrable_sq a M
  have h3 := hasSum_cells (a := a) hh
    (hf.slope.sub (memLp_avg (a := a) hh hf.slope)).integrable_sq
  have hw := h1.sub (h2.mul_left (h^2/12))
  have hl := (h2.mul_left (η*h^2)).add (h3.mul_left ((2+1/η)*h^2))
  have h (j : ℤ) :
      |(if j ∈ mid M then 0 else err f h a j) -
        h^2/12*(if j ∈ mid M then 0 else en v h a j)| ≤
      η*h^2*(if j ∈ mid M then 0 else en v h a j) + (2+1/η)*h^2 * err v h a j := by
    split
    · simp only [mul_zero,sub_zero,abs_zero,zero_add]
      exact mul_nonneg (by positivity) err_nonneg
    · exact expansion hΩ hf H hη j
  exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (h j)).1) hl.neg hw,
    hasSum_le (fun j => (abs_le.mp (h j)).2) hw hl⟩

end OracleCount.RegularSecond.Continuous.Bias

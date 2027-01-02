module
public import GridCounts.ConeSlice

/-! Two blocks competing for the minimum of an independent-increment path.
All indices are grid sites. Heights are in units of one standard step. -/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} {X : ℕ → Ω → ℝ} {a b c d N i : ℕ}

def step (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) := X (i+1) ω - X i ω

/-- Height of the reference site i above the minimum on [a,b]. -/
def depth (X : ℕ → Ω → ℝ) (a b i : ℕ) (ω : Ω) :=
  ⨆ k : Fin (b-a+1), X i ω - X (a+k) ω

theorem le_depth {k : ℕ} (ha : a ≤ k) (hb : k ≤ b) (ω : Ω) :
    X i ω - X k ω ≤ depth X a b i ω := by
  let j : Fin (b-a+1) := ⟨k-a, by omega⟩
  have e : a + j.val = k := by dsimp [j]; omega
  simpa only [e] using! le_ciSup (Finite.bddAbove_range
    (fun l : Fin (b-a+1) => X i ω - X (a+l) ω)) j

theorem depth_le {v : ℝ} (hab : a ≤ b) {ω : Ω}
    (h : ∀ k, a ≤ k → k ≤ b → X i ω - X k ω ≤ v) : depth X a b i ω ≤ v := by
  refine ciSup_le fun k => h _ (by omega) ?_
  omega

theorem depth_nonneg (ha : a ≤ i) (hb : i ≤ b) (ω : Ω) :
    0 ≤ depth X a b i ω := by simpa using le_depth (X := X) (i := i) ha hb ω

@[instance_reducible] def fieldOf (X : ℕ → Ω → ℝ) (s : Set ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (j : s) => step X j ω) inferInstance

theorem local_diff {s : Set ℕ} (h : Ico a b ⊆ s) (hab : a ≤ b) :
    Measurable[fieldOf X s] (fun ω => X b ω - X a ω) := by
  let _ := fieldOf X s
  have hm : Measurable (fun ω (j : s) => step X j ω) := Measurable.of_comap_le le_rfl
  have hsum : Measurable (fun ω => ∑ j ∈ Finset.Ico a b, step X j ω) :=
    Finset.measurable_sum _ fun j hj => (measurable_pi_iff.mp hm) ⟨j,h (Finset.mem_Ico.mp hj)⟩
  have he : (fun ω => ∑ j ∈ Finset.Ico a b, step X j ω) = fun ω => X b ω - X a ω :=
    funext fun ω => Finset.sum_Ico_sub (fun k => X k ω) hab
  rwa [he] at hsum

theorem local_depth {s : Set ℕ} (ha : a ≤ i) (hb : i ≤ b) (h : Ico a b ⊆ s) :
    Measurable[fieldOf X s] (depth X a b i) := by
  let _ := fieldOf X s
  refine Measurable.iSup fun k => ?_
  have h' : a + k.val ≤ b := by omega
  have e : (fun ω => X i ω - X (a+k) ω) =
      fun ω => (X i ω - X a ω) - (X (a+k) ω - X a ω) := by ext; ring
  rw [e]
  exact (local_diff (Subset.trans (Ico_subset_Ico_right hb) h) ha).sub
    (local_diff (Subset.trans (Ico_subset_Ico_right h') h) (by omega))

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Inputs on [0,N]. δ is the height lattice spacing (zero for a continuous law).
Only long exterior walks need survival bounds. -/
structure ConeInputs (μ : Measure Ω) (X : ℕ → Ω → ℝ) (N : ℕ) (C δ : ℝ) : Prop where
  one : 1 ≤ C
  mesh : 0 ≤ δ
  meas : ∀ j, Measurable (step X j)
  indep : iIndepFun (step X) μ
  small : ∀ b c, b < c → c ≤ N → ∀ u h : ℝ, 0 ≤ h →
    μ.real {ω | |X c ω - X b ω - u| ≤ h} ≤ C * (h+δ) / √((c-b : ℕ) : ℝ)
  outer : ∀ a b i, (i = a ∨ i = b) → a ≤ b → b ≤ N → N ≤ 8*(b-a) →
    ∀ y : ℝ, 0 ≤ y → μ.real {ω | depth X a b i ω ≤ y} ≤ C * (1+y) / √N
  inner : ∀ a b i, (i = a ∨ i = b) → a ≤ b → b ≤ N →
    Integrable (depth X a b i) μ ∧
    (∫ ω, depth X a b i ω ∂μ) ≤ C * √((b-a : ℕ) : ℝ)

namespace ConeInputs
variable {C δ : ℝ} (w : ConeInputs μ X N C δ)
include w

theorem le_space (s : Set ℕ) : fieldOf X s ≤ ‹MeasurableSpace Ω› :=
  (measurable_pi_iff.mpr fun j : s => w.meas j).comap_le

theorem separate {E : Type*} [MeasurableSpace E] {s t : Set ℕ} (hst : Disjoint s t)
    {f : Ω → E} {g : Ω → ℝ}
    (hf : Measurable[fieldOf X s] f) (hg : Measurable[fieldOf X t] g) :
    IndepFun f g μ :=
  indep_of_indep_of_le (m₁ := fieldOf X s) (m₂ := fieldOf X t)
    (w.indep.indepFun_set s t hst w.meas) hf.comap_le hg.comap_le

variable [IsProbabilityMeasure μ] {m : ℕ} {h : ℝ}

/-- Compare a short block to its long exterior flank, from their shared endpoint. -/
theorem flank (hi : i = a ∨ i = b) (hj : i = c ∨ i = d)
    (hab : a ≤ b) (hb : b ≤ N) (hcd : c ≤ d) (hd : d ≤ N)
    (hdis : Disjoint (Ico a b) (Ico c d)) (hl : N ≤ 8*(d-c))
    (hw : b-a ≤ 9*m) (hm : 0 < m) (hh : 0 ≤ h) (hsm : h ≤ √m) :
    μ.real {ω | depth X c d i ω - depth X a b i ω ≤ h} ≤
      5 * C^2 * √m / √N := by
  have hu := local_depth (X := X) (a := a) (i := i) (b := b)
    (by omega) (by omega) (Subset.refl _)
  have hz := local_depth (X := X) (a := c) (i := i) (b := d)
    (by omega) (by omega) (Subset.refl _)
  obtain ⟨hint,he⟩ := w.inner a b i hi hab hb
  refine (side_bound hh (hu.mono (w.le_space _) le_rfl) (hz.mono (w.le_space _) le_rfl)
    (w.separate hdis hu hz) hint (depth_nonneg (by omega) (by omega))
    (w.outer c d i hj hcd hd hl)).trans ?_
  have hC := w.one
  have hs : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hv : √((b-a : ℕ) : ℝ) ≤ 3*√m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity)]
    norm_num; exact_mod_cast hw
  have h' := mul_le_mul_of_nonneg_left hv (show 0 ≤ C by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ C * (5*C*√m) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    _ = _ := by ring

end ConeInputs

/-- Both blocks have a site within h of the minimum on the entire interval. -/
def compete (X : ℕ → Ω → ℝ) (N a b c d : ℕ) (h : ℝ) : Set Ω :=
  {ω | ∃ i j, a ≤ i ∧ i ≤ b ∧ c ≤ j ∧ j ≤ d ∧
    ∀ k ≤ N, X i ω ≤ X k ω + h ∧ X j ω ≤ X k ω + h}

omit [MeasurableSpace Ω] in
theorem compare_depths {u v p q j : ℕ} {h : ℝ} {ω : Ω}
    (hu : u ≤ i) (hv : i ≤ v) (hp : p ≤ q) (hq : q ≤ N)
    (hmin : ∀ k ≤ N, X i ω ≤ X k ω + h) (r : ℕ) :
    depth X p q j ω ≤ X j ω - X r ω + depth X u v r ω + h := by
  apply depth_le hp
  intro k _ hk
  linarith [hmin k (hk.trans hq), le_depth (X := X) (i := r) hu hv ω]

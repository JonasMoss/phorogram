module
public import GridCounts.Cone
public import PseudoRegular.BrownianWindow

/-!
# Near ties on a Brownian window sampled at a regular mesh

For the Gaussian side of Lemma 1 in oracle/notes/ratio-one-general.md,
§3. Normalize the window by Brownian scaling and put its increments
in units of one standard step before applying the discrete cone bound.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.PseudoRegular

variable {N M i : ℕ}

/-- Mesh points on [0,1], held at the right endpoint beyond N. -/
def meshPoint (N i : ℕ) : unitInterval :=
  ⟨if i ≤ N then (i:ℝ)/N else 1, by
    split
    · rename_i hi
      refine ⟨by positivity, ?_⟩
      by_cases hn : N = 0
      · simp [hn]
      exact (div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast hi)
    · exact ⟨zero_le_one, le_rfl⟩⟩

theorem meshPoint_val (hi : i ≤ N) : (meshPoint N i).val = (i:ℝ)/N := by
  simp [meshPoint, hi]

/-- A near tie on the mesh at the minimum in the middle half of the window. -/
def unitBad (N M : ℕ) (l : ℝ) : Set C(unitInterval,ℝ) :=
  badTip (fun i f => f (meshPoint N i)) N M (l/N)

theorem unitBad_meas (N M : ℕ) (l : ℝ) : MeasurableSet (unitBad N M l) :=
  badTip_meas (fun _ _ => ContinuousMap.measurable_eval _)

theorem meshPoint_mono (N : ℕ) : Monotone (fun i => (meshPoint N i).val) := by
  intro i j hij
  dsimp only
  by_cases hj : j ≤ N
  · rw [meshPoint_val (hij.trans hj), meshPoint_val hj]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  · have he : (meshPoint N j).val = 1 := by simp [meshPoint, hj]
    rw [he]
    exact (meshPoint N i).property.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem brownian_steps (h : IsBrownianReal W P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) :
    iIndepFun (fun i : ℕ => W (t (i+1)) - W (t i)) P := by
  refine iIndepFun_iff_finset.mpr fun S => ?_
  let f := fun i : S => (⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩ :
    Fin (S.sup id + 1))
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Fin.val he)
  exact (h.toIsPreBrownianReal.hasIndepIncrements (S.sup id+1) (fun i => t i.val)
    (fun _ _ hij => ht hij)).precomp (g := f) hf

/-- Brownian samples in units of one standard step. Truncation of the
times after N makes all the later increments identically zero. -/
private def sampledWindow (h : IsBrownianReal W P) (a c : ℝ) (N i : ℕ) (ω : Ω) :=
  (√(N:ℝ)/c) * windowMk h a (c^2) ω (meshPoint N i)

private def meshTime (a c : ℝ) (N i : ℕ) : ℝ≥0 :=
  (a+c^2*(meshPoint N i).val).toNNReal

private theorem meshTime_mono (a c : ℝ) (N : ℕ) : Monotone (meshTime a c N) :=
  fun _ _ hij => Real.toNNReal_mono (add_le_add_right
    (mul_le_mul_of_nonneg_left (meshPoint_mono N hij) (sq_nonneg c)) a)

private theorem sampledWindow_sub (h : IsBrownianReal W P) (a c : ℝ) (N i j : ℕ) :
    sampledWindow h a c N j - sampledWindow h a c N i =ᵐ[P]
    fun ω => (√(N:ℝ)/c) * (W (meshTime a c N j) - W (meshTime a c N i)) ω := by
  filter_upwards [windowMk_ae h a (c^2)] with ω he
  simp only [sampledWindow, Pi.sub_apply, he, meshTime, ← mul_sub, sub_sub_sub_cancel_right]

private theorem sampledWindow_indep (h : IsBrownianReal W P) (a c : ℝ) (N : ℕ) :
    iIndepFun (step (sampledWindow h a c N)) P := by
  have hi := (brownian_steps h _ (meshTime_mono a c N)).comp
    (fun _ z => (√(N:ℝ)/c) * z) (fun _ => measurable_const_mul _)
  exact iIndepFun.congr (fun i => (sampledWindow_sub h a c N i (i+1)).symm) hi

private theorem sampledWindow_law (h : IsBrownianReal W P) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) {j : ℕ} (hij : i < j) (hj : j ≤ N) :
    HasLaw (sampledWindow h a c N j - sampledWindow h a c N i)
      (gaussianReal 0 ((j-i : ℕ) : ℝ≥0)) P := by
  have hN : 0 < N := by omega
  let t := meshTime a c N
  have ht (k : ℕ) (hk : k ≤ N) : (t k : ℝ) = a+c^2*((k:ℝ)/N) := by
    unfold t meshTime
    rw [meshPoint_val hk, Real.coe_toNNReal _ (by positivity)]
  have hd : (nnDist (t j).val (t i).val : ℝ) = c^2 * (((j-i : ℕ) : ℝ)/N) := by
    rw [coe_nnDist, Real.dist_eq]
    change |(t j : ℝ) - (t i : ℝ)| = _
    rw [abs_of_nonneg (sub_nonneg.mpr (show (t i:ℝ) ≤ t j from
      meshTime_mono a c N hij.le)), ht j hj, ht i (hij.le.trans hj), Nat.cast_sub hij.le]
    ring
  have he : NNReal.mk ((√(N:ℝ)/c)^2) (sq_nonneg _) * nnDist (t j).val (t i).val =
      ((j-i : ℕ) : ℝ≥0) := by
    refine NNReal.eq ?_
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, div_pow, sq_sqrt
      (by positivity : 0 ≤ (N:ℝ)), hd]
    field_simp
  have hl := gaussianReal_const_mul (h.toIsPreBrownianReal.hasLaw_sub (t j) (t i)) (√(N:ℝ)/c)
  rw [mul_zero, he] at hl
  exact hl.congr (sampledWindow_sub h a c N i j)

/-- The cone bound at radius M, for the continuous segment evaluated only at
the grid sites. The event allows exact ties. -/
theorem window_bad_sharp (h : IsBrownianReal W P) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {N M : ℕ} (hM : 0 < M) (hN : 128*M ≤ N) {l : ℝ} (hl : 0 ≤ l) :
    P.real {ω | c⁻¹ • windowMk h a (c^2) ω ∈ unitBad N M l} ≤
      800*(96*(2:ℝ)^2)^5 * ((l/√N)*√M) := by
  have := (h.toIsPreBrownianReal.hasLaw_sub 0 1).isProbabilityMeasure
  have hn : 0 < N := by omega
  have hr : 0 < √(N:ℝ) := by positivity
  let X := sampledWindow h a c N
  have hm (j : ℕ) : Measurable (X j) :=
    ((ContinuousMap.measurable_eval _).comp (windowMk_meas h _ _)).const_mul _
  have hstep (j : ℕ) : Measurable (step X j) := (hm _).sub (hm _)
  have law (i j : ℕ) (hij : i < j) (hj : j ≤ N) :
      HasLaw (X j - X i) (gaussianReal 0 ((j-i : ℕ) : ℝ≥0)) P :=
    sampledWindow_law h ha hc hij hj
  have hb := gaussian_cone hstep (sampledWindow_indep h a c N) law hM hN
    (show 0 ≤ l/√N by positivity)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hb
  intro ω hω
  obtain ⟨i,j,hi1,hi2,hj,hij,hd,hmin,hnear⟩ := hω
  let f := c⁻¹ • windowMk h a (c^2) ω
  have he (k : ℕ) : X k ω = √(N:ℝ) * f (meshPoint N k) := by
    simp only [X, sampledWindow, f, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc]
  refine ⟨i,j,hi1,hi2,hj,hij,hd,?_,?_⟩
  · intro k hk
    rw [he i, he k]
    exact mul_le_mul_of_nonneg_left (hmin k hk) hr.le
  · rw [he i, he j]
    have hcoef : l / √N = √N * (l/N) := by
      field_simp
      rw [sq_sqrt (by positivity)]
    rw [hcoef, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left hnear hr.le

/-- Uniform in the starting time a, the scale c, and both mesh parameters. -/
theorem window_bad (h : IsBrownianReal W P) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {N M : ℕ} (hM : 0 < M) (hN : 128*M ≤ N) {l : ℝ} (hl : 0 ≤ l) :
    P.real {ω | c⁻¹ • windowMk h a (c^2) ω ∈ unitBad N M l} ≤
      800*(96*(2:ℝ)^2)^5 * l := by
  apply (window_bad_sharp h ha hc hM hN hl).trans
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn : 0 < N := by omega
  have he : √(M:ℝ) ≤ √N := Real.sqrt_le_sqrt (by exact_mod_cast (show M ≤ N by omega))
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ l/√N)).trans_eq
    (div_mul_cancel₀ l (by positivity))

end OracleCount.GridCone

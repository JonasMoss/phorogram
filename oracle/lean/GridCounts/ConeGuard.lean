module

public import GridCounts.ConeBlocks
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Distant guards for a discrete walk

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Anchor the path at
the guard boundary. A crossing of the linear barrier after time R forces
a crossing of a fixed level by an exponential process. Stop at the first
crossing, discarding any overshoot. The probability bound is uniform in
the number and spacing of the sites.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
  {s : ℕ → ℝ} {N : ℕ} {t C d : ℝ}

/-- The exponential moment exists and obeys the stated one-step bound. -/
def GuardMGF (μ : Measure Ω) (D : Ω → ℝ) (Δ t C : ℝ) : Prop :=
  Integrable (fun ω => exp (t * D ω)) μ ∧ mgf D μ t ≤ exp (C*t^2*Δ)

namespace GuardMGF
private def hit (M : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) := {ω | ∃ j ≤ n, L ≤ M j ω}

private def stopped (M : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) (ω : Ω) :=
  if ω ∈ hit M L n then L else M n ω

private def active (M : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) :=
  (hit M L n)ᶜ.indicator (stopped M L n)

variable {M : ℕ → Ω → ℝ} {L : ℝ}

private theorem hit_meas {n : ℕ} (hm : ∀ j ≤ n, Measurable (M j)) :
    MeasurableSet (hit M L n) := by
  have e : hit M L n = ⋃ j ≤ n, {ω | L ≤ M j ω} := by ext; simp [hit]
  rw [e]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
    measurableSet_le measurable_const (hm j hj)

private theorem stopped_meas {n : ℕ} (hm : ∀ j ≤ n, Measurable (M j)) :
    Measurable (stopped M L n) :=
  Measurable.ite (hit_meas hm) measurable_const (hm n le_rfl)

omit [MeasurableSpace Ω] in
private theorem stopped_le (L : ℝ) (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    {v : ℝ} (hv : M (n+1) ω = M n ω * v) :
    stopped M L (n+1) ω ≤ stopped M L n ω + active M L n ω * (v-1) := by
  by_cases h : ω ∈ hit M L n
  · have h' : ω ∈ hit M L (n+1) := by
      obtain ⟨j,hj,hx⟩ := h
      exact ⟨j, Nat.le_succ_of_le hj, hx⟩
    simp [active, stopped, h, h']
  · have ha : active M L n ω = M n ω := by simp [active, stopped, h]
    have hb : stopped M L n ω = M n ω := by simp [stopped, h]
    rw [ha, hb, show M n ω + M n ω*(v-1) = M (n+1) ω by rw [hv]; ring]
    by_cases h' : ω ∈ hit M L (n+1)
    · rw [stopped, ite_eq_left h']
      obtain ⟨j,hj,hx⟩ := h'
      rcases eq_or_lt_of_le hj with rfl|hj
      · exact hx
      · exact (h ⟨j, Nat.le_of_lt_succ hj, hx⟩).elim
    · simp [stopped, h']

variable [IsProbabilityMeasure μ]

private theorem hit_bound {Y : ℕ → Ω → ℝ} (hL : 0 < L)
    (hm : ∀ i, Measurable (M i)) (hn : ∀ i ω, 0 ≤ M i ω) (h0 : ∀ ω, M 0 ω = 1)
    (he : ∀ i ω, M (i+1) ω = M i ω * Y i ω)
    (hind : ∀ i < N, IndepFun (active M L i) (fun ω => Y i ω - 1) μ)
    (hi : ∀ i < N, Integrable (Y i) μ)
    (hb : ∀ i < N, (∫ ω, Y i ω ∂μ) ≤ 1) :
    μ.real (hit M L N) * L ≤ 1 := by
  have hnn (i : ℕ) (ω : Ω) : 0 ≤ stopped M L i ω := by
    unfold stopped
    split <;> first | exact hL.le | exact hn _ _
  have claim (n : ℕ) (hnn' : n ≤ N) :
      Integrable (stopped M L n) μ ∧ (∫ ω, stopped M L n ω ∂μ) ≤ 1 := by
    induction n with
    | zero =>
      have hu (ω : Ω) : stopped M L 0 ω ≤ 1 := by
        unfold stopped
        split
        · rename_i h; simpa [hit, h0] using h
        · exact (h0 ω).le
      have hi₀ : Integrable (stopped M L 0) μ :=
        (integrable_const (1:ℝ)).mono' (stopped_meas (fun j _ => hm j)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hnn 0 ω)]; exact hu ω)
      exact ⟨hi₀, (integral_mono hi₀ (integrable_const (1:ℝ)) hu).trans (by simp)⟩
    | succ n ih =>
      obtain ⟨hi₀, hu⟩ := ih (by omega)
      have ha : Integrable (active M L n) μ :=
        hi₀.indicator (hit_meas (fun j _ => hm j)).compl
      have hy : Integrable (fun ω => Y n ω - 1) μ := (hi _ hnn').sub (integrable_const _)
      have hp : Integrable (fun ω => active M L n ω * (Y n ω - 1)) μ :=
        (hind n hnn').integrable_mul ha hy
      have hf : Integrable (fun ω => stopped M L n ω + active M L n ω * (Y n ω - 1)) μ :=
        hi₀.add hp
      have hle := fun ω => stopped_le L M n ω (he n ω)
      have hi₁ : Integrable (stopped M L (n+1)) μ :=
        hf.mono' (stopped_meas (fun j _ => hm j)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hnn (n+1) ω)]; exact hle ω)
      refine ⟨hi₁,(integral_mono hi₁ hf hle).trans ?_⟩
      rw [integral_add hi₀ hp,
        (hind n hnn').integral_fun_mul_eq_mul_integral ha.1 hy.1,
        integral_sub (hi n hnn') (integrable_const _)]
      have hpos : 0 ≤ ∫ ω, active M L n ω ∂μ :=
        integral_nonneg (fun ω => indicator_nonneg (fun ω _ => hnn n ω) ω)
      refine (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hpos ?_)).trans hu
      simpa using sub_nonpos.mpr (hb n hnn')
  obtain ⟨hI, hB⟩ := claim N le_rfl
  have hevent : MeasurableSet (hit M L N) := hit_meas fun i _ => hm i
  rw [← smul_eq_mul, ← integral_indicator_const _ hevent]
  refine (integral_mono ((integrable_const _).indicator hevent) hI ?_).trans hB
  intro ω
  by_cases hx : ω ∈ hit M L N
  · simp [stopped, hx]
  · simp [hx, hnn]

/-- A signed guard for any nondecreasing time grid starting at zero. The
reference height can itself be random, as only differences matter. -/
theorem one_side (hm : ∀ i, Measurable (step X i)) (hi : iIndepFun (step X) μ)
    (hs : Monotone s) (h0 : s 0 = 0) (ht : 0 < t) (hc : C*t ≤ 1/2) (hd : |d| = 1)
    (hg : ∀ i < N, GuardMGF μ (step X i) (s (i+1) - s i) (t*d) C) (B R : ℝ) :
    μ.real {ω | ∃ j ≤ N, R ≤ s j ∧ B + s j ≤ d * (X j ω - X 0 ω)} ≤
      exp (-t * (B + R/2)) := by
  let L := exp (t * (B + R/2))
  let M (j : ℕ) (ω : Ω) := exp ((t*d) * (X j ω - X 0 ω) - t * s j / 2)
  let Y (j : ℕ) (ω : Ω) := exp ((t*d) * step X j ω - t * (s (j+1)-s j) / 2)
  have hM (i j : ℕ) (hj : j ≤ i) : Measurable[fieldOf X (Ico 0 i)] (M j) := by
    let _ := fieldOf X (Ico 0 i)
    have hZ := local_diff (X := X) (Ico_subset_Ico_right hj : Ico 0 j ⊆ Ico 0 i) (Nat.zero_le _)
    exact ((measurable_const.mul hZ).sub measurable_const).exp
  have hM' (i : ℕ) : Measurable (M i) :=
    (hM i i le_rfl).mono
      (measurable_pi_iff.mpr fun j : Ico 0 i => hm j).comap_le le_rfl
  have hstart (ω : Ω) : M 0 ω = 1 := by simp [M, h0]
  have hprod (i : ℕ) (ω : Ω) : M (i+1) ω = M i ω * Y i ω := by
    unfold M Y step
    rw [← exp_add]
    congr 1; ring
  have hind (i : ℕ) : IndepFun (active M L i) (fun ω => Y i ω - 1) μ := by
    have hleft : Measurable[fieldOf X (Ico 0 i)] (active M L i) := by
      let _ := fieldOf X (Ico 0 i)
      exact (stopped_meas (hM i)).indicator (hit_meas (hM i)).compl
    have hright : Measurable[fieldOf X (Ico i (i+1))] (fun ω => Y i ω - 1) := by
      let _ := fieldOf X (Ico i (i+1))
      have hZ := local_diff (X := X) (Subset.refl (Ico i (i+1))) (Nat.le_succ i)
      exact (((measurable_const.mul hZ).sub measurable_const).exp).sub measurable_const
    have hd : Disjoint (Ico 0 i) (Ico i (i+1)) :=
      Set.disjoint_left.mpr fun _ hl hr => (not_lt.mpr hr.1) hl.2
    exact indep_of_indep_of_le (m₁ := fieldOf X (Ico 0 i)) (m₂ := fieldOf X (Ico i (i+1)))
      (hi.indepFun_set _ _ hd hm) hleft.comap_le hright.comap_le
  have hY (i : ℕ) (hin : i < N) : Integrable (Y i) μ ∧ (∫ ω, Y i ω ∂μ) ≤ 1 := by
    let Δ := s (i+1) - s i
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hs (Nat.le_succ _))
    have e : Y i = fun ω => exp ((t*d) * step X i ω) / exp (t*Δ/2) := by
      ext; simp [Y, Δ, exp_sub]
    rw [e]
    refine ⟨(hg i hin).1.div_const _, ?_⟩
    rw [integral_div, div_le_iff₀ (exp_pos _), one_mul]
    refine (hg i hin).2.trans (exp_le_exp.mpr ?_)
    have d2 : d^2 = 1 := by rw [← sq_abs, hd, one_pow]
    rw [mul_pow, d2, mul_one]
    linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg ht.le hΔ)]
  have hmle := hit_bound (N := N) (L := L) (exp_pos _) hM' (fun _ _ => (exp_pos _).le)
    hstart hprod (fun i _ => hind i) (fun i h => (hY i h).1) (fun i h => (hY i h).2)
  have e : exp (-t * (B + R/2)) = 1/L := by rw [neg_mul, exp_neg, one_div]
  rw [e]
  refine (measureReal_mono ?_).trans ((le_div_iff₀ (exp_pos _)).mpr hmle)
  rintro ω ⟨j,hj,hR,hB⟩
  refine ⟨j,hj,exp_le_exp.mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hB ht.le, mul_le_mul_of_nonneg_left hR ht.le]

/-- The same bound for absolute displacement, with a factor of two. -/
theorem both_sides (hm : ∀ i, Measurable (step X i)) (hi : iIndepFun (step X) μ)
    (hs : Monotone s) (h0 : s 0 = 0) (ht : 0 < t) (hc : C*t ≤ 1/2)
    (hg : ∀ i < N, ∀ u : ℝ, |u| = t → GuardMGF μ (step X i) (s (i+1)-s i) u C)
    (B R : ℝ) :
    μ.real {ω | ∃ j ≤ N, R ≤ s j ∧ B + s j ≤ |X j ω - X 0 ω|} ≤
      2 * exp (-t * (B + R/2)) := by
  have side (d : ℝ) (hd : |d| = 1) := one_side (N := N) hm hi hs h0 ht hc hd
    (fun i hin => hg i hin _ (by rw [abs_mul, abs_of_pos ht, hd, mul_one])) B R
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (side 1 (by norm_num)) (side (-1) (by norm_num))))
  rintro ω ⟨j,hj,hR,hB⟩
  rcases le_total 0 (X j ω - X 0 ω) with h|h
  · exact Or.inl ⟨j,hj,hR,by simpa [abs_of_nonneg h] using hB⟩
  · exact Or.inr ⟨j,hj,hR,by simpa [abs_of_nonpos h] using hB⟩

/-- Continuity from below removes any restriction on the guard horizon. -/
theorem infinite (hm : ∀ i, Measurable (step X i)) (hi : iIndepFun (step X) μ)
    (hs : Monotone s) (h0 : s 0 = 0) (ht : 0 < t) (hc : C*t ≤ 1/2)
    (hg : ∀ i, ∀ u : ℝ, |u| = t → GuardMGF μ (step X i) (s (i+1)-s i) u C)
    (B R : ℝ) :
    μ.real {ω | ∃ j, R ≤ s j ∧ B + s j ≤ |X j ω - X 0 ω|} ≤
      2 * exp (-t * (B + R/2)) := by
  let E := fun n : ℕ => {ω | ∃ j ≤ n, R ≤ s j ∧ B + s j ≤ |X j ω - X 0 ω|}
  have he : Monotone E := by
    rintro m n hmn ω ⟨j,hj,h⟩
    exact ⟨j,hj.trans hmn,h⟩
  have hp : 0 ≤ 2 * exp (-t * (B + R/2)) := by positivity
  refine (measureReal_mono (s₂ := ⋃ n, E n) ?_).trans ?_
  · rintro ω ⟨j,h⟩
    exact mem_iUnion.mpr ⟨j,j,le_rfl,h⟩
  · apply ENNReal.toReal_le_of_le_ofReal hp
    rw [he.measure_iUnion]
    exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp).mpr
      (both_sides (N := n) hm hi hs h0 ht hc (fun j _ => hg j) B R)


/-- For a centered Gaussian increment only its variance needs checking. -/
theorem gaussian {D : Ω → ℝ} {v : ℝ≥0} {Δ : ℝ}
    (hd : HasLaw D (gaussianReal 0 v) μ) (hv : (v : ℝ) / 2 ≤ C*Δ) :
    GuardMGF μ D Δ t C := by
  rw [GuardMGF, ← mgf_pos_iff, mgf_gaussianReal hd, zero_mul, zero_add]
  refine ⟨exp_pos _, exp_le_exp.mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg t)]

private theorem poisson_exp (r : ℝ≥0) (u : ℝ) :
    (∫ n : ℕ, exp (u * ((n:ℝ) - r)) ∂poissonMeasure r) =
      exp ((r:ℝ) * (exp u - 1 - u)) := by
  rw [integral_poissonMeasure]
  have h (n : ℕ) : (exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial) • exp (u * ((n:ℝ) - r)) =
      exp (-(r:ℝ) - u*r) * (((r:ℝ) * exp u)^n / n.factorial) := by
    rw [smul_eq_mul, mul_pow, ← Real.exp_natCast_mul, mul_sub, mul_comm u (n:ℝ),
      exp_sub, exp_sub]
    ring
  simp_rw [h]
  rw [tsum_mul_left]
  have e := (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ) * exp u)).tsum_eq
  rw [← Real.exp_eq_exp_ℝ] at e
  rw [e, ← exp_add]
  congr 1
  ring

/-- A signed jump size c times a centered Poisson increment has the required
exponential moment if its variance is at most C Δ and |tc| is at most one. -/
theorem poisson {M : Ω → ℕ} {r : ℝ≥0} {Δ c : ℝ}
    (hd : HasLaw M (poissonMeasure r) μ) (hv : (r:ℝ)*c^2 ≤ C*Δ) (hu : |t*c| ≤ 1) :
    GuardMGF μ (fun ω => c * ((M ω:ℝ) - r)) Δ t C := by
  have e : mgf (fun ω => c * ((M ω:ℝ) - r)) μ t =
      exp ((r:ℝ) * (exp (t*c) - 1 - t*c)) := by
    rw [← poisson_exp r, ← hd.map_eq,
      integral_map hd.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    simp only [mgf, mul_assoc]
  rw [GuardMGF, ← mgf_pos_iff, e]
  refine ⟨exp_pos _, exp_le_exp.mpr ?_⟩
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
  linarith only [mul_le_mul_of_nonneg_left h r.coe_nonneg,
    mul_le_mul_of_nonneg_right hv (sq_nonneg t)]

end GuardMGF
end OracleCount.GridCone

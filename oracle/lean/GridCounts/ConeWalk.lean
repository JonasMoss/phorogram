module

public import GridCounts.ConeBlocks
public import GridCounts.ConeMax
public import GridCounts.ConeSurvival

/-!
# From increment laws to the block bounds

For oracle/notes/ratio-one-general.md, §3, Lemma 1. A reference site can be
either end of a block. Run the walk from that end, reversing time and negating
the increments when necessary. Its minimum controls both the first moment of
the depth (the short block) and its small values (the long exterior block).
-/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {N a b i : ℕ} {K δ : ℝ}

/-- Distributional inputs in units of one step. No assumptions about
the starting height are needed. The overshoot bound is for both signs. -/
structure WalkInputs (μ : Measure Ω) (X : ℕ → Ω → ℝ) (N : ℕ) (K δ : ℝ) : Prop where
  one : 1 ≤ K
  mesh : δ ∈ Icc 0 1
  meas : ∀ j, Measurable (step X j)
  indep : iIndepFun (step X) μ
  int : ∀ j < N, Integrable (step X j) μ
  centered : ∀ j < N, (∫ ω, step X j ω ∂μ) = 0
  overshoot : ∀ j < N, ∀ D : Ω → ℝ, D = step X j ∨ D = -step X j →
    ∀ y : ℝ, 0 ≤ y → 0 ≤ ∫ ω in {ω | y + D ω < 0}, y + D ω + K ∂μ
  sq : ∀ a b, a ≤ b → b ≤ N →
    Integrable (fun ω => (X b ω - X a ω)^2) μ ∧
      (∫ ω, (X b ω - X a ω)^2 ∂μ) ≤ K^2 * ((b-a : ℕ) : ℝ)
  small : ∀ a b, a < b → b ≤ N → ∀ u h : ℝ, 0 ≤ h →
    μ.real {ω | |X b ω - X a ω - u| ≤ h} ≤ K * (h+δ) / √((b-a : ℕ) : ℝ)

namespace WalkInputs

private def span (i j : ℕ) := Ico (min i j) (max i j)

omit [MeasurableSpace Ω] in
private theorem diff_meas {s : Set ℕ} (h : span a b ⊆ s) :
    Measurable[fieldOf X s] (X b - X a) := by
  rcases le_total a b with hab|hba
  · exact local_diff (by simpa [span, hab] using h) hab
  · rw [← neg_sub (X a) (X b)]
    exact (local_diff (by simpa [span, hba] using h) hba).neg

/-- The walk, started at y, following sites r 0, r 1, ... -/
private def path (X : ℕ → Ω → ℝ) (r : ℕ → ℕ) (y : ℝ) (j : ℕ) (ω : Ω) :=
  y + (X (r j) ω - X (r 0) ω)

omit [MeasurableSpace Ω] in
private theorem path_diff (X : ℕ → Ω → ℝ) (r : ℕ → ℕ) (y : ℝ) (m n : ℕ) :
    path X r y n - path X r y m = X (r n) - X (r m) := by
  funext ω
  simp [path]

variable {r : ℕ → ℕ}

private def route (a b : ℕ) (r : ℕ → ℕ) : Prop :=
  r = (fun j => a+j) ∨ r = (fun j => b-j)

private theorem route_bounds (hr : route a b r) {m n : ℕ} (hm : m ≤ n) (_hn : n ≤ b-a) :
    span (r 0) (r m) ⊆ span (r 0) (r n) ∧
      Disjoint (span (r 0) (r m)) (span (r m) (r n)) := by
  simp only [span, Set.disjoint_left, Set.subset_def, Set.mem_Ico]
  rcases hr with rfl|rfl <;> dsimp only <;> constructor <;> intros <;> omega

omit [MeasurableSpace Ω] in
private theorem route_step (hr : route a b r) (hb : b ≤ N) (m : ℕ) (hm : m < b-a) :
    ∃ j < N, X (r (m+1)) - X (r m) = step X j ∨ X (r (m+1)) - X (r m) = -step X j := by
  rcases hr with rfl|rfl
  · exact ⟨a+m, by omega, Or.inl rfl⟩
  · refine ⟨b-(m+1), by omega, Or.inr ?_⟩
    funext ω
    simp only [Pi.sub_apply, Pi.neg_apply, step, show b-(m+1)+1 = b-m by omega, neg_sub]

omit [MeasurableSpace Ω] in
private theorem path_meas (hr : route a b r) {m n : ℕ} (hm : m ≤ n) (hn : n ≤ b-a) (y : ℝ) :
    Measurable[fieldOf X (span (r 0) (r n))] (path X r y m) :=
  measurable_const.add (diff_meas (route_bounds hr hm hn).1)

variable (w : WalkInputs μ X N K δ)
include w

private theorem path_indep (hr : route a b r) {m n : ℕ} (hm : m ≤ n) (hn : n ≤ b-a)
    {f : Ω → ℝ} (hf : Measurable[fieldOf X (span (r 0) (r m))] f) :
    IndepFun f (X (r n) - X (r m)) μ :=
  indep_of_indep_of_le (m₁ := fieldOf X (span (r 0) (r m)))
    (m₂ := fieldOf X (span (r m) (r n)))
    (w.indep.indepFun_set _ _ (route_bounds hr hm hn).2 w.meas)
    hf.comap_le (diff_meas (X := X) (Subset.refl _)).comap_le

variable [IsProbabilityMeasure μ]

private theorem path_int (hr : route a b r) (hb : b ≤ N) (y : ℝ) (n : ℕ) (hn : n ≤ b-a) :
    Integrable (path X r y n) μ := by
  induction n with
  | zero =>
    rw [show path X r y 0 = fun _ => y by ext; simp [path]]
    exact integrable_const _
  | succ n ih =>
    obtain ⟨j,hj,h⟩ := route_step (X := X) hr hb n hn
    have ht : Integrable (path X r y (n+1) - path X r y n) μ := by
      rw [path_diff]
      rcases h with h|h
      · rw [h]; exact w.int j hj
      · rw [h]; exact (w.int j hj).neg
    simpa using ht.add (ih (by omega))

private theorem path_small (hr : route a b r) (hb : b ≤ N) (m n : ℕ)
    (hm : m < n) (hn : n ≤ b-a) (u h : ℝ) (hh : 0 ≤ h) :
    μ.real {ω | u + (X (r n) - X (r m)) ω ∈ Icc 0 h} ≤
      K * (1+h) / √((n-m : ℕ) : ℝ) := by
  have hk : 0 ≤ K := by linarith [w.one]
  have le := mul_le_mul_of_nonneg_left (show h + δ ≤ 1 + h by linarith [w.mesh.2]) hk
  rcases hr with rfl|rfl
  · refine le_trans (measureReal_mono ?_) ((w.small (a+m) (a+n) (by omega)
      (by omega) (-u) h hh).trans ?_)
    · intro ω hω
      simp only [mem_ofPred_eq, Pi.sub_apply, mem_Icc] at hω ⊢
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [show a+n-(a+m) = n-m by omega]
      exact div_le_div_of_nonneg_right le (by positivity)
  · refine le_trans (measureReal_mono ?_) ((w.small (b-n) (b-m) (by omega)
      (by omega) u h hh).trans ?_)
    · intro ω hω
      simp only [mem_ofPred_eq, Pi.sub_apply, mem_Icc] at hω ⊢
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [show b-m-(b-n) = n-m by omega]
      exact div_le_div_of_nonneg_right le (by positivity)

private theorem path_survival (hr : route a b r) (hb : b ≤ N) (y : ℝ) :
    SurvivalInputs μ (path X r y) (b-a) y K K := by
  constructor
  · intro ω; simp [path]
  · intro n hn
    exact (path_meas hr le_rfl hn y).mono
      (measurable_pi_iff.mpr fun j : span (r 0) (r n) => w.meas j).comap_le le_rfl
  · exact w.path_int hr hb y
  · intro m n hm hn
    rw [path_diff]
    apply w.path_indep hr hm.le hn
    let _ := fieldOf X (span (r 0) (r m))
    have hs : MeasurableSet (survives (path X r y) m) := by
      simp only [survives, ofPred_forall]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
        measurableSet_le measurable_const (path_meas hr hk (hm.le.trans hn) y)
    exact Measurable.ite hs (path_meas hr le_rfl (hm.le.trans hn) y) measurable_const
  · intro n hn
    rw [path_diff]
    obtain ⟨j,hj,h⟩ := route_step (X := X) hr hb n hn
    rcases h with h|h
    · rw [h, w.centered j hj]
    · rw [h]; simp [integral_neg, w.centered j hj]
  · intro n hn
    rw [path_diff]
    obtain ⟨j,hj,h⟩ := route_step (X := X) hr hb n hn
    exact w.overshoot j hj _ h
  · intro m n hm hn
    simp only [path_diff]
    exact w.path_small hr hb m n hm hn

omit w [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
private theorem depth_route (X : ℕ → Ω → ℝ) (hab : a ≤ b) (hr : route a b r) :
    depth X a b (r 0) = walkMax (-path X r 0) (b-a) := by
  funext ω
  apply le_antisymm
  · refine depth_le hab fun k hk hk' => ?_
    obtain ⟨j,hj,hk⟩ : ∃ j ≤ b-a, r j = k := by
      rcases hr with rfl|rfl
      · exact ⟨k-a, by omega, Nat.add_sub_of_le hk⟩
      · exact ⟨b-k, by omega, by dsimp; omega⟩
    change _ ≤ ⨆ l : Fin (b-a+1), (-path X r 0) l ω
    refine le_ciSup_of_le (finite_range _).bddAbove ⟨j, Nat.lt_succ_of_le hj⟩ ?_
    simp [path, hk]
  · refine ciSup_le fun j => ?_
    have hs : a ≤ r j ∧ r j ≤ b := by
      rcases hr with rfl|rfl <;> dsimp only <;> omega
    simpa [path] using le_depth (X := X) (i := r 0) hs.1 hs.2 ω

omit w [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
private theorem depth_survives (X : ℕ → Ω → ℝ) (hab : a ≤ b) (hr : route a b r) (y : ℝ) :
    {ω | depth X a b (r 0) ω ≤ y} = survives (path X r y) (b-a) := by
  rw [depth_route X hab hr]
  ext ω
  constructor
  · intro h j hj
    have h' := (le_ciSup (Finite.bddAbove_range
      (fun k : Fin (b-a+1) => (-path X r 0) k ω)) ⟨j, Nat.lt_succ_of_le hj⟩).trans h
    simp only [Pi.neg_apply, path, zero_add] at h' ⊢
    linarith
  · intro h
    change (⨆ j : Fin (b-a+1), (-path X r 0) j ω) ≤ y
    refine ciSup_le fun j => ?_
    have hj := h j.val (Nat.le_of_lt_succ j.isLt)
    simp only [Pi.neg_apply, path, zero_add] at hj ⊢
    linarith

omit w [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
private theorem endpoint_route (hi : i = a ∨ i = b) : ∃ r, route a b r ∧ r 0 = i := by
  rcases hi with rfl|rfl
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inr rfl, Nat.sub_zero _⟩

theorem depth_small (hN : 0 < N) (hi : i = a ∨ i = b)
    (hab : a ≤ b) (hb : b ≤ N) (hl : N ≤ 8*(b-a)) (y : ℝ) (hy : 0 ≤ y) :
    μ.real {ω | depth X a b i ω ≤ y} ≤ 96 * K^2 * (1+y) / √N := by
  obtain ⟨r,hr,rfl⟩ := endpoint_route hi
  rw [depth_survives X hab hr, le_div_iff₀ (by positivity), mul_comm]
  have hs : √(N:ℝ) ≤ 3 * √(((b-a:ℕ):ℝ)+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast (show N ≤ 9 * (b-a+1) by omega)
  have hk := w.one
  have h := (w.path_survival hr hb y).survival_bound hy hk hk _ le_rfl
  refine (mul_le_mul_of_nonneg_right hs measureReal_nonneg).trans ?_
  have hk' : 0 ≤ K := by linarith
  have he : y + K ≤ K*(1+y) := by nlinarith
  linarith only [h, mul_le_mul_of_nonneg_left he hk']

theorem depth_mean (hi : i = a ∨ i = b) (hab : a ≤ b) (hb : b ≤ N) :
    Integrable (depth X a b i) μ ∧
    (∫ ω, depth X a b i ω ∂μ) ≤ 2 * K * √((b-a : ℕ) : ℝ) := by
  obtain ⟨r,hr,rfl⟩ := endpoint_route hi
  rw [depth_route X hab hr]
  let W := -path X r 0
  have hp := w.path_survival hr hb 0
  have hint (j : ℕ) (hj : j ≤ b-a) : Integrable (W j) μ := (hp.int j hj).neg
  have he (j : ℕ) : (fun ω => W (j+1) ω - W j ω) = -(X (r (j+1)) - X (r j)) := by
    funext ω
    simp [W, path]
  have hi (j : ℕ) (hj : j < b-a) :
      IndepFun (walkMax W j) (fun ω => W (j+1) ω - W j ω) μ := by
    rw [he]
    have hm : Measurable[fieldOf X (span (r 0) (r j))] (walkMax W j) := by
      let _ := fieldOf X (span (r 0) (r j))
      exact Measurable.iSup (f := fun k : Fin (j+1) => W k)
        fun k => (path_meas (X := X) hr (Nat.le_of_lt_succ k.isLt) hj.le 0).neg
    exact (w.path_indep hr (Nat.le_succ j) hj hm).comp measurable_id measurable_neg
  have cen (j : ℕ) (hj : j < b-a) : (∫ ω, W (j+1) ω - W j ω ∂μ) = 0 := by
    have h := hp.centered j hj
    rw [path_diff] at h
    rw [he]
    change (∫ ω, -((X (r (j+1)) - X (r j)) ω) ∂μ) = 0
    rw [integral_neg, h, neg_zero]
  have hsq : (fun ω => W (b-a) ω ^ 2) = fun ω => (X b ω - X a ω)^2 := by
    funext ω
    rcases hr with rfl|rfl
    · simp [W, path, Nat.add_sub_of_le hab]; ring
    · simp [W, path, Nat.sub_sub_self hab]
  obtain ⟨sq1,sq2⟩ := w.sq a b hab hb
  rw [← hsq] at sq1 sq2
  refine ⟨integrable_walkMax hint, (mean_max_le hint hi cen sq1 sq2).trans ?_⟩
  have hk : 0 ≤ K := by linarith [w.one]
  rw [sqrt_mul (by positivity), sqrt_sq hk, mul_assoc]

/-- The two block hypotheses for the cone estimate follow uniformly on
all subintervals and for both choices of reference endpoint. -/
theorem coneInputs (hN : 0 < N) : ConeInputs μ X N (96 * K^2) δ := by
  have hk := w.one
  have hK : 2 * K ≤ 96 * K^2 := by nlinarith
  refine ⟨by linarith, w.mesh.1, w.meas, w.indep, ?_, ?_, ?_⟩
  · intro b c hbc hc u h hh
    exact (w.small b c hbc hc u h hh).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hh w.mesh.1)) (by positivity))
  · intro a b i hi hab hb hl
    exact w.depth_small hN hi hab hb hl
  · intro a b i hi hab hb
    obtain ⟨hint,hle⟩ := w.depth_mean hi hab hb
    exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_right hK (by positivity))⟩

end WalkInputs
end OracleCount.GridCone

module

public import PseudoRegular.RunScale
public import Budget.PriceConst
import Mathlib.Tactic

/-! Comparison with bin pricing and regularity of the run price. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

theorem runEdge_single (c : ℕ → ℕ → ℝ) {i j : ℕ} (h : i < j) :
    runEdge c i j ≤ c i j := by
  simpa [stretch,Nat.add_sub_of_le h.le] using
    runEdge_le c (Nat.sub_pos_of_lt h) one_pos (show i+1*(j-i) = j by omega)

theorem runRisk_le_priceRisk (s a b δ : ℝ) (m : ℕ) :
    runRisk s a b δ m ≤ Budget.priceRisk s a b δ m :=
  integral_mono (optU_integrable s a b δ m) (Budget.optP_integrable s a b δ m)
    fun _ => opt_mono fun _ _ h _ => add_le_add (runEdge_single _ h) le_rfl

private theorem opt_stretch (c : ℕ → ℕ → ℝ) (i w q : ℕ) (hw : 0 < w) :
    opt c (i+q*w) ≤ opt c i + stretch c i w q := by
  unfold stretch
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (opt_le c (show i+q*w < i+(q+1)*w by rw [Nat.succ_mul]; omega)).trans
      (add_le_add ih le_rfl)

theorem opt_edge_free (c : ℕ → ℕ → ℝ) (m : ℕ) : opt (runEdge c) m = opt c m := by
  refine le_antisymm (opt_mono fun _ _ h _ => runEdge_single _ h) ?_
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 0
    · simp [h,opt_zero]
    obtain ⟨i,hi,e⟩ := opt_eq (runEdge c) (Nat.pos_of_ne_zero h)
    obtain ⟨w,q,hw,_,he,hc⟩ := runEdge_eq c hi
    rw [e,hc]
    exact (he ▸ opt_stretch c i w q hw : opt c m ≤ _).trans (add_le_add (ih i hi) le_rfl)

theorem runRisk_free (a b δ : ℝ) (m : ℕ) : runRisk 0 a b δ m = modelRisk a b δ m := by
  unfold runRisk costU modelRisk
  simp only [add_zero,opt_edge_free]

theorem priceU_zero : priceU 0 = sharpC := by
  simp only [priceU,sharpC,runRisk_free]

variable {s : ℝ}

theorem priceU_le_priceP (hs : 0 ≤ s) : priceU s ≤ Budget.priceP s := by
  refine le_ciInf fun p => (ciInf_le (priceU_bdd hs) p).trans ?_
  exact div_le_div_of_nonneg_right (runRisk_le_priceRisk _ _ _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) p.2.2.le)

theorem runRisk_le_add (hs : 0 ≤ s) (a b δ : ℝ) (m : ℕ) :
    runRisk s a b δ m ≤ modelRisk a b δ m + m*s :=
  (runRisk_le_priceRisk _ _ _ _ _).trans (Budget.priceRisk_le_add hs a b δ m)

theorem runRisk_mono {s' : ℝ} (h : s ≤ s') (a b δ : ℝ) (m : ℕ) :
    runRisk s a b δ m ≤ runRisk s' a b δ m :=
  integral_mono (optU_integrable s a b δ m) (optU_integrable s' a b δ m)
    fun _ => opt_mono fun _ _ _ _ => add_le_add le_rfl h

theorem runRisk_concave {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1)
    (a b δ : ℝ) (m : ℕ) : p * runRisk x a b δ m + q * runRisk y a b δ m ≤
      runRisk (p*x+q*y) a b δ m := by
  have h1 := (optU_integrable x a b δ m).const_mul p
  have h2 := (optU_integrable y a b δ m).const_mul q
  rw [runRisk, runRisk, runRisk, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 h2]
  exact integral_mono (h1.add h2) (optU_integrable _ a b δ m)
    fun g => Budget.opt_concave (runEdge (modelCost a b δ g)) hp hq h m

/-- Some grid comes close to the infimum. -/
theorem priceU_exists (s : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (δ : ℝ), 0 < m ∧ 0 < δ ∧
    runRisk s 1 1 δ m ≤ (priceU s + ε) * (m*δ) := by
  obtain ⟨⟨⟨m, δ⟩, hm, hδ⟩, h⟩ := exists_lt_of_ciInf_lt (show priceU s < priceU s + ε by linarith)
  have hm' : 0 < m := hm
  have hδ' : 0 < δ := hδ
  exact ⟨m, δ, hm, hδ, ((div_lt_iff₀ (by positivity)).1 h).le⟩

/-! ### Concavity, monotonicity, continuity -/

theorem priceU_mono : MonotoneOn priceU (Ici 0) := by
  intro x hx y _ h
  refine le_ciInf fun p => (ciInf_le (priceU_bdd hx) p).trans ?_
  exact div_le_div_of_nonneg_right (runRisk_mono h _ _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) p.2.2.le)

theorem priceU_concave : ConcaveOn ℝ (Ici 0) priceU := by
  refine ⟨convex_Ici 0, fun x hx y hy p q hp hq h => le_ciInf fun r => ?_⟩
  have hr : 0 ≤ (r.1.1:ℝ) * r.1.2 := mul_nonneg (Nat.cast_nonneg _) r.2.2.le
  have h1 := mul_le_mul_of_nonneg_left (ciInf_le (priceU_bdd hx) r) hp
  have h2 := mul_le_mul_of_nonneg_left (ciInf_le (priceU_bdd hy) r) hq
  have h3 := div_le_div_of_nonneg_right
    (runRisk_concave (x := x) (y := y) hp hq h 1 1 r.1.2 r.1.1) hr
  simp only [smul_eq_mul]
  rw [add_div, mul_div_assoc, mul_div_assoc] at h3
  exact (add_le_add h1 h2).trans h3

/-- At 0 the function has no jump. -/
theorem priceU_near_zero {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ s, 0 ≤ s → s ≤ η →
    priceU s ≤ priceU 0 + ε := by
  obtain ⟨m, δ, hm, hδ, h⟩ := priceU_exists 0 (half_pos hε)
  refine ⟨ε/2*δ, by positivity, fun s hs hsη => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp : (0:ℝ) < m * δ := by positivity
  have h1 := (priceU_mul_le hs hδ hm).trans (runRisk_le_add hs 1 1 δ m)
  rw [runRisk_free] at h
  have h2 := mul_le_mul_of_nonneg_left hsη hm'.le
  refine le_of_mul_le_mul_right ?_ hp
  linarith

theorem priceU_cont : ContinuousOn priceU (Ici 0) := by
  intro x hx
  rcases (show (0:ℝ) ≤ x from hx).eq_or_lt with rfl | h
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, h1⟩ := priceU_near_zero (half_pos hε)
    refine ⟨η, hη, fun {y} hy hd => ?_⟩
    have hy : (0:ℝ) ≤ y := hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy] at hd
    have h2 := h1 y hy hd.le
    have h3 := priceU_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  · have h1 : ContinuousOn priceU (Ioi 0) :=
      (priceU_concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
    exact (h1.continuousAt (Ioi_mem_nhds h)).continuousWithinAt

/-- U(max s 0) is a measurable function on the line. -/
theorem priceU_measurable {E : Type*} [MeasurableSpace E] {μ : Measure E} {u : E → ℝ}
    (hu : AEMeasurable u μ) (h0 : ∀ x, 0 ≤ u x) : AEMeasurable (fun x => priceU (u x)) μ := by
  have h1 : Monotone fun s : ℝ => priceU (max s 0) := fun x y h =>
    priceU_mono (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _))
      (max_le_max h le_rfl)
  refine (h1.measurable.comp_aemeasurable hu).congr (ae_of_all _ fun x => ?_)
  simp only [Function.comp, max_eq_left (h0 x)]


theorem sharpC_le_priceU (hs : 0 ≤ s) : sharpC ≤ priceU s :=
  priceU_zero ▸ priceU_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs

theorem priceU_nonneg (hs : 0 ≤ s) : 0 ≤ priceU s :=
  Real.iInf_nonneg fun p => div_nonneg (runRisk_nonneg hs _ zero_le_one p.2.2.le _)
    (mul_nonneg (Nat.cast_nonneg _) p.2.2.le)

end OracleCount.PseudoRegular

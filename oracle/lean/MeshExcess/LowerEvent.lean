module

public import MeshExcess.LowerSide
public import SharpCount.Osc
public import SharpCount.TwoBlocksModel
public import Mathlib.Probability.Independence.InfinitePi

/-! # The peak event has probability at least c r

Proposition 9 of `oracle/notes/wip/mesh-lower.md`, for any mesh with small gaps. The path to the
right of a centre e and the path to the left of e are independent walks, and each of them has the
shape of a peak with probability at least c √r (`side_prob`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk

/-- The path at mesh point l. -/
def path (p : ℕ → ℝ) (g : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range l, √(p (k+1) - p k) * g k

theorem path_succ (p g : ℕ → ℝ) (l : ℕ) :
    path p g (l+1) = path p g l + √(p (l+1) - p l) * g l := Finset.sum_range_succ _ _

/-- Steps to the right of e. -/
def stepR (p : ℕ → ℝ) (e k : ℕ) : ℝ := √(p (e+k+1) - p (e+k))

/-- Steps to the left of e. -/
def stepL (p : ℕ → ℝ) (e k : ℕ) : ℝ := √(p (e-k) - p (e-(k+1)))

variable {p : ℕ → ℝ} {μ : ℝ} {e M : ℕ}

theorem stepR_sq (h : IsMesh p μ) (e k : ℕ) : stepR p e k ^ 2 = p (e+k+1) - p (e+k) :=
  Real.sq_sqrt (sub_nonneg.2 (h.lt _).le)

theorem stepL_sq (h : IsMesh p μ) (e k : ℕ) : stepL p e k ^ 2 = p (e-k) - p (e-(k+1)) :=
  Real.sq_sqrt (sub_nonneg.2 (h.mono.monotone (by omega)))

theorem clockR (h : IsMesh p μ) (e k : ℕ) : clock (stepR p e) k = p (e+k) - p e := by
  induction k with
  | zero => simp [clock]
  | succ k ih => rw [clock_succ, ih, stepR_sq h, ← add_assoc]; ring

theorem clockL (h : IsMesh p μ) (e k : ℕ) : clock (stepL p e) k = p e - p (e-k) := by
  induction k with
  | zero => simp [clock]
  | succ k ih => rw [clock_succ, ih, stepL_sq h]; ring

theorem walkR (p g : ℕ → ℝ) (e k : ℕ) :
    walk (stepR p e) 0 (fun l => g (e+l)) k = path p g (e+k) - path p g e := by
  rw [walk, zero_add, path, path, Finset.sum_range_add, add_sub_cancel_left]
  rfl

theorem walkL (p g g' : ℕ → ℝ) (hg : ∀ l < e, g' l = -g (e-1-l)) {k : ℕ} (hk : k ≤ e) :
    walk (stepL p e) 0 g' k = path p g (e-k) - path p g e := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    have h1 := ih (by omega)
    rw [walk, zero_add] at h1 ⊢
    rw [Finset.sum_range_succ, h1, hg k (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, e - k = j + 1 := ⟨e-k-1, by omega⟩
    have h2 : e - (k+1) = j := by omega
    have h3 : e - 1 - k = j := by omega
    rw [stepL, hj, h2, h3, path_succ]; ring

/-- The event that both sides of e have the right shape. -/
def peakEv (p : ℕ → ℝ) (M e : ℕ) : Set (ℕ → ℝ) :=
  (fun g l => g (e+l)) ⁻¹' stayEv (M-e) (stepR p e) (sideD (stepR p e)) 0 ∩
  (fun g l => -g (if l < e then e-1-l else l)) ⁻¹' stayEv e (stepL p e) (sideD (stepL p e)) 0

theorem peak_good (h : IsMesh p μ) (hc : IsCentre p M e) {g : ℕ → ℝ} (hg : g ∈ peakEv p M e) :
    Good p (path p g) M e := by
  obtain ⟨hR, hL⟩ := hg
  have h1 : stepR p e 0 ^ 2 = p (e+1) - p e := stepR_sq h e 0
  have h2 : stepL p e 0 ^ 2 = p (e+1) - p e := by rw [stepL_sq h e 0, hc.eq]; simp
  have hM := hc.lt
  refine ⟨?_, fun l hl hle => ?_⟩
  · have := (hR 1 (by omega)).1 rfl
    rw [walkR, h1] at this; exact this
  · rcases lt_or_gt_of_ne hle with hlt | hgt
    · obtain ⟨k, hke, rfl⟩ : ∃ k, k ≤ e ∧ l = e - k := ⟨e-l, by omega, by omega⟩
      have h3 := (hL k (by omega)).2 (by omega)
      rw [walkL p g _ (fun l hl => by simp [hl]) (by omega), h2, clockL h] at h3
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (h.mono.monotone (by omega)))]
      exact h3
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have h3 := (hR (k+1) (by omega)).2 (by omega)
      rw [walkR, h1, clockR h] at h3
      rw [abs_of_nonneg (sub_nonneg.2 (h.mono.monotone (by omega)))]
      exact h3

theorem walk_congr {a : ℕ → ℝ} {x : ℝ} {g g' : ℕ → ℝ} {k : ℕ} (h : ∀ l < k, g l = g' l) :
    walk a x g k = walk a x g' k := by
  unfold walk
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]

theorem stayEv_congr {a : ℕ → ℝ} {x : ℝ} {g g' : ℕ → ℝ} {n : ℕ} {D : ℕ → Set ℝ}
    (h : ∀ l < n, g l = g' l) : g ∈ stayEv n a D x ↔ g' ∈ stayEv n a D x := by
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [walk_congr fun l hl => h l (hl.trans_le hk)]

/-- Events on disjoint finite sets of coordinates are independent. -/
theorem indep_coord {A B : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {S T : Finset ℕ} (hST : Disjoint S T)
    (h1 : ∀ g g' : ℕ → ℝ, (∀ l ∈ S, g l = g' l) → (g ∈ A ↔ g' ∈ A))
    (h2 : ∀ g g' : ℕ → ℝ, (∀ l ∈ T, g l = g' l) → (g ∈ B ↔ g' ∈ B)) :
    gaussLaw.real (A ∩ B) = gaussLaw.real A * gaussLaw.real B := by
  have hi : iIndepFun (fun (i : ℕ) (g : ℕ → ℝ) => g i) gaussLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ y => y)
      fun _ => measurable_id
  have h := hi.indepFun_finset S T hST fun i => measurable_pi_apply i
  let ext (S : Finset ℕ) (u : S → ℝ) (l : ℕ) : ℝ := if hl : l ∈ S then u ⟨l, hl⟩ else 0
  have hm (S : Finset ℕ) : Measurable (ext S) := by
    refine Measurable.of_eval fun l => ?_
    by_cases hl : l ∈ S
    · simpa [ext, hl] using measurable_pi_apply _
    · simp [ext, hl]
  have eA : A = (fun (g : ℕ → ℝ) (i : S) => g i) ⁻¹' (ext S ⁻¹' A) := by
    ext g; exact h1 _ _ fun l hl => by simp [ext, hl]
  have eB : B = (fun (g : ℕ → ℝ) (i : T) => g i) ⁻¹' (ext T ⁻¹' B) := by
    ext g; exact h2 _ _ fun l hl => by simp [ext, hl]
  have := h.measure_inter_preimage_eq_mul _ _ (hm S hA) (hm T hB)
  rw [← eA, ← eB] at this
  simp only [measureReal_def, this, ENNReal.toReal_mul]

theorem peakEv_meas (p : ℕ → ℝ) (M e : ℕ) : MeasurableSet (peakEv p M e) := by
  refine MeasurableSet.inter ?_ ?_
  · exact (stayEv_meas _ _ (sideD_meas _) 0).preimage (by fun_prop)
  · exact (stayEv_meas _ _ (sideD_meas _) 0).preimage (by fun_prop)

/-- **Proposition 9.** On any mesh with gaps at most μ, the path has a peak at a given centre with
probability at least c times the gap there. -/
theorem peak_prob : ∃ μ > 0, μ ≤ 1/10^10 ∧ ∃ c > 0, ∀ {p : ℕ → ℝ} {M e : ℕ}, IsMesh p μ →
    IsCentre p M e → c * (p (e+1) - p e) ≤ gaussLaw.real (peakEv p M e) := by
  obtain ⟨μ, hμ, hμ', c, hc, H⟩ := side_prob
  refine ⟨μ, hμ, hμ', c^2, by positivity, fun {p M e} h he => ?_⟩
  have hM := he.lt
  have h0 := he.pos
  have hr : 0 < p (e+1) - p e := sub_pos.2 (h.lt e)
  have r1 : stepR p e 0 = √(p (e+1) - p e) := rfl
  have l1 : stepL p e 0 = √(p (e+1) - p e) := by rw [stepL, he.eq]; rfl
  have hR := H (a := stepR p e) (n := M-e) (by omega) (by rw [r1]; exact Real.sqrt_pos.2 hr)
    fun k _ => by rw [stepR_sq h]; exact h.gap _
  have hL := H (a := stepL p e) (n := e) h0 (by rw [l1]; exact Real.sqrt_pos.2 hr)
    fun k hk => by
      rw [stepL_sq h]
      obtain ⟨j, hj⟩ : ∃ j, e - k = j + 1 := ⟨e-k-1, by omega⟩
      rw [hj, show e - (k+1) = j by omega]; exact h.gap _
  have mR := stayEv_meas (M-e) (stepR p e) (sideD_meas (stepR p e)) 0
  have mL := stayEv_meas e (stepL p e) (sideD_meas (stepL p e)) 0
  rw [r1, ← stay_eq _ _ (sideD_meas _)] at hR
  rw [l1, ← stay_eq _ _ (sideD_meas _)] at hL
  have inj : Function.Injective fun l => if l < e then e-1-l else l := by
    intro i j hij
    dsimp only at hij
    split_ifs at hij <;> omega
  have fL : Measurable fun (g : ℕ → ℝ) l => -g (if l < e then e-1-l else l) := by fun_prop
  have lawL : gaussLaw.map (fun g l => -g (if l < e then e-1-l else l)) = gaussLaw := by
    have h1 := SharpCount.Mesh.gaussLaw_comp inj
    have h2 := SharpCount.gaussLaw_neg
    conv_rhs => rw [← h2, ← h1]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have fR : Measurable fun (g : ℕ → ℝ) l => g (e+l) := by fun_prop
  rw [peakEv, indep_coord (S := Finset.Ico e M) (T := Finset.range e)
    (measurableSet_preimage fR mR) (measurableSet_preimage fL mL)
    (Finset.disjoint_left.2 fun l h1 h2 => by simp at h1 h2; omega)
    (fun g g' hg => stayEv_congr fun l hl => hg _ (by simp; omega))
    (fun g g' hg => stayEv_congr fun l hl => by
      dsimp only; rw [hg _ (by simp [hl]; omega)])]
  have eR : gaussLaw.real ((fun g l => g (e+l)) ⁻¹'
      stayEv (M-e) (stepR p e) (sideD (stepR p e)) 0) = _ :=
    (map_measureReal_apply fR mR).symm.trans (by rw [gaussLaw_shift e])
  have eL : gaussLaw.real ((fun g l => -g (if l < e then e-1-l else l)) ⁻¹'
      stayEv e (stepL p e) (sideD (stepL p e)) 0) = _ :=
    (map_measureReal_apply fL mL).symm.trans (by rw [lawL])
  rw [eR, eL]
  have hs := Real.sqrt_nonneg (p (e+1) - p e)
  calc c^2 * (p (e+1) - p e) = (c * √(p (e+1) - p e)) * (c * √(p (e+1) - p e)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hr.le]; ring
    _ ≤ _ := mul_le_mul hR hL (by positivity) measureReal_nonneg

end OracleCount.MeshExcess

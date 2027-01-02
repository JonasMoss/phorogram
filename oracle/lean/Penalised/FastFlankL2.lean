module
public import Penalised.FastFlankMoment
import Mathlib.Tactic

/-! The total count after redrawing the unselected cells agrees in mean square at every exponent below 1/60. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankL2
open Real Set MeasureTheory ProbabilityTheory Filter Topology PressureGrid PressureGaussian PressureSlope RigidityTheorem RigidityWinner RefreshNormal FlankLocal FlankTotal RefreshFrame RefreshPilot RefreshPlan RefreshGrid RefreshSupport RefreshSwap FlankGaussian FlankRefresh FlankMoment
open scoped Classical

variable {m q N : ℕ} {p t l r a B : ℝ} {G : Grid m}

theorem saving (ha : a < 1/60) :
    ∀ᶠ p : ℝ in atTop, 8*p^(-146:ℝ) + 2*p^(-(1:ℝ)/60) * FlankTotal.cost p ^ 2 ≤ p^(-a) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    RefreshPowers.logs (4*14000012^2) 2
      (show 0 < 5*(1/60-a) by linarith),
    (tendsto_rpow_atTop (show 0 < 146-a by linarith)).eventually (eventually_ge_atTop 16)]
    with p hp hl hs ht
  have h₁ : 16*p^(-146:ℝ) ≤ p^(-a) := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ p^(-146:ℝ))).trans_eq ?_
    rw [← rpow_add hp]
    ring_nf
  have h₂ : 4*FlankTotal.cost p ^ 2 ≤ p ^ (1/60-a) := by
    rw [rpow_two,show 5*(1/60-a)/5 = 1/60-a by ring] at hs
    refine le_trans ?_ hs
    rw [mul_assoc,← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (by norm_num)
    all_goals unfold FlankTotal.cost; linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ p ^ (-(1:ℝ)/60))
  rw [← rpow_add hp,show (1:ℝ)/60-a + -1/60 = -a by ring] at h₃
  linarith only [h₁,h₃]

def jump (G : Grid m) (R : Rotation m) (P : Pilot m) (t : ℝ) (x : Draw m) :=
  number G t (raw R x) - number G t (raw R (moved (shuffle P) x))

theorem moment {R : Rotation m} {P : Pilot m} {E : Set (Vec m)}
    (h : FlankRefresh.Control G p E) (ht : t ∈ Icc (pos (p+2)) (pos (p-1)))
    (hw : Window G p l r) (hs : FlankRefresh.Supported G R P.allowed l r) :
    Integrable (fun x => jump G R P t x ^ 2) (joint (Axis m)) ∧
    (∫ x, jump G R P t x ^ 2 ∂joint (Axis m)) ≤
      8*p^(-146:ℝ) + (joint (Axis m)).real (CombRefresh.changes R G P t)*FlankTotal.cost p ^ 2 := by
  let T := moved (shuffle P)
  let A := raw R ⁻¹' E
  have hA : MeasurableSet A := (frame (original m) R).meas h.meas
  obtain ⟨he,hm⟩ := RefreshBound.either_bound (shuffle P) hA
  have hr : (joint (Axis m)).real A ≤ p^(-226:ℝ) :=
    ((CombRefresh.standard R (original m)).measureReal_preimage h.meas.nullMeasurableSet).trans_le h.rare
  have hd : change G t (raw R) (raw R ∘ T) = CombRefresh.changes R G P t := by
    ext x
    simp only [change,number,mem_ofPred_eq,Function.comp_apply,ne_eq,Nat.cast_inj,
      CombRefresh.changes,inputs,raw,T]
  rw [← hd]
  refine FlankMoment.second h.large h.experiment (frame (original m) R).meas
    ((frame (original m) R).meas.comp (preserves (shuffle P)).measurable)
    he (hm.trans (mul_le_mul_of_nonneg_left hr (by norm_num))) ?_
  intro x hx
  exact FlankTotal.count h.experiment.full (h.good (raw R x) (fun h => hx (Or.inl h)) t ht)
    (h.good (raw R (T x)) (fun h => hx (Or.inr h)) t ht) hw (exterior (off (P := P) hs x) t)

theorem unselected (hB : 0 ≤ B) (ha : a < 1/60) :
    ∀ᶠ p : ℝ in atTop, ∀ {m q N : ℕ} {G : Grid m} {l r t : ℝ}
      (R : Rotation m) (U : Set (Fin m)) (slot : Fin m → Fin N),
      Experiment G p → CombCoupled.Block G q t p B l r → t ∈ Icc (pos (p+2)) (pos (p-1)) →
      (RigidityScale.length p:ℝ) ≤ N*CombMesh.step q G.step →
      CombRefresh.Supported R U slot G q l r (CombMesh.step q G.step) →
      ∃ (S : Vec m → Finset (Fin N)) (hs : ∀ i, MeasurableSet {z | i ∈ S z}),
        (∀ z, ((S z).card:ℝ) ≤ (12*√(RigidityRates.band p))^2 * Fintype.card (Fin N)) ∧
        (joint (Axis m)).real (CombRefresh.miss R G (CombRefresh.policy R U slot S hs) t)
          ≤ p ^ (-(1:ℝ)/60) ∧
        Integrable (fun x => jump G R (CombRefresh.policy R U slot S hs) t x ^ 2) (joint (Axis m)) ∧
        (∫ x, jump G R (CombRefresh.policy R U slot S hs) t x ^ 2 ∂joint (Axis m)) ≤ p^(-a) := by
  filter_upwards [FlankRefresh.eventual,CombRefresh.unselected hB,saving ha]
    with p h hu hv m q N G l r t R U slot hg hb ht hn hc
  obtain ⟨E,he⟩ := h hg
  obtain ⟨S,hs,hf,hm,hj⟩ := hu R U slot hg hb ht hn hc
  obtain ⟨hi,hk⟩ := moment (P := CombRefresh.policy R U slot S hs) he ht
    (block he.large hb.lo hb.hi hb.length) (support_of_fine hc)
  exact ⟨S,hs,hf,hm,hi,hk.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hj (sq_nonneg _))).trans hv)⟩

end OracleCount.Penalised.Extreme.Fast.FlankL2

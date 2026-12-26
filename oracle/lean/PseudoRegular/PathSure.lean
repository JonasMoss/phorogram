module

public import PseudoRegular.GridScore
public import Mathlib.Probability.StrongLaw
public import PriceLimit.AllCurves
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real SharpRisk PriceLimit SharpCount.Mesh
open scoped Topology
local notation "Path" => C(unitInterval, ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {Q R : ℕ → Ω → Prop} {τ : ℝ}

/-- Outer probability suffices for events uniform over the adaptive curves.
The horizon is a sufficiently large multiple of the block length. -/
def PathSure (P : Measure Ω) (Q : ℕ → Ω → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 0 < D ∧ ∀ᶠ K in atTop,
    D ∣ K → P.real {ω | ¬ Q K ω} ≤ ε

theorem PathSure.mono [IsFiniteMeasure P] (h : PathSure P Q)
    (hr : ∀ᶠ K in atTop, ∀ᵐ ω ∂P, Q K ω → R K ω) : PathSure P R := by
  intro ε he
  obtain ⟨D,hd,hh⟩ := h ε he
  refine ⟨D,hd,?_⟩
  filter_upwards [hh,hr] with K hk h1 hdv
  apply le_trans _ (hk hdv)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h1] with ω hω using mt hω

theorem PathSure.and [IsFiniteMeasure P] (h : PathSure P Q) (g : PathSure P R) :
    PathSure P fun K ω => Q K ω ∧ R K ω := by
  intro ε he
  obtain ⟨D,hd,hh⟩ := h _ (half_pos he)
  obtain ⟨E,he,ht⟩ := g _ (half_pos he)
  refine ⟨D*E,by positivity,?_⟩
  filter_upwards [hh,ht] with K hk hl hdv
  apply (measureReal_mono (show {ω | ¬ (Q K ω ∧ R K ω)} ⊆
    {ω | ¬ Q K ω} ∪ {ω | ¬ R K ω} by intro ω; simp; tauto)).trans
  exact (measureReal_union_le _ _).trans ((add_le_add
    (hk ((dvd_mul_right _ _).trans hdv)) (hl ((dvd_mul_left _ _).trans hdv))).trans_eq (add_halves _))

theorem pathSure_walk (h : IsBrownianReal W P) {d : ℝ} (hd : 0 < d)
    {Q : ℕ → (ℕ → ℝ) → Prop} (hq : Sure Q) {b : ℕ} (hb : 0 < b) :
    PathSure P fun K ω => Q (K*b) (walkSample W d ω) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  intro ε he
  obtain ⟨D,hD,hh⟩ := hq ε he
  refine ⟨D,hD,?_⟩
  filter_upwards [(tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hb)
    tendsto_id).eventually hh] with K hk hK
  obtain ⟨A,ha,hm,hw⟩ := hk (dvd_mul_of_dvd_left hK b)
  change gaussLaw.real {g | g ∈ A} ≤ ε at hm
  rw [← (walkSample_law h hd).measureReal_eq (p := fun g => g ∈ A) ha] at hm
  exact (measureReal_mono (fun ω hω => by
    by_contra hn
    exact hω (hw _ hn))).trans hm

theorem PathSure.of_average [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {c a : ℝ}
    (hm : ∀ i, Integrable (Y i) P) (hc : c < a)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Y i ω) / n)
      atTop (𝓝 c)) :
    PathSure P fun K ω => (∑ i ∈ Finset.range K, Y i ω) ≤ a*K := by
  intro ε he
  let f := fun n : ℕ => fun ω => (∑ i ∈ Finset.range n, Y i ω) / n
  have hf (n) : AEStronglyMeasurable (f n) P :=
    ((integrable_finsetSum _ fun i _ => hm i).div_const _).aestronglyMeasurable

  have hu := tendstoInMeasure_of_tendsto_ae (g := fun _ => c) hf ht
  have hv := tendstoInMeasure_iff_measureReal_norm.mp hu (a-c) (sub_pos.mpr hc)
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hv.eventually_le_const he,eventually_gt_atTop 0] with K hk hK _
  refine (measureReal_mono ?_).trans hk
  intro ω hω
  have h1 : a < f K ω := (lt_div_iff₀ (by positivity : (0:ℝ) < K)).mpr (not_le.mp hω)
  change a-c ≤ ‖f K ω - c‖
  rw [Real.norm_eq_abs]
  exact le_trans (by linarith : a-c ≤ f K ω-c) (le_abs_self _)

theorem pathSure_windows (h : IsBrownianReal W P) (ht : 0 < τ)
    {E : Path → ℝ} (hi : Integrable E unitBrownianLaw) {a : ℝ}
    (ha : (∫ w, E w ∂unitBrownianLaw) < a) :
    PathSure P fun K ω =>
      (∑ i ∈ Finset.range K, E (normWindow h (i*τ) τ ω)) ≤ a*K := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let Y := fun i : ℕ => normWindow h (i*τ) τ
  have hy (i) : HasLaw (Y i) unitBrownianLaw P := normWindow_law h (by positivity) ht
  have hm (i) : AEMeasurable E (P.map (Y i)) := by
    rw [(hy i).map_eq]
    exact hi.aemeasurable
  have hin (i) : Integrable (E ∘ Y i) P := by
    rw [← integrable_map_measure (hm i).aestronglyMeasurable (hy i).aemeasurable,(hy i).map_eq]
    exact hi
  have hI : iIndepFun Y P := by
    have hs (i j : ℕ) (hij : i ≠ j) : i*τ + τ ≤ j*τ ∨ j*τ + τ ≤ i*τ := by
      rcases lt_or_gt_of_ne hij with h|h
      · left
        nlinarith [show (i:ℝ)+1 ≤ j by exact_mod_cast h]
      right
      nlinarith [show (j:ℝ)+1 ≤ i by exact_mod_cast h]
    have hsm : Measurable fun x : Path => (√τ)⁻¹ • x := by fun_prop
    exact (windowMk_indep h (fun _ => ht.le) hs).comp (fun _ x => (√τ)⁻¹ • x) (fun _ => hsm)

  apply PathSure.of_average (Y := fun i => E ∘ Y i) hin ha
  have hiid := strong_law_ae_real (fun i => E ∘ Y i) (hin 0)
    (fun i j hij => (hI.indepFun hij).comp₀ (hy i).aemeasurable (hy j).aemeasurable (hm i) (hm j))
    (fun i => ((hy i).identDistrib (hy 0)).comp_of_aemeasurable (hm i))
  have he : (∫ ω, (E ∘ Y 0) ω ∂P) = ∫ w, E w ∂unitBrownianLaw := by
    rw [← (hy 0).map_eq,integral_map (hy 0).aemeasurable (hm 0).aestronglyMeasurable]
    rfl
  rwa [he] at hiid

end OracleCount.PseudoRegular

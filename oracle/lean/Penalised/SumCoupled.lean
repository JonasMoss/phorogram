module
public import Penalised.SumSecant
public import Penalised.ClockLimit
import Mathlib.Tactic

/-! Concrete independent Wiener paths on the full grid, and a joint
empirical coupling on a patch with positive reference heights. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem wiener_windows (m J : ℕ) :
    (∀ i : Fin m, HasLaw (fun ω : Fin m → Path => ω i) wiener (Measure.pi (fun _ : Fin m => wiener))) ∧
    iIndepFun (fun (i : Fin m) (ω : Fin m → Path) (t : Icc (0:ℝ) J) =>
      ω i t.val) (Measure.pi (fun _ : Fin m => wiener)) := by
  refine ⟨fun i => (measurePreserving_eval (fun _ : Fin m => wiener) i).hasLaw,?_⟩
  exact iIndepFun_pi (μ := fun _ : Fin m => wiener)
    (X := fun _ (P : Path) (t : Icc (0:ℝ) J) => P t.val)
    (fun _ => by apply Measurable.aemeasurable; apply Measurable.of_eval; intro t; exact ContinuousMap.measurable_eval t.val)

variable {f : ℝ → ℝ} {a b c p q ε η : ℝ} {w : ℕ → ℝ}

theorem wiener_sum_limit (hf : H1Density f) (hc : 0<c) (hp : 0≤p) (hq : |q|≤1/2)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      MSEBound (Measure.pi (fun _ : Fin (gridCount 0 1 (w n) J) => wiener))
        (blockCostSum f n (fullGrid (w n) J) (w n) p q J (fun i ω => ω i))
        (profile f c p q) ε := by
  filter_upwards [full_sum_limit hf hc hp hq hw he] with J h
  filter_upwards [h] with n hn
  let m := gridCount 0 1 (w n) J
  exact hn (wiener_windows m J).1 (wiener_windows m J).2

theorem coupled_patch_sum (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0<c) (hp : 0≤p) (hq : |q|≤1/2)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ},
      CoversPatch a b w J x → ∀ {u : ℝ}, 0 < u →
      (∀ᶠ n in atTop, ∀ i, u ≤ f (x n i)) →
      ∀ᶠ n in atTop, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (X : Ω → Fin n → ℝ) (P : Fin (k n) → Ω → Path),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧
        (∀ i, HasLaw (P i) wiener μ) ∧
        iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ ∧
        μ.real {ω | ¬goodApprox f (x n) (w n) J (X ω) (fun i => P i ω) ε} ≤ η ∧
        MSEBound μ (blockCostSum f n (x n) (w n) p q J P) (patchLimit f a b c p q) ε := by
  filter_upwards [optimized_sum_limit hf ha hb hc hp hq hw he,eventually_gt_atTop 0]
    with J H hj k x hx u hu hu'
  have hcouple := empirical_coupling (x := x) hf hc hu hj hw (by
    filter_upwards [hx.1,hu'] with n h hn
    exact ⟨fun i => ha.trans (h.1 i),fun i => (h.2.1 i).trans hb,hn,h.2.2⟩) he hη
  filter_upwards [H hx,hcouple] with n hn h
  obtain ⟨Ω,m,μ,i,X,P,hX,hP,hi,hg⟩ := h
  exact ⟨Ω,m,μ,i,X,P,hX,hP,hi,hg,hn hP hi⟩

end OracleCount.Penalised.Local

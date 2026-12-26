module
public import Penalised.SumAverage
public import Penalised.SumGrid
public import Penalised.SumConcentration
public import Penalised.SumBaseline
import Mathlib.Tactic

/-! Mean-square limits on deterministic patches, uniform over couplings
whose restrictions to the fitted Brownian windows are independent. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {a b c p q ε : ℝ} {w : ℕ → ℝ} {J : ℕ}
    {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}

def MSEBound (μ : Measure Ω) (Y : Ω → ℝ) (L ε : ℝ) :=
  MemLp Y 2 μ ∧ (∫ ω, (Y ω - L)^2 ∂μ) ≤ ε

theorem MSEBound.int {Y : Ω → ℝ} (h : MSEBound μ Y a ε) (b : ℝ) :
    Integrable (fun ω => (Y ω - b)^2) μ :=
  (h.1.sub (memLp_const b)).integrable_sq

theorem MSEBound.tail {Y : Ω → ℝ} (h : MSEBound μ Y a ε) {r : ℝ} (hr : 0 < r) :
    μ.real {ω | r ≤ |Y ω - a|} ≤ ε / r^2 := by
  rw [le_div_iff₀ (by positivity : 0 < r^2),mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) (h.int a) (r^2)).trans h.2)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact measureReal_mono fun _ hω => (pow_le_pow_left₀ hr.le hω 2).trans_eq (sq_abs _)

theorem MSEBound.shift {Y : Ω → ℝ} {d : ℝ} (h : MSEBound μ Y a d)
    (he : 2*d + 2*(a-b)^2 ≤ ε) : MSEBound μ Y b ε := by
  refine ⟨h.1,?_⟩
  have hi := (h.int a).const_mul (2:ℝ)
  have hj := integrable_const (μ := μ) (2*(a-b)^2)
  refine (integral_mono (h.int b) (hi.add hj) ?_).trans ?_
  · intro ω
    change (Y ω-b)^2 ≤ 2*(Y ω-a)^2 + 2*(a-b)^2
    linarith [sq_nonneg (Y ω-2*a+b)]
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const,probReal_univ,one_smul]
  linarith [h.2]

def blockCostSum (f : ℝ → ℝ) (n : ℕ) {m : ℕ} (x : Fin m → ℝ) (w p q : ℝ)
    (J : ℕ) (P : Fin m → Ω → Path) :=
  sumCost (f ∘ x) (fun i => blockSlope f n (x i) w J) w p q J P

def SumClose (f : ℝ → ℝ) (n : ℕ) {m : ℕ} (x : Fin m → ℝ) (w p q : ℝ)
    (J : ℕ) (L ε : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Fin m → Ω → Path}, (∀ i, HasLaw (P i) wiener μ) →
    iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ →
    MSEBound μ (blockCostSum f n x w p q J P) L ε

theorem patch_sum_limit (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0<c) (hp : 0≤p) (hq : |q|≤1/2) (hJ : 0<J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hx : CoversPatch a b w J x) (he : 0 < ε) :
    ∀ᶠ n in atTop, SumClose f n (x n) (w n) p q J (patchMean f a b c p q J) ε := by
  obtain ⟨K,hK,hv⟩ := sum_mse hf hc hp hq hJ hw
  obtain ⟨_,_,hm⟩ := sum_moments hp hq J
  have ht := ((blockMeans_limit hf ha hb hc hp hq hJ hw hx).sub_const
    (patchMean f a b c p q J)).pow 2
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0)] at ht
  filter_upwards [hx.1,hv,ht.eventually_lt_const (by positivity : 0 < ε/4),
    width_window hc (by positivity : 0 < ε/4/K) hw] with n hn hvar hbias hwidth
  intro Ω m μ inst P hP hi
  have h := hvar hP hi (x n) (fun i => ha.trans (hn.1 i))
    (fun i => (hn.2.1 i).trans hb) hn.2.2
  have hv' : MSEBound μ (blockCostSum f n (x n) (w n) p q J P)
      (blockMeans f n (x n) (w n) p q J) (K*w n) :=
    ⟨(hm hP hi _ _ _).1,h.2⟩
  apply hv'.shift
  linarith [(le_div_iff₀ hK).mp hwidth.2.2.1]

theorem optimized_sum_limit (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0<c) (hp : 0≤p) (hq : |q|≤1/2)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ},
      CoversPatch a b w J x → ∀ᶠ n in atTop,
        SumClose f n (x n) (w n) p q J (patchLimit f a b c p q) ε := by
  have ht := ((patchMean_limit hf ha hb c hp hq).sub_const (patchLimit f a b c p q)).pow 2
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0)] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const (by positivity : 0 < ε/4)]
    with J hj hJ k x hx
  filter_upwards [patch_sum_limit hf ha hb hc hp hq hj hw hx (by positivity : 0 < ε/4)]
    with n hn Ω m μ inst P hP hi
  exact (hn hP hi).shift (by linarith)

def fullGrid (w : ℝ) (J : ℕ) (i : Fin (gridCount 0 1 w J)) := gridStart 0 w J i.val

theorem full_sum_limit (hf : H1Density f) (hc : 0<c) (hp : 0≤p) (hq : |q|≤1/2)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop,
      SumClose f n (fullGrid (w n) J) (w n) p q J (profile f c p q) ε := by
  filter_upwards [optimized_sum_limit hf le_rfl le_rfl hc hp hq hw he,
    eventually_gt_atTop 0] with J h hj
  exact h (x := fun n => fullGrid (w n) J) (grid_cover zero_le_one hc hj hw)

end OracleCount.Penalised.Local

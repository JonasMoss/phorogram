module

public import PseudoRegular.RunGrid
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! Coupling Gaussian run optima at different meshes through one Brownian path. -/
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

-- W standard Brownian on [0,1], scaled by sqrt H hence no H in noise
def pathCost (a b H : ℝ) (w : ℝ → ℝ) (e : ℝ × ℝ) : ℝ :=
  a^2 * ((e.2-e.1)*H)^3 / 12 + b * (w e.2-w e.1)^2 / (e.2-e.1)
def pathGrid (s a b H : ℝ) (m : ℕ) (w : ℝ → ℝ) :=
  SharpRisk.opt (fun i j => runEdge (fun i j => pathCost a b H w ((i:ℝ)/m,(j:ℝ)/m)) i j + s) m

def gridNoise (m : ℕ) (w : ℝ → ℝ) (i : Fin m) : ℝ :=
  √m * (w (((i.val+1:ℕ):ℝ)/m) - w ((i.val:ℝ)/m))

def GridLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → HasLaw (fun ω => gridNoise m (W ω)) (Measure.pi fun _ => gaussianReal 0 1) P

def extendGrid {m : ℕ} (g : Fin m → ℝ) (i : ℕ) :=
  if hi : i < m then g ⟨i,hi⟩ else 0

private theorem edge_le {c c' : ℕ → ℕ → ℝ} {i j : ℕ} (h : i < j)
    (hc : ∀ a b, a < b → b ≤ j → c a b ≤ c' a b) :
    runEdge c i j ≤ runEdge c' i j := by
  obtain ⟨w,q,hw,hq,he,hc'⟩ := runEdge_eq c' h
  rw [hc']
  refine (runEdge_le c hw hq he).trans (Finset.sum_le_sum fun k hk => hc _ _ ?_ ?_)
  · rw [Nat.add_mul,one_mul]; omega
  · rw [← he]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.mem_range.mp hk)) _

private theorem opt_edges {c c' : ℕ → ℕ → ℝ} {m : ℕ} (s : ℝ)
    (hc : ∀ i j, i < j → j ≤ m → c i j = c' i j) :
    opt (fun i j => runEdge c i j + s) m = opt (fun i j => runEdge c' i j + s) m :=
  le_antisymm
    (opt_mono fun _ _ h hj => add_le_add (edge_le h (fun i j hij h' =>
      (hc i j hij (h'.trans hj)).le)) le_rfl)
    (opt_mono fun _ _ h hj => add_le_add (edge_le h (fun i j hij h' =>
      (hc i j hij (h'.trans hj)).ge)) le_rfl)

theorem pathGrid_eq (s a b H : ℝ) {m : ℕ} (hm : 0 < m) (w : ℝ → ℝ) :
    pathGrid s a b H m w = opt (costU s a b (H/m) (extendGrid (gridNoise m w))) m := by
  apply opt_edges
  intro i j hij hj
  have hsum : ∑ l ∈ Finset.Ico i j, extendGrid (gridNoise m w) l =
      √m * (w ((j:ℝ)/m) - w ((i:ℝ)/m)) := by
    rw [← Finset.sum_Ico_sub (fun k : ℕ => w ((k:ℝ)/m)) hij.le,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [extendGrid,dite_eq_left ((Finset.mem_Ico.mp hl).2.trans_le hj)]
    rfl
  unfold pathCost modelCost
  dsimp only
  rw [hsum,mul_pow (√m),sq_sqrt (Nat.cast_nonneg _),← sub_div]
  have h : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  field_simp

theorem pathGrid_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ → ℝ} (hw : GridLaw P W) (s a b H : ℝ) {m : ℕ} (hm : 0 < m) :
    Integrable (fun ω => pathGrid s a b H m (W ω)) P ∧
    (∫ ω, pathGrid s a b H m (W ω) ∂P) = runRisk s a b (H/m) m := by
  let F (v : Fin m → ℝ) := opt (costU s a b (H/m) (extendGrid v)) m
  let Z := fun ω => gridNoise m (W ω)
  let G := fun (g : ℕ → ℝ) (l : Fin m) => g l
  have hG : Measurable G := Measurable.of_eval fun _ => measurable_pi_apply _
  have hp : Measurable (extendGrid (m := m)) := by
    refine Measurable.of_eval fun i => ?_
    unfold extendGrid
    split <;> fun_prop
  have hF : Measurable F := (optU_measurable _ _ _ _ _).comp hp
  have hZ : AEMeasurable Z P := (hw m hm).aemeasurable
  have hl : gaussLaw.map G = P.map Z := (gaussLaw_fin m).trans (hw m hm).map_eq.symm
  have e (g : ℕ → ℝ) : opt (costU s a b (H/m) g) m = F (G g) := by
    apply opt_edges
    intro i j _ hj
    unfold modelCost
    rw [Finset.sum_congr rfl (g := fun l => extendGrid (G g) l) (fun l hl => by
      rw [extendGrid,dite_eq_left ((Finset.mem_Ico.mp hl).2.trans_le hj)]
      )]
  have hi := optU_integrable s a b (H/m) m
  have e1 (ω) : pathGrid s a b H m (W ω) = F (Z ω) := pathGrid_eq s a b H hm _
  simp only [e,runRisk,e1] at hi ⊢
  have hfi : Integrable F (gaussLaw.map G) :=
    (integrable_map_measure hF.aestronglyMeasurable hG.aemeasurable).mpr hi
  rw [hl] at hfi
  refine ⟨hfi.comp_aemeasurable hZ,?_⟩
  rw [← integral_map hZ hF.aestronglyMeasurable,← hl,integral_map hG.aemeasurable hF.aestronglyMeasurable]

/-- Ordinary Brownian motion supplies every grid law on the same space. -/
theorem gridLaw_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) :
    GridLaw P (fun ω t => B t.toNNReal ω) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  intro m hm
  let t (i : ℕ) := ((i:ℝ)/m).toNNReal
  have ht : Monotone t := by intro i j hij; unfold t; gcongr
  let Y (i : Fin m) (ω : Ω) := B (t (i.val+1)) ω - B (t i.val) ω
  have hi : iIndepFun Y P :=
    h.hasIndepIncrements m (fun i => t i.val) (fun _ _ hij => ht hij)
  have hY (i : Fin m) : HasLaw (fun ω => √m * Y i ω) (gaussianReal 0 1) P := by
    have h0 := h.hasLaw_sub (t (i.val+1)) (t i.val)
    have he : (nnDist (t (i.val+1)).val (t i.val).val : ℝ) = 1/m := by
      rw [coe_nnDist,Real.dist_eq]
      change |(t (i.val+1) : ℝ) - (t i.val : ℝ)| = 1/m
      rw [abs_of_nonneg (sub_nonneg.mpr (show (t i.val : ℝ) ≤ (t (i.val+1) : ℝ) from ht (Nat.le_succ _)))]
      simp only [t,Real.coe_toNNReal _ (by positivity : 0 ≤ ((i.val+1:ℕ):ℝ)/m),
        Real.coe_toNNReal _ (by positivity : 0 ≤ (i.val:ℝ)/m)]
      push_cast
      ring
    have h1 := gaussianReal_const_mul h0 (√m)
    convert h1 using 2
    · simp
    · refine NNReal.eq ?_
      simp only [NNReal.coe_mul,NNReal.coe_mk,Real.sq_sqrt (Nat.cast_nonneg m),he]
      field_simp; simp
  have hZ : iIndepFun (fun i ω => √m * Y i ω) P :=
    hi.comp (fun _ z => √m*z) fun _ => measurable_const_mul _
  refine ⟨AEMeasurable.of_eval fun i => (hY i).aemeasurable, ?_⟩
  refine ((iIndepFun_iff_map_fun_eq_pi_map fun i => (hY i).aemeasurable).mp hZ).trans ?_
  congr 1
  funext i
  exact (hY i).map_eq

end OracleCount.PseudoRegular

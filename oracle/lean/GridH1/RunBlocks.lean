module

public import GridH1.RunEdges
public import GridH1.UniformCells

/-! Sum the two-end estimate once per visited dyadic cell. -/
open Set Real MeasureTheory Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle

variable {n G K N : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {w b A B lo hi lam : ℝ}

/-- One selected run per visited cell, with empty selections allowed.
The sites in different selections need not be disjoint. -/
def EdgeSelection (X : Fin n → ℝ) (P : Bins) (G : ℕ) (A B w b : ℝ)
    (S : Finset ℕ) : Prop :=
  S = ∅ ∨ ∃ l r δ : ℝ, A ≤ l ∧ r ≤ B ∧ l < r ∧ IsKnot P l ∧ IsKnot P r ∧
    OnGrid G l ∧ OnGrid G r ∧
    (∀ x ∈ Ioo l r, ∀ y ∈ Ioo l r, |histogram X P x - histogram X P y| ≤ δ) ∧
    n*δ*w ≤ b ∧ ∀ i ∈ S, let x := (i:ℝ)/G
      x ∈ Icc l r ∧ min (x-l) (r-x) ≤ w ∧ |drift X P x| ≤ b

def BlockEdges (f : ℝ → ℝ) (X : Fin n → ℝ) (G N : ℕ) (A B w b M : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ S : ℕ → Finset ℕ,
    let Z := (posKnots P).image (cellOf N)
    (∀ z ∈ Z, EdgeSelection X P G A B w b (S z)) →
    ((Z.biUnion S).card:ℝ) ≤ M

theorem RunEdges.blocks {M : ℝ} (event : RunEdges X G A B w b K)
    (cnt : ∀ P, GridFit f X G P → (((posKnots P).image (cellOf N)).card:ℝ) ≤ M) :
    BlockEdges f X G N A B w b (M*(2*K)) := by
  intro P fit S Z sel
  have card (z) (hz : z ∈ Z) : (S z).card ≤ 2*K := by
    rcases sel z hz with h|⟨l,r,δ,hl,hr,hlr,kl,kr,gl,gr,osc,cost,sites⟩
    · simp [h]
    exact event P fit.1 l r δ hl hr hlr kl kr gl gr osc cost _ sites
  have h : (Z.biUnion S).card ≤ Z.card*(2*K) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum card).trans_eq ?_)
    simp
  exact (show ((Z.biUnion S).card:ℝ) ≤ Z.card*(2*(K:ℝ)) by exact_mod_cast h).trans
    (mul_le_mul_of_nonneg_right (cnt P fit) (by positivity))

theorem block_edges_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (T : ℝ) (G N : ℕ), 2 ≤ T → (n:ℝ) = T^3 → 2*T ≤ (G:ℝ) → G ≤ n^2 →
    2 ≤ n*(lam*width N) → ∀ w b : ℝ, 0 < b →
    (iidLaw (densLaw f) n).real {X | ¬ BlockEdges f X G N A B w b
      (D/ε*√(T/width N)*(2*(edgeBudget C n G ⌈2*w*G⌉₊ (logBudget n) (2*b):ℝ)))} ≤ ε := by
  have := hf.toDens.prob
  obtain ⟨C,hC,ev⟩ := run_edges_probability hf.toDens spot hA hB
  obtain ⟨J,hJ,vis⟩ := visited_uniform hf
  refine ⟨C,2*(J+1),hC,by positivity,fun ε hε => ?_⟩
  filter_upwards [ev (ε/2) (by positivity)] with n hn T G N ht he hg up hw w b hb
  obtain ⟨V,int,nn,mean,all⟩ := vis n T ht he G hg N hw
  have hg0 : 0 < G := by exact_mod_cast (show (0:ℝ) < G by linarith)
  have ht0 : 0 < T := by linarith
  have hw0 := width_pos N
  let M := 2*(J+1)/ε*√(T/width N)
  have hm : 0 < M := by unfold M; positivity
  have bad : (iidLaw (densLaw f) n).real {X | M ≤ V X} ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ hm
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nn) int M).trans (mean.trans ?_)
    unfold M
    rw [show 2*(J+1)/ε*√(T/width N)*(ε/2) = (J+1)*√(T/width N) by field_simp]
    gcongr
    linarith
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (hn G hg0 up w b hb) bad).trans_eq (by ring)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [all] with X cnt h
  by_contra hnot
  obtain ⟨h1,h2⟩ := not_or.mp hnot
  apply h
  exact (not_not.mp h1).blocks (fun P fit => (cnt P fit).trans (not_le.mp h2).le)

end OracleCount.GridH1

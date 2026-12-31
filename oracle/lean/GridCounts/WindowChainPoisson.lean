module
public import GridCounts.WindowChainBins
public import GridCounts.WindowChainEvents
import Mathlib.Tactic

/-! # Expected number of Poisson chains starting at a fixed state

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). A state specifies
a bin and a count. Sum over all continuations, charging a chain once
for each admissible labelling. No hypothesis on transition probabilities
is needed beyond the mass lower bound in ChainBins.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

namespace ChainBins

theorem transitions {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L T M S : ℝ}, 0 < L → 0 < T → 0 ≤ M →
      ∀ {α : Type} [Fintype α] {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
        (g : ChainBins α μ n L T m S) (c β : ℝ) (s : ℕ),
        GridTransitions (poissonChainStep μ n g.left g.right g.hits (g.allowed c M β))
          g.cells s L c C M β (1/T) := by
  obtain ⟨C,hC,hp⟩ := poisson_transition_bound hm
  refine ⟨C,hC,?_⟩
  intro L T M S hL hT hM α _ μ _ n g c β s k _ a
  constructor
  · intro b hb
    have h : g.allowed c M β k a b := by
      by_contra h
      simp [poissonChainStep,h] at hb
    exact ⟨h.2.1,h.2.2.1⟩
  intro j _
  let F := Finset.univ.filter fun b => g.cells b = j+1
  let V := F.filter fun b => g.allowed c M β k a b
  have he :
      (∑ b ∈ F, poissonChainStep μ n g.left g.right g.hits (g.allowed c M β) k a b) =
        ∑ b ∈ V, (poissonSample μ n).real (g.hitEvent b) := by
    unfold V
    conv_rhs => rw [Finset.sum_filter]
    rfl
  rw [he]
  have ha := g.pos a
  by_cases hv : V.Nonempty
  · obtain ⟨b,hb⟩ := hv
    have hd (d) (h : d ∈ V) : g.allowed c M β k a d ∧ g.cells d = j+1 :=
      ⟨(Finset.mem_filter.mp h).2,(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩
    have hbj := (hd b hb).2
    have hr : m*T^2*((g.cells b:ℝ)/L) ≤ (g.rate b:ℝ) := by
      simpa only [rate,region,NNReal.coe_mul,NNReal.coe_natCast,ENNReal.coe_toNNReal_eq_toReal,
        measureReal_def] using g.mass b
    have hprob := hp (N := countIn (g.region b)) (μ := poissonSample μ n)
      (β := β) (L := L) (a := (g.cells a:ℝ)/L) (s := g.slope a)
      ⟨(measurable_countIn measurableSet_Ioc).aemeasurable,countIn_law μ n measurableSet_Ioc⟩
      hM hT (by positivity) (div_pos (Nat.cast_pos.mpr (g.pos b)) hL) hr
    exact (g.group_hits (fun d h => ⟨(hd d h).1,(hd d h).2.trans hbj.symm⟩) hb).trans
      (hprob.trans_eq (by rw [hbj]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hv,Finset.sum_empty]
    dsimp only [transitionRadius]
    positivity

/-- Given a first bin label, m' transitions give m'+1 bins. The
first label need not be realized for the continuation to be counted. -/
theorem poisson_chains {ι : Type*} {F : Filter ι} {L T : ι → ℝ}
    (hL : Tendsto L F atTop) (hT : ∀ᶠ i in F, 0 < T i)
    (hsmall : (fun i => (L i)^((4:ℝ)/5)*log (L i)) =o[F] T)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in F,
      ∀ {α : Type} [Fintype α] {μ : Measure ℝ} [IsProbabilityMeasure μ]
        {n : ℕ} {S β : ℝ} (g : ChainBins α μ n (L i) (T i) m S),
        |β| ≤ B → ∀ (a : α) (s m' : ℕ),
          ∑ v : LevelChain α s m' with chainLevel v ≤ s,
            (poissonSample μ n).real (chainEvent g.left g.right g.hits (g.allowed c M β) a v) ≤
              √(L i*S) * exp (log 16 * s - 2*m') := by
  obtain ⟨C,hC,hrow⟩ := transitions hm
  obtain ⟨c,hc,hc1,h⟩ := chain_exp_eventually hL hT hsmall hC.le M B
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [h,hT,hL.eventually_gt_atTop 0] with i hi ht hl
  intro α _ μ _ n S β g hβ a s m'
  rw [poisson_chain_mass μ n _ _ _ _ g.ordered (fun _ _ _ h => h.1)]
  exact hi hβ (by positivity) le_rfl g.pos g.bounded (poissonChainStep_nonneg _ _ _ _ _ _)
    (hrow hl ht hM g c β s) a m'

/-- The cutoff can be fixed before choosing the length and height scales.
For Lemma 2(ii), each fixed slope threshold gives a different pair of
sequences. The index after which the bound holds may depend on them. -/
theorem poisson_chains_uniform {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {L T : ℕ → ℝ}, Tendsto L atTop atTop →
      (∀ᶠ i in atTop, 0 < T i) →
      ((fun i => (L i)^((4:ℝ)/5)*log (L i)) =o[atTop] T) → ∀ᶠ i in atTop,
      ∀ {α : Type} [Fintype α] {μ : Measure ℝ} [IsProbabilityMeasure μ]
        {n : ℕ} {S β : ℝ} (g : ChainBins α μ n (L i) (T i) m S),
        |β| ≤ B → ∀ (a : α) (s m' : ℕ),
          ∑ v : LevelChain α s m' with chainLevel v ≤ s,
            (poissonSample μ n).real (chainEvent g.left g.right g.hits (g.allowed c M β) a v) ≤
              √(L i*S) * exp (log 16 * s - 2*m') := by
  -- An eventual bound for this filter holds eventually along each admissible sequence.
  let P := {u : ℕ → ℝ × ℝ // Tendsto (fun i => (u i).1) atTop atTop ∧
    (∀ᶠ i in atTop, 0 < (u i).2) ∧
    (fun i => (u i).1^((4:ℝ)/5)*log (u i).1) =o[atTop] (fun i => (u i).2)}
  let F := ⨆ u : P, map u.val atTop
  have hL : Tendsto Prod.fst F atTop :=
    tendsto_iSup.mpr fun u => tendsto_map' u.property.1
  have hT : ∀ᶠ x in F, 0 < x.2 :=
    eventually_iSup.mpr fun u => eventually_map.mpr u.property.2.1
  have hsmall : (fun x : ℝ × ℝ => x.1^((4:ℝ)/5)*log x.1) =o[F] Prod.snd :=
    .of_bound fun _ h => eventually_iSup.mpr fun u =>
      eventually_map.mpr (u.property.2.2.def h)
  obtain ⟨c,hc,hc1,h⟩ := poisson_chains hL hT hsmall hm hM B
  refine ⟨c,hc,hc1,?_⟩
  intro L T hl ht hs
  exact eventually_map.mp (eventually_iSup.mp h ⟨fun i => (L i,T i),hl,ht,hs⟩)

end ChainBins
end OracleCount.GridCone

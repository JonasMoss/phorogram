module

public import PseudoRegular.WindowVec
public import PseudoRegular.WindowIndep
import Mathlib.Tactic

/-! # The two corners of a Brownian parameter cube -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


variable {n : ℕ}

/-- Gaussian increment through the middle half of each time window. -/
def middleGap (h : IsBrownianReal W P) (a d : Fin n → ℝ) (ω : Ω) (i : Fin n) : ℝ :=
  windowMk h (a i + d i / 4) (d i / 2) ω 1

theorem middleGap_meas (h : IsBrownianReal W P) (a d : Fin n → ℝ) :
    Measurable (middleGap h a d) :=
  Measurable.of_eval fun _ => (ContinuousMap.measurable_eval _).comp (windowMk_meas h _ _)

theorem middleGap_ae (h : IsBrownianReal W P) (a d : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ i, middleGap h a d ω i =
      W (a i + 3*d i/4).toNNReal ω - W (a i+d i/4).toNNReal ω := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [windowMk_ae h (a i+d i/4) (d i/2)] with ω hw
  rw [middleGap,hw]
  simp only [show (1 : unitInterval).val = 1 by rfl,mul_one]
  rw [show a i + d i/4 + d i/2 = a i + 3*d i/4 by ring]

private theorem three_families {ι : Type*} [Fintype ι]
    {f : (ι ⊕ ι) ⊕ ι → Ω → C(unitInterval, ℝ)}
    (hi : iIndepFun f P) (hm : ∀ i, Measurable (f i)) :
    let H := fun ω i => f (.inl (.inl i)) ω
    let L := fun ω i => f (.inl (.inr i)) ω
    P.map (fun ω => ((H ω,L ω), fun i => f (.inr i) ω 1)) =
      ((P.map H).prod (P.map L)).prod (Measure.pi fun i => P.map (fun ω => f (.inr i) ω 1)) := by
  have := hi.isProbabilityMeasure
  intro H L
  have hH : Measurable H := Measurable.of_eval fun _ => hm _
  have hL : Measurable L := Measurable.of_eval fun _ => hm _
  let G := fun (i : ι) (ω : Ω) => f (.inr i) ω 1
  have hG (i : ι) : Measurable (G i) := (ContinuousMap.measurable_eval _).comp (hm _)
  have hr : iIndepFun G P := (hi.precomp (Sum.inr_injective)).comp
    (fun _ x => x 1) (fun _ => ContinuousMap.measurable_eval _)
  have hl : IndepFun H L P :=
    indep_of_sum (f := fun i => f (.inl i)) (hi.precomp Sum.inl_injective) (fun i => hm (.inl i))
  have hhl : IndepFun (fun ω => (H ω, L ω)) (fun ω i => G i ω) P := by
    let pair := fun (x : ι ⊕ ι → C(unitInterval, ℝ)) =>
      ((fun i => x (.inl i)), (fun i => x (.inr i)))
    let gap := fun (x : ι → C(unitInterval, ℝ)) i => x i 1
    have hp : Measurable pair :=
      (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
        (Measurable.of_eval fun _ => measurable_pi_apply _)
    have hg : Measurable gap :=
      Measurable.of_eval fun _ => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
    exact (indep_of_sum hi hm).comp hp hg
  refine (hhl.map_prod_eq_prod_map_map (hH.prodMk hL).aemeasurable
    (Measurable.of_eval hG).aemeasurable).trans ?_
  rw [hl.map_prod_eq_prod_map_map hH.aemeasurable hL.aemeasurable,
    hr.map_fun_eq_pi_map (fun i => (hG i).aemeasurable)]


private theorem subwindows {a d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hs : ∀ i j, i < j → a i + d i < a j) :
    let b : (Fin n ⊕ Fin n) ⊕ Fin n → ℝ :=
      Sum.elim (Sum.elim (fun i => a i+3*d i/4) a) (fun i => a i+d i/4)
    let e : (Fin n ⊕ Fin n) ⊕ Fin n → ℝ :=
      Sum.elim (Sum.elim (fun i => d i/4) (fun i => d i/4)) (fun i => d i/2)
    ∀ i j, i ≠ j → b i + e i ≤ b j ∨ b j + e j ≤ b i := by
  intro b e
  let idx : (Fin n ⊕ Fin n) ⊕ Fin n → Fin n := Sum.elim (Sum.elim id id) id
  have bound (i) : a (idx i) ≤ b i ∧ b i + e i ≤ a (idx i) + d (idx i) := by
    rcases i with (i|i)|i <;> simp only [idx,b,e,Sum.elim_inl,Sum.elim_inr,id] <;>
      constructor <;> linarith [hd i]
  intro i j h
  rcases lt_trichotomy (idx i) (idx j) with hlt|heq|hgt
  · exact Or.inl ((bound i).2.trans ((hs _ _ hlt).le.trans (bound j).1))
  · rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> simp [idx] at heq <;> subst j
    all_goals try exact False.elim (h rfl)
    all_goals
      simp only [b,e,Sum.elim_inl,Sum.elim_inr]
      first | left; linarith [hd i] | right; linarith [hd i]
  · exact Or.inr ((bound j).2.trans ((hs _ _ hgt).le.trans (bound i).1))

/-- The two opposite quarter windows and the intervening gap have product law. -/
theorem window_corners (h : IsBrownianReal W P) {a d : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hd : ∀ i, 0 < d i) (hs : ∀ i j, i < j → a i + d i < a j) :
    let L := windowVec h a (fun i => d i / 4)
    let H := windowVec h (fun i => a i + 3*d i/4) (fun i => d i/4)
    P.map (fun ω => ((H ω,L ω),middleGap h a d ω)) =
      ((P.map H).prod (P.map L)).prod (Measure.pi fun i => gaussianReal 0 (d i / 2).toNNReal) := by
  intro L H
  let b : (Fin n ⊕ Fin n) ⊕ Fin n → ℝ :=
    Sum.elim (Sum.elim (fun i => a i+3*d i/4) a) (fun i => a i+d i/4)
  let e : (Fin n ⊕ Fin n) ⊕ Fin n → ℝ :=
    Sum.elim (Sum.elim (fun i => d i/4) (fun i => d i/4)) (fun i => d i/2)
  have he : ∀ i, 0 ≤ e i := by
    rintro ((i|i)|i) <;> simp [e] <;> linarith [hd i]
  have hi := windowMk_indep h (a := b) he (subwindows hd hs)
  refine (three_families hi (fun i => windowMk_meas h (b i) (e i))).trans ?_
  congr 2
  funext i
  exact window_endpoint h (a := a i + d i/4) (d := d i/2)
    (by linarith [ha i,hd i]) (by linarith [hd i])

end OracleCount.PseudoRegular

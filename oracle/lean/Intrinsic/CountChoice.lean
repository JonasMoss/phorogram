module

public import Intrinsic.CellSample
public import Intrinsic.CompactLimits
import Mathlib.Tactic

/-! The scale is selected from empirical counts alone. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic
open GeneralPilot SharpCount Layout

variable {n : ℕ} {f : ℝ → ℝ}

abbrev Counts (n : ℕ) := Fin (cells n) → ℝ

def tally (x : Sample n) : Counts n := fun a => ∑ i, if x i = a then 1 else 0

def counts (X : Fin n → ℝ) : Counts n := fun a =>
  n * sampleMass X (cut (cells n) a.val) (cut (cells n) (a.val+1))

def fineBins (n : ℕ) : Bins :=
  Finset.univ.image fun a : Fin (cells n) => (cut (cells n) a.val,cut (cells n) (a.val+1))

theorem counts_reads (n : ℕ) : Reads (fineBins n) (counts (n := n)) := by
  intro X Y he
  funext a
  exact congrArg ((n:ℝ) * ·) (congrFun he ⟨_,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩)

theorem counts_box {X : Fin n → ℝ} {x : Sample n} (hx : X ∈ box x) : counts X = tally x := by
  funext a
  unfold counts sampleMass tally
  by_cases hn : n = 0
  · subst n; simp
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm := hx i (mem_univ _)
  have he : X i ∈ interval a ↔ x i = a := by
    constructor
    · intro ha
      have hu (b c : Fin (cells n)) (hb : X i ∈ interval b) (hc : X i ∈ interval c) : c ≤ b := by
        by_contra! h
        exact (not_lt.mpr (((cut_inc (cells_pos n)).monotone h).trans hc.1)) hb.2
      exact le_antisymm (hu _ _ ha hm) (hu _ _ hm ha)
    · intro h; rwa [← h]
  simp only [interval,mem_Ico] at he
  simp only [he]

theorem tally_sum (x : Sample n) (u : Fin (cells n) → ℝ) :
    ∑ a, tally x a * u a = ∑ i, u (x i) := by
  simp only [tally,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

def countScore (c : Counts n) (j : Scale n) :=
  let G := layout j
  2*G.k/(n:ℝ) - (1 / ((n:ℝ)*(n-1))) *
    ∑ a, c a * ((∑ b, c b * G.kernel a b) - G.kernel a a)

theorem countScore_eq (x : Sample n) (j : Scale n) :
    countScore (tally x) j = (layout j).score x := by
  unfold countScore score CellLaw.ordered
  dsimp only
  simp_rw [tally_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (k : Fin n) : CellLaw.pair (layout j).kernel i k x =
      (layout j).kernel (x i) (x k) - if i = k then (layout j).kernel (x i) (x i) else 0 := by
    by_cases h : i = k <;> simp [CellLaw.pair,h]
  simp_rw [he,Finset.sum_sub_distrib]
  simp

/-- Ties are resolved as a function of the count vector. -/
theorem count_winner (n : ℕ) : ∃ s : Counts n → Scale n, Wins (fun x => s (tally x)) := by
  choose s _ hs using fun c : Counts n => Finset.exists_min_image
    (Finset.univ : Finset (Scale n)) (countScore c) ⟨⟨0,level_pos n⟩,Finset.mem_univ _⟩
  refine ⟨s,fun x j => ?_⟩
  simpa only [countScore_eq] using hs (tally x) j (Finset.mem_univ _)

def select (n : ℕ) := (count_winner n).choose

def rule : Cuts.Selector := fun n X => select n (counts X)

theorem rule_reads (n : ℕ) : Reads (fineBins n) (rule n) :=
  fun X Y he => congrArg (select n) (counts_reads n X Y he)

def discrete (n : ℕ) (x : Sample n) := select n (tally x)

theorem wins (n : ℕ) : Wins (discrete n) := (count_winner n).choose_spec

theorem rule_ae (h : H1Density f) (n : ℕ) :
    rule n =ᵐ[sampleLaw f n] chosen discrete n := by
  filter_upwards [box_ae h n] with X hx
  obtain ⟨x,hx⟩ := hx
  simp only [rule,chosen,discrete,counts_box hx,indices_eq hx]

theorem few_rule (h : H1Density f) : Cuts.Few f rule := by
  intro c hc
  refine WHP.of_bad fun δ hd => ?_
  filter_upwards [(few_chosen discrete wins h c hc δ hd)] with n hn
  obtain ⟨E,hE,hp,he⟩ := hn
  have := sampleLaw_prob h n
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans hp
  filter_upwards [rule_ae h n] with X hx
  intro hb hX
  exact hb (by rw [hx]; exact he X hX)

theorem repair_count_rule (h : H1Density f) (hr : Cuts.Rounded f) :
    Repairs f (Cuts.mandatoryMenu rule) :=
  hr.repairs h (few_rule h)

/-- Root mean square noise of the selected subblock histogram, written
as a function of the count table so it is defined even off support. -/
def fluctuation (h : H1Density f) (c : Counts n) : ℝ :=
  let i := select n c
  let P := (compactLaw h).law n
  let Z := CellLaw.cell (label (pin i))
  √(dim i / (n:ℝ)^2 * ∑ b, ((∑ a, c a * Z a b) - n * P.avg (fun a => Z a b))^2)

theorem fluctuation_sq (h : H1Density f) (x : Sample n) :
    fluctuation h (tally x)^2 =
      ((compactLaw h).law n).noise (label (pin (discrete n x))) (dim (discrete n x)) x := by
  unfold fluctuation CellLaw.noise discrete
  dsimp only
  simp_rw [tally_sum]
  rw [Real.sq_sqrt (by unfold dim; positivity)]
  simp only [CellLaw.residual,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem count_integral (h : H1Density f) (F : Counts n → ℝ) :
    (∫ X, F (counts X) ∂sampleLaw f n) = ((compactLaw h).law n).expect (fun x => F (tally x)) := by
  rw [← (integral_indices h (fun x => F (tally x))).2]
  refine integral_congr_ae ?_
  filter_upwards [box_ae h n] with X hx
  obtain ⟨x,hx⟩ := hx
  rw [counts_box hx,indices_eq hx]

theorem count_noise (h : H1Density f) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, fluctuation h (counts X)^2 ∂sampleLaw f n) atTop (𝓝 0) := by
  refine (noise_limit (compactLaw h) discrete wins).congr fun n => ?_
  rw [count_integral h (fun c => fluctuation h c ^ 2)]
  simp_rw [fluctuation_sq]

theorem count_angle (h : H1Density f) :
    Tendsto (fun n : ℕ => ∫ X, angle (rule n X)^2 ∂sampleLaw f n) atTop (𝓝 0) := by
  refine (chosen_limits discrete wins h).2.congr fun n => ?_
  refine integral_congr_ae ?_
  filter_upwards [rule_ae h n] with X hx
  rw [hx]

theorem count_bias (h : H1Density f) :
    ∃ A B : ∀ n, Scale n → ℕ → ℝ,
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (layout (rule n X)).lineLoss (ext f) (A n (rule n X)) (B n (rule n X))
          ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨A,B,_,ht⟩ := affine_limit (compactLaw h) discrete wins
  refine ⟨A,B,ht.congr fun n => ?_⟩
  exact congrArg ((n:ℝ)^(2/3:ℝ) * ·) (count_integral h (n := n) (fun c =>
    (layout (select n c)).lineLoss (ext f) (A n (select n c)) (B n (select n c)))).symm

end OracleCount.Intrinsic.Dyadic

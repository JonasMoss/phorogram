module

public import PseudoRegular.MenuEndpoints
public import PseudoRegular.MenuSeparation
public import PseudoRegular.MenuStein
public import PseudoRegular.MenuTrace
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
local notation "P" => (gaussLaw.prod gaussLaw)

variable {n : ℕ}

def gridGains (w q : Fin n → ℕ) (ω : Ω) (i : Fin n) := countGain ω.1 (w i) (q i)
def normalGains (D : ℝ) (ω : Ω) (i : Fin n) := √D * ω.2 i
def angleWeights (w q : Fin n → ℕ) (D β θ : ℝ) (ω : Ω) :=
  menuWeight β (menuAngle (gridGains w q) (normalGains D) θ ω)

def menuTrace (q : Fin n → ℕ) (i j : Fin n) : ℝ :=
  if i = j then (q i:ℝ) else countOverlap (q (min i j)) (q (max i j))

def MenuNormalIBP : Prop :=
  ∀ (n : ℕ) (w q : Fin n → ℕ) (D β θ : ℝ), 0 < n → 0 < D → 0 < β →
    let p := angleWeights w q D β θ
    menuAverage P p (normalGains D) = β*sin θ*D*(∫ ω, 1 - ∑ i, p ω i^2 ∂P)

def MenuCountIBP : Prop :=
  ∀ (n m : ℕ) (w q : Fin n → ℕ) (D β θ : ℝ), 0 < n → 0 < D → 0 < β →
    θ ∈ Ioo 0 (π/2) → StrictMono q →
    (∀ i, 0 < q i ∧ 0 < w i ∧ q i*w i = m) →
    let p := angleWeights w q D β θ
    let M := menuAverage P p (gridGains w q)
    let A := ∫ ω, ∑ i, p ω i*(q i:ℝ) ∂P
    let T := ∫ ω, ∑ i, p ω i*∑ j, p ω j*menuTrace q i j ∂P
    ∃ R B : ℝ, M = 2*(β*cos θ)*(R-B) ∧ R = A-M ∧ 0 ≤ B ∧ B ≤ R ∧
      B ≤ T + 8*(β*cos θ)*R


theorem menuIBP_of_coordinates (hN : MenuNormalIBP) (hC : MenuCountIBP) : MenuIBP := by
  intro n m Q q w D hn _ hd hs hq hg β hb
  let X := gridGains w q
  let Y : Ω → Fin n → ℝ := normalGains D
  have hx (i) : Measurable fun ω => X ω i := by unfold X gridGains countGain; fun_prop
  have hy (i) : Measurable fun ω => Y ω i := by unfold Y normalGains; fun_prop
  have hder := menuMean_deriv (μ := P) hn hb hx hy
    (fun i => (countGain_integrable (w i) (q i)).comp_fst _)
    (fun i => (menu_coordinate_integrable D i).comp_snd _)
  obtain ⟨Z,hZ,hz,he⟩ := menu_count_endpoint hn hb w q
  refine ⟨menuMean P β X Y,Z,hZ,hz,?_,?_,?_,?_⟩
  · have e : menuAngle X Y 0 = fun ω i => countGain ω.1 (w i) (q i) := by
      ext; simp [menuAngle,X,gridGains]
    rw [menuMean,e]
    rw [integral_fun_fst (fun g => menuSoft β (fun i => countGain g (w i) (q i))),
      probReal_univ,one_smul]
    exact he
  · intro U hu hu'
    have e : menuAngle X Y (π/2) = fun ω i => √D * ω.2 i := by
      ext; simp [menuAngle,Y,normalGains]
    rw [menuMean,e]
    rw [integral_fun_snd (fun g : ℕ → ℝ => menuSoft β (fun i : Fin n => √D * g i)),probReal_univ,one_smul]
    exact menu_normal_endpoint hn hb D U hu hu'
  · exact (continuous_iff_continuousAt.mpr fun θ => (hder θ).continuousAt).continuousOn
  intro θ hθ
  let p := angleWeights w q D β θ
  have hp (ω : Ω) (i) : 0 ≤ p ω i := (menuWeight_pos _ _ _).le
  have hm (i) : Measurable fun ω => p ω i := by
    unfold p angleWeights menuWeight menuAngle gridGains normalGains countGain
    fun_prop
  have hu (ω : Ω) : ∑ i, p ω i = 1 := menuWeight_sum hn _ _
  have ht (i j) : menuTrace q i j = menuTrace q j i := by
    by_cases e : i = j
    · rw [e]
    simp only [menuTrace,e,Ne.symm e,ite_false,min_comm i j,max_comm i j]
  have hsep := menu_separation_integral (μ := P) p (fun i => (q i:ℝ)) (menuTrace q)
    hm hp hu ht (fun i => by simp [menuTrace]) (D := D) (fun i j h => by
      simpa [menuTrace,h.ne,min_eq_left h.le,max_eq_right h.le] using hg i j h)
  obtain ⟨R,B,h1,h2,h3,h4,h5⟩ := hC n m w q D β θ hn hd hb hθ hs
    (fun i => ⟨(hq i).1,(hq i).2.2⟩)
  refine ⟨menuAverage P p X,R,B,_,_,_,?_,h1,h2,?_,h3,h4,h5,hsep⟩
  · rw [← hN n w q D β θ hn hd hb]
    exact hder θ
  · have hi : Integrable (fun ω => ∑ i, p ω i * (q i:ℝ)) P := by
      refine integrable_finsetSum _ fun i _ => (integrable_const _).bdd_mul (c := 1)
        (hm i).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (hp ω i)]
      exact menuWeight_le_one _ _ _
    refine (integral_mono hi (integrable_const (Q:ℝ)) ?_).trans_eq (by simp)
    intro ω
    calc
      _ ≤ ∑ i, p ω i*(Q:ℝ) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast (hq i).2.1) (hp ω i)
      _ = _ := by rw [← Finset.sum_mul,hu,one_mul]

end OracleCount.PseudoRegular

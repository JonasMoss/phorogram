module

public import PseudoRegular.Perturb
public import PseudoRegular.FixedFamily
import Mathlib.Tactic

/-! Perturbation of centered squares summed over one histogram. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

theorem centeredBin_draw {f : ℝ → ℝ} {n : ℕ} (h : H1Density f) (hn : 0 < n)
    (X : Fin n → ℝ) {e : ℝ × ℝ} (hl : 0 ≤ e.1) (hw : e.1 < e.2) (hr : e.2 ≤ 1) :
    centeredBin (densLaw f) n (draw n X) e.1 e.2 = scale n * sampleGap f X e := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  have h1 := sampleGap_centered h hn X (e := e) hl hw hr
  dsimp only at h1
  rw [(squareCount_mean measurableSet_Ico _ _).2] at h1
  rw [centeredBin,sub_div]
  exact h1.symm

theorem transfer_sum {ι : Type} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (w : Batch) {l r L R : ι → ℝ} {T B M ε η v b : ℝ}
    (_ht : 0 < T) (hb : 0 < b) (he : 0 < η) (he' : η ≤ 1) (hv : 0 < v) (hm : 0 < M)
    (hn : (Fintype.card ι:ℝ) ≤ B*T)
    (hord : ∀ i, L i ≤ l i ∧ l i ≤ R i ∧ R i ≤ r i)
    (hwidth : ∀ i, b ≤ n*(r i-l i) ∧ 0 < n*(R i-L i) ∧ |n*(R i-L i)-n*(r i-l i)| ≤ η*b)
    (hmass : ∀ i, n*μ.real (Ico (L i) (R i)) ≤ M*(n*(R i-L i)) ∧
      n*μ.real (Ico (L i) (l i)) ≤ v ∧ n*μ.real (Ico (R i) (r i)) ≤ v)
    (hfixed : |∑ i, centeredBin μ n w (L i) (R i)| ≤ ε*T)
    (hleft : ∑ i, residual μ n w (L i) (l i) ^ 2 ≤ 16*v*((24*B+2)*T))
    (hright : ∑ i, residual μ n w (R i) (r i) ^ 2 ≤ 16*v*((24*B+2)*T)) :
    |∑ i, centeredBin μ n w (l i) (r i)| ≤
      (ε + 3*η*(ε+2*M*B) + ((1+1/η)*64*(24*B+2)+B)*(v/b))*T := by
  let Y (i) := centeredBin μ n w (L i) (R i)
  let X (i) := centeredBin μ n w (l i) (r i)
  let Z (i) := residual μ n w (L i) (l i)^2 + residual μ n w (R i) (r i)^2
  have hi (i) : |X i - Y i| ≤ 3*η*(Y i + 2*M) + ((1+1/η)*2*Z i + v)/b := by
    obtain ⟨hl,hc,hr⟩ := hord i
    obtain ⟨hb',hd,hw⟩ := hwidth i
    obtain ⟨hm',hvL,hvR⟩ := hmass i
    refine (bin_change w hl hc hr hb hb' hd he he' hw hvL hvR).trans
      (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
    unfold Y centeredBin
    rw [add_div,sub_div]
    linarith only [(div_le_iff₀ hd).mpr hm']
  have hdiff : |∑ i, X i - ∑ i, Y i| ≤
      3*η*((ε+2*M*B)*T) + ((1+1/η)*64*(24*B+2)+B)*(v/b)*T := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hi i)).trans ?_)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      change |∑ i, Y i| ≤ _ at hfixed
      linarith only [(abs_le.mp hfixed).2,mul_le_mul_of_nonneg_right hn hm.le]
    · have hz : ∑ i, Z i ≤ 32*v*((24*B+2)*T) := by
        unfold Z
        rw [Finset.sum_add_distrib]
        linarith only [hleft,hright]
      rw [div_le_iff₀ hb]
      have hz' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (1+1/η)*2)
      have hn' := mul_le_mul_of_nonneg_right hn hv.le
      rw [mul_assoc _ T b, mul_left_comm _ T b,
        mul_assoc _ (v/b) b,div_mul_cancel₀ _ hb.ne']
      linarith only [hz',hn']
  change |∑ i, X i| ≤ _
  change |∑ i, Y i| ≤ _ at hfixed
  linarith only [abs_sub_abs_le_abs_sub (∑ i, X i) (∑ i, Y i),hdiff,hfixed]

end OracleCount.PseudoRegular

module

public import HaarRisk.KnotIdentity
public import HaarRisk.KnotOptimize
import Mathlib.Tactic

/-! # How much width cost must remain?

See oracle/notes/knot-stein.md, equations (3)–(6). -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory
variable {ι : Type} [DecidableEq ι] [Fintype ι] (M : Menu ι)

private theorem reserve_eq (z : ι → ℝ) (S : Finset ι) (hz : ∀ i, i ∈ S ↔ M.deficit z i = 0)
    (base target b : ℝ) :
    base + ∑ i, M.credit i z - target - b^2*(M.fixed base S - target) + 8*b^3*S.card =
      (1-b^2)*(M.avg base z - target) + ∑ i, M.reserve b i z := by
  have h (i : ι) : M.credit i z =
      (1-b^2)*((1-M.μ i^2)*Real.exp (-(M.deficit z i))) + M.reserve b i z +
        (if i ∈ S then b^2*(1-M.μ i^2) - 8*b^3 else 0) := by
    simp only [hz, credit, reserve]
    split_ifs with hi
    · rw [hi, neg_zero, Real.exp_zero]; ring
    · ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  unfold fixed avg
  ring

/-- Inequality (4), using b = √a. Count is the number of selected splits. -/
theorem retained {base target : ℝ} (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z))
    (h : ∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets → target ≤ M.fixed base (A.biUnion id))
    (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1/16) :
    b^2 * ((∫ z, M.fixed base (pick z) ∂law ι) - target) -
      8*b^3*(∫ z, ((pick z).card : ℝ) ∂law ι) ≤
      (∫ z, M.loss base z (pick z) ∂law ι) - target := by
  have hc := (integrable_const (μ := law ι) base).fun_add
    (integrable_finsetSum Finset.univ fun i _ => M.credit_int i)
  have ht := integrable_const (μ := law ι) target
  have hf := M.fixed_int base pick hp
  have hn := M.count_int pick hp
  have hr := integrable_finsetSum Finset.univ fun i _ => M.reserve_int b i
  have ha : Integrable (fun z => (1-b^2)*(M.avg base z - target)) (law ι) := ((M.avg_int base).sub ht).const_mul (1-b^2)
  have he : (∫ z, base + ∑ i, M.credit i z - target -
      b^2*(M.fixed base (pick z) - target) + 8*b^3*(pick z).card ∂law ι) =
      ∫ z, (1-b^2)*(M.avg base z - target) + ∑ i, M.reserve b i z ∂law ι := by
    apply integral_congr_ae
    filter_upwards [M.ae_mem pick hp] with z hz
    exact M.reserve_eq z _ hz base target b
  have hd : Integrable (fun z => base + ∑ i, M.credit i z - target) (law ι) := hc.sub ht
  have hec : Integrable (fun z => b^2*(M.fixed base (pick z)-target)) (law ι) :=
    (hf.sub ht).const_mul _
  have hde : Integrable (fun z => base + ∑ i, M.credit i z - target -
      b^2*(M.fixed base (pick z)-target)) (law ι) := hd.sub hec
  rw [integral_add hde (hn.const_mul _),
    integral_sub hd hec, integral_sub hc ht,
    integral_const_mul, integral_sub hf ht, integral_const_mul, integral_add ha hr,
    integral_finsetSum _ (fun i _ => M.reserve_int b i),
    integral_const, probReal_univ, one_smul] at he
  have hrs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => M.reserve_nonneg b hb hb' i)
  have has : 0 ≤ ∫ z, (1-b^2)*(M.avg base z - target) ∂law ι :=
    integral_nonneg fun z => mul_nonneg (by nlinarith) (sub_nonneg.mpr (M.avg_lower h z))
  rw [M.loss_credit base pick hp]
  linarith only [he, hrs, has]

theorem cubic {base target L : ℝ} (pick : (ι → ℝ) → Finset ι)
    (hp : ∀ z, M.Wins z (pick z))
    (h : ∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets → target ≤ M.fixed base (A.biUnion id))
    (hn : ∀ S ∈ M.sets, (S.card : ℝ) ≤ M.fixed base S) (hL : 0 < L) (ht : target ≤ L) :
    let w := ((∫ z, M.fixed base (pick z) ∂law ι) - target) / L
    w * min w 1 ^ 2 / 4096 ≤ (∫ z, M.loss base z (pick z) ∂law ι) / L - target / L := by
  have hf := M.fixed_int base pick hp
  have hs (z : ι → ℝ) : target ≤ M.fixed base (pick z) := by
    simpa using h {pick z} (Finset.singleton_nonempty _)
      (Finset.singleton_subset_iff.mpr (hp z).1)
  have hu := integral_mono (integrable_const target) hf hs
  rw [integral_const, probReal_univ, one_smul] at hu
  exact optimize hL ht hu (integral_mono (M.count_int pick hp) hf fun z => hn _ (hp z).1)
    (M.oracle pick hp h) (M.retained pick hp h)

end OracleCount.Knot.Menu

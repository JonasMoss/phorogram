module
public import GridCounts.VisitTube
public import GridCounts.VisitRareBound
import Mathlib.Tactic

/-! # A fourth-moment bound for visits by any curve in one block

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The random
factor works for every contact set and every energy simultaneously.
The law linearLaw is used here to sample uniform times via its CDF.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def BlockVisits (w : Batch) (d k m : ℕ) (U : ℝ) : Prop :=
  ∀ (P : Finset ℝ) (v : ℝ → ℝ) (E : ℝ), HasEnergyOn v 0 1 E →
    (∀ y ∈ P, y ∈ Ioc (left d k) (right d k)) → (∀ y ∈ P, VisitContact w v y) →
      ((P.image (cellOf (d+m))).card:ℝ) ≤ (1+E)*U*√((2:ℝ)^m)

theorem visit_block :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d k m : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 →
      1 ≤ d → k < 2^d → 1 ≤ (n:ℝ)*width (d+m) →
      ∃ U : (Fin n → ℝ) → ℝ, Measurable U ∧ (∀ X, 0 ≤ U X) ∧
        Integrable (fun X => U X ^ 4) (iidLaw linearLaw n) ∧
        (∫ X, U X ^ 4 ∂iidLaw linearLaw n) ≤ A ∧
        ∀ᵐ X ∂iidLaw linearLaw n, BlockVisits (sampleTimes n X) d k m (U X) := by
  obtain ⟨A,hA,hq⟩ := visit_tubes
  obtain ⟨D,hD,hr⟩ := local_visits_of_quiet
  refine ⟨40000^4*(A+D),by positivity,?_⟩
  intro n d k m T ht hn hd hk hm
  have hn' : 0 < n := Nat.cast_pos.mp (by rw [hn]; positivity : 0 < (n:ℝ))
  obtain ⟨U,hUm,hU,hUi,hUb,hUa⟩ := hq n d k m hn' hd hk hm
  obtain ⟨Z,hZm,hZ,hZi,hZb,hZa⟩ := hr n d m k T ht hn hd hk hm
  let V := fun X => 40000 * max (U X) (Z X)
  have hVm : Measurable V := measurable_const.mul (hUm.max hZm)
  have hV (X) : 0 ≤ V X := mul_nonneg (by norm_num) ((hU X).trans (le_max_left _ _))
  have hb (X) : V X ^ 4 ≤ 40000^4*(U X^4 + Z X^4) := by
    unfold V
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rcases le_total (U X) (Z X) with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have hi := (hUi.add hZi).const_mul ((40000:ℝ)^4)
  have hVi := hi.mono' (hVm.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hb x)
  refine ⟨V,hVm,hV,hVi,?_,?_⟩
  · refine (integral_mono hVi hi hb).trans ?_
    simp only [Pi.add_apply,integral_const_mul,integral_add hUi hZi]
    exact mul_le_mul_of_nonneg_left (add_le_add hUb hZb) (by positivity)
  filter_upwards [hUa,hZa,sampleTimes_injective n] with X hK hrare hinj
  intro P v E hv hp hhit
  have hE := hv.nonneg
  have hux := hU X
  let B := 900*(1+2*E)*U X
  have hB : 0 ≤ B := by unfold B; positivity
  refine (hrare P hp B hB ?_).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  · intro j hj
    have hj' : 1 ≤ (n:ℝ)*width (d+j) :=
      hm.trans (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) (by positivity))
    refine visit_quiet hinj ht hn hk hj' hux (fun t ht => hK t (ht.trans hj)) hv _ ?_
    intro i hi
    obtain ⟨hi,hq⟩ := Finset.mem_filter.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    have hpy := hp y hy
    have hy₀ := (left_nonneg _ _).trans_lt hpy.1
    refine ⟨mem_descendants.mpr ?_,hq,y,cellOf_mem hy₀,hhit y hy⟩
    rw [cellOf_div (by omega) hy₀,Nat.add_sub_cancel,cellOf_eq hpy]
  · let M := max (U X) (Z X)
    have h1 : U X ≤ M := le_max_left _ _
    have h2 : Z X ≤ M := le_max_right _ _
    change 20*(Z X + 900*(1+2*E)*U X) ≤ (1+E)*(40000*M)
    nlinarith [mul_le_mul_of_nonneg_left h1 hE,mul_nonneg hE (hux.trans h1)]

end OracleCount.GridCone

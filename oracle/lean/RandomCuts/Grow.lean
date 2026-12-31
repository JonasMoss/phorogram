import RandomCuts.Rules
import RandomCuts.Chance

/-! # When the mean cost grows without bound

Stopping early at a price t cuts a bin in pure noise with the chance P(Z² > t). If that is at least
1/2, every level of cuts adds the same amount to the mean noise. Pruning by price keeps a tree whose
noise is at least half its score, and the mean score is unbounded below the price t₂. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
open PricedTree (Field noise child meanGain)
variable {l t κ : ℝ} {d : ℕ}

theorem four {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D) [SFinite α] [SFinite β] [SFinite γ]
    [SFinite δ] : MeasurePreserving (fun x : (A × B) × C × D => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have h1 := measurePreserving_prodAssoc α β (γ.prod δ)
  have h2 := (MeasurePreserving.id α).prod ((measurePreserving_prodAssoc β γ δ).symm MeasurableEquiv.prodAssoc)
  have h3 := (MeasurePreserving.id α).prod
    ((Measure.measurePreserving_swap (μ := β) (ν := γ)).prod (MeasurePreserving.id δ))
  have h4 := (MeasurePreserving.id α).prod (measurePreserving_prodAssoc γ β δ)
  have h5 := (measurePreserving_prodAssoc α γ (β.prod δ)).symm MeasurableEquiv.prodAssoc
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- The first cut and its noise, and the data below one child, are independent. -/
theorem fork (b : Bool) : MeasurePreserving
    (fun q : Tree ℝ × Field => ((q.1 [], q.2 []), (below b q.1, child b q.2))) base ((uniform.prod nor).prod base) := by
  have h1 : MeasurePreserving (fun q : Tree ℝ × Field => ((q.1 [], below b q.1), (q.2 [], child b q.2))) base
      ((uniform.prod cuts).prod (nor.prod noise)) := (side uniform b).prod (side (gaussianReal 0 1) b)
  have h2 : MeasurePreserving (fun x : (ℝ × Tree ℝ) × ℝ × Field => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((uniform.prod cuts).prod (nor.prod noise)) ((uniform.prod nor).prod (cuts.prod noise)) :=
    four uniform cuts nor noise
  exact h2.comp h1

theorem fork_lintegral (b : Bool) {F : (ℝ × ℝ) × Tree ℝ × Field → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F ((q.1 [], q.2 []), (below b q.1, child b q.2)) ∂base =
      ∫⁻ x, ∫⁻ q, F (x, q) ∂base ∂uniform.prod nor := by
  rw [← lintegral_prod _ hF.aemeasurable]
  exact (fork b).lintegral_comp hF

theorem half_nonneg (l p : ℝ) : 0 ≤ half l p := by unfold half; positivity

/-- The first bin is cut. -/
def Cut (t l : ℝ) (x : ℝ × ℝ) : Prop := t < (x.2 - half l x.1)^2

theorem half_meas : Measurable fun x : ℝ × ℝ => half x.1 x.2 := by unfold half; fun_prop

theorem cut_meas (t l : ℝ) : MeasurableSet {x | Cut t l x} :=
  measurableSet_lt measurable_const
    ((measurable_snd.sub (half_meas.comp (measurable_const.prodMk measurable_fst))).pow_const 2)

open Classical in
/-- The sum of κ + Z² over the cuts when stopping early. -/
def weight (κ t : ℝ) : ℕ → Tree ℝ → ℝ → Field → ℝ≥0∞
  | 0, _, _, _ => 0
  | d+1, V, l, Z => if Cut t l (V [], Z []) then ENNReal.ofReal (κ + Z []^2) +
      weight κ t d (below false V) (l*V []) (child false Z) + weight κ t d (below true V) (l*(1-V [])) (child true Z)
      else 0

theorem cut_meas' (t : ℝ) {Ω : Type*} [MeasurableSpace Ω] {f p z : Ω → ℝ} (hf : Measurable f)
    (hp : Measurable p) (hz : Measurable z) : MeasurableSet {o | Cut t (f o) (p o, z o)} :=
  measurableSet_lt measurable_const ((hz.sub (half_meas.comp (hf.prodMk hp))).pow_const 2)

theorem weight_meas (κ t : ℝ) (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {V : Ω → Tree ℝ} {f : Ω → ℝ} {Z : Ω → Field}, Measurable V → Measurable f → Measurable Z →
    Measurable fun o => weight κ t d (V o) (f o) (Z o) := by
  induction d with
  | zero => intro V f Z _ hf _; exact measurable_const
  | succ d ih =>
    intro V f Z hV hf hZ
    have hr : Measurable fun o => V o [] := (measurable_pi_apply []).comp hV
    have hz : Measurable fun o => Z o [] := (measurable_pi_apply []).comp hZ
    refine Measurable.ite (cut_meas' t hf hr hz) ?_ measurable_const
    exact (((hz.pow_const 2).const_add κ).ennreal_ofReal.add
      (ih ((below_meas _).comp hV) (hf.mul hr) ((PricedTree.child_meas _).comp hZ))).add
      (ih ((below_meas _).comp hV) (hf.mul (hr.const_sub 1)) ((PricedTree.child_meas _).comp hZ))

/-- The mean of the sum. -/
def meanWeight (κ t : ℝ) (d : ℕ) (l : ℝ) : ℝ≥0∞ := ∫⁻ q, weight κ t d q.1 l q.2 ∂base

theorem meanWeight_meas (κ t : ℝ) (d : ℕ) : Measurable (meanWeight κ t d) := by
  have : Measurable fun x : ℝ × Tree ℝ × Field => weight κ t d x.2.1 x.1 x.2.2 :=
    weight_meas κ t d (measurable_fst.comp measurable_snd) measurable_fst (measurable_snd.comp measurable_snd)
  exact this.lintegral_prod_right'

/-- The first cut. -/
theorem weight_step (κ t : ℝ) (d : ℕ) (l : ℝ) : meanWeight κ t (d+1) l =
    ∫⁻ x in {x | Cut t l x}, (ENNReal.ofReal (κ + x.2^2) + meanWeight κ t d (l*x.1) +
      meanWeight κ t d (l*(1-x.1))) ∂uniform.prod nor := by
  classical
  have hc := cut_meas t l
  set A := {x | Cut t l x}
  -- one part of the sum
  have part (b : Bool) (g : ℝ → ℝ) (hg : Measurable g) :
      ∫⁻ q : Tree ℝ × Field, A.indicator (fun _ => weight κ t d (below b q.1) (g (q.1 [])) (child b q.2)) (q.1 [], q.2 []) ∂base =
        ∫⁻ x in A, meanWeight κ t d (g x.1) ∂uniform.prod nor := by
    have hF : Measurable fun y : (ℝ × ℝ) × Tree ℝ × Field =>
        A.indicator (fun x => weight κ t d y.2.1 (g x.1) y.2.2) y.1 := by
      have h1 : Measurable fun y : (ℝ × ℝ) × Tree ℝ × Field => weight κ t d y.2.1 (g y.1.1) y.2.2 :=
        weight_meas κ t d (measurable_fst.comp measurable_snd) (hg.comp (measurable_fst.comp measurable_fst))
          (measurable_snd.comp measurable_snd)
      exact h1.indicator (measurable_fst hc)
    refine (fork_lintegral b hF).trans ?_
    rw [← lintegral_indicator hc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]; rfl
    · simp only [indicator_of_notMem hx]; exact lintegral_zero
  have p0 : ∫⁻ q : Tree ℝ × Field, A.indicator (fun x => ENNReal.ofReal (κ + x.2^2)) (q.1 [], q.2 []) ∂base =
      ∫⁻ x in A, ENNReal.ofReal (κ + x.2^2) ∂uniform.prod nor := by
    have hF : Measurable fun x : ℝ × ℝ => A.indicator (fun x => ENNReal.ofReal (κ + x.2^2)) x :=
      Measurable.indicator (by fun_prop) hc
    refine (fork_lintegral false (hF.comp measurable_fst)).trans ?_
    rw [← lintegral_indicator hc]
    refine lintegral_congr fun x => ?_
    simp
  have m1 := meanWeight_meas κ t d
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop), ← p0,
    ← part false (fun p => l*p) (by fun_prop), ← part true (fun p => l*(1-p)) (by fun_prop)]
  have root : Measurable fun q : Tree ℝ × Field => (q.1 [], q.2 []) :=
    ((measurable_pi_apply []).comp measurable_fst).prodMk ((measurable_pi_apply []).comp measurable_snd)
  have mm (b : Bool) (g : ℝ → ℝ) (hg : Measurable g) : Measurable fun q : Tree ℝ × Field =>
      A.indicator (fun _ => weight κ t d (below b q.1) (g (q.1 [])) (child b q.2)) (q.1 [], q.2 []) := by
    have h1 : Measurable fun q : Tree ℝ × Field => weight κ t d (below b q.1) (g (q.1 [])) (child b q.2) :=
      weight_meas κ t d ((below_meas _).comp measurable_fst) (hg.comp (measurable_fst.comp root))
        ((PricedTree.child_meas _).comp measurable_snd)
    exact h1.indicator (root hc)
  rw [← lintegral_add_right _ (mm false (fun p => l*p) (by fun_prop)),
    ← lintegral_add_right _ (mm true (fun p => l*(1-p)) (by fun_prop))]
  refine lintegral_congr fun q => ?_
  by_cases hx : Cut t l (q.1 [], q.2 [])
  · simp only [weight, ite_eq_left hx, indicator_of_mem (show (q.1 [], q.2 []) ∈ A from hx)]
  · simp only [weight, ite_eq_right hx, indicator_of_notMem (show (q.1 [], q.2 []) ∉ A from hx)]; simp

/-! ### Stopping early at a low price -/

/-- Every level adds 1/40 to the mean noise. -/
theorem weight_low (h : 1/2 ≤ chance t 0) (d : ℕ) : ∀ l, ENNReal.ofReal (d/40) ≤ meanWeight 0 t d l := by
  induction d with
  | zero => intro l; simp
  | succ d ih =>
    intro l
    have hc := cut_meas t l
    rw [weight_step]
    have m : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (0+x.2^2) + ENNReal.ofReal (d/20) := by fun_prop
    calc _ ≤ ∫⁻ x in {x | Cut t l x}, (ENNReal.ofReal (0+x.2^2) + ENNReal.ofReal (d/20)) ∂uniform.prod nor := by
          rw [← lintegral_indicator hc, lintegral_prod _ (m.indicator hc).aemeasurable]
          refine le_trans ?_ (lintegral_mono (f := fun _ => ENNReal.ofReal ((d+1:ℕ)/40)) fun p => ?_)
          · rw [lintegral_const, measure_univ, mul_one]
          have hA : MeasurableSet {z : ℝ | t < (z - half l p)^2} := measurableSet_lt measurable_const (by fun_prop)
          have hs := h.trans (chance_ge (t := t) (half_nonneg l p))
          have e : ∫⁻ z, {x | Cut t l x}.indicator (fun x => ENNReal.ofReal (0+x.2^2) + ENNReal.ofReal (d/20)) (p, z) ∂nor =
              ∫⁻ z in {z | t < (z - half l p)^2}, (ENNReal.ofReal (z^2) + ENNReal.ofReal (d/20)) ∂nor := by
            rw [← lintegral_indicator hA]
            refine lintegral_congr fun z => ?_
            by_cases hz : t < (z - half l p)^2
            · rw [indicator_of_mem (show (p,z) ∈ {x | Cut t l x} from hz), indicator_of_mem (by exact hz)]; simp
            · rw [indicator_of_notMem (show (p,z) ∉ {x | Cut t l x} from hz), indicator_of_notMem (by exact hz)]
          rw [e, lintegral_add_right _ measurable_const, setLIntegral_const, ← ofReal_measureReal,
            ← ENNReal.ofReal_mul (by positivity)]
          refine le_trans ?_ (add_le_add (noise_low hs) le_rfl)
          rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : (d/20:ℝ)*(1/2) ≤ d/20*chance t (half l p) := mul_le_mul_of_nonneg_left hs (by positivity)
          unfold chance at this
          push_cast; linarith
      _ ≤ _ := by
          refine lintegral_mono fun x => ?_
          rw [add_assoc]
          refine add_le_add le_rfl ((?_ : _ ≤ _).trans (add_le_add (ih _) (ih _)))
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)

theorem weight_le_excess (d : ℕ) : ∀ {V : Tree ℝ} {l : ℝ} (Z : Field), In V → 0 ≤ l →
    weight 0 t d V l Z ≤ ENNReal.ofReal (excess (early t) d V l Z) := by
  induction d with
  | zero => intro V l Z _ _; exact zero_le
  | succ d ih =>
    intro V l Z hV hl
    have h1 := (hV []).1
    have h2 := sub_pos.mpr (hV []).2
    have a := ih (child false Z) (hV.below false) (l := l*V []) (by positivity)
    have b := ih (child true Z) (hV.below true) (l := l*(1-V [])) (by positivity)
    have a' := excess_bound (early t) d (child false Z) (hV.below false) (l := l*V []) (by positivity)
    have b' := excess_bound (early t) d (child true Z) (hV.below true) (l := l*(1-V [])) (by positivity)
    rw [weight, excess]
    by_cases h : Cut t l (V [], Z [])
    · rw [ite_eq_left h, ite_eq_left (show early t d (view V l Z) from h), ENNReal.ofReal_add (by have := a'.1; positivity) b'.1,
        ENNReal.ofReal_add (by positivity) a'.1, zero_add]
      gcongr
    · rw [ite_eq_right h]; exact zero_le

/-- **Stopping early at too low a price.** -/
theorem early_grows (h : 1/2 ≤ chance t 0) (hl : 0 ≤ l) : Tendsto (fun d => mean (early t) d l) atTop atTop := by
  have low (d : ℕ) : (d/40:ℝ) ≤ mean (early t) d l := by
    have i := excess_int (early_meas t) d hl
    have pos : 0 ≤ᵐ[base] fun q => excess (early t) d q.1 l q.2 := by
      filter_upwards [base_in] with q hq
      exact (excess_bound _ d q.2 hq hl).1
    have h1 : ENNReal.ofReal (d/40) ≤ ENNReal.ofReal (mean (early t) d l) := by
      rw [mean, ofReal_integral_eq_lintegral_ofReal i pos]
      refine (weight_low h d l).trans (lintegral_mono_ae ?_)
      filter_upwards [base_in] with q hq
      exact weight_le_excess d q.2 hq hl
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae pos)).mp h1
  exact tendsto_atTop_mono low (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))

end OracleCount.RandomCuts

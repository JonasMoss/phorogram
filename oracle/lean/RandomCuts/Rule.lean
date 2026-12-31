import RandomCuts.Error
import RandomCuts.Limit

/-! # Renewal for a general rule with random candidates

The renewal step of `Limit.lean`, for any final decision that depends only on the increments of the
path on a bin, costs at most the bin itself, and almost always cuts long bins at the candidate
nearest the middle. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open Penalised.Extreme.Fast (WienerClock.look WienerClock.law)

/-- A final cost for a path, a tree of m+1 candidates per node, and a bin. -/
structure Rule (m : ℕ) where
  F : (ℝ → ℝ) → Tree (Fin (m+1) → ℝ) → ℝ → ℝ → ℝ
  meas : ∀ {Ω : Type} [MeasurableSpace Ω] {W : Ω → Path} {V : Ω → Tree (Fin (m+1) → ℝ)} {f g : Ω → ℝ},
    Measurable W → Measurable V → Measurable f → Measurable g → Measurable fun o => F (W o) (V o) (f o) (g o)
  nonneg : ∀ {w V a c}, Inside V → a < c → 0 ≤ F w V a c
  le : ∀ {w V a c}, Inside V → a < c → F w V a c ≤ cost w a c
  move : ∀ {w w' : ℝ → ℝ} {V a c x k}, Inside V → a < c → (∀ t ∈ Icc a c, w' t = w (x+t) - k) →
    F w' V a c = F w V (x+a) (x+c)

namespace Rule
variable {m : ℕ} (R : Rule m) {l x r : ℝ}

/-- The first cut is at the candidate nearest the middle. -/
def mid (w : ℝ → ℝ) (V : Tree (Fin (m+1) → ℝ)) (l : ℝ) : ℝ :=
  atBest (Mid (V [])) (fun i => R.F w (below false V) 0 (place 0 l (V [] i)) +
    R.F w (below true V) (place 0 l (V [] i)) l) 0

/-- The mean cost on [0,l]. -/
def mean (l : ℝ) : ℝ := ∫ p : Path × Tree (Fin (m+1) → ℝ), R.F p.1 p.2 0 l ∂wiener.prod (cutLaw (m+1))

theorem mid_meas' (l : ℝ) : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => R.mid p.1 p.2 l := by
  have hr : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => p.2 [] := (measurable_pi_apply []).comp measurable_snd
  have hp (i) : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => place 0 l (p.2 [] i) := by
    have : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => p.2 [] i := (measurable_pi_apply i).comp hr
    unfold place; fun_prop
  exact atBest_meas (fun i => hr (mid_meas i)) (fun i =>
    (R.meas measurable_fst ((below_meas _).comp measurable_snd) measurable_const (hp i)).add
      (R.meas measurable_fst ((below_meas _).comp measurable_snd) (hp i) measurable_const)) measurable_const

/-- The mean over the path. -/
def pathMean (V : Tree (Fin (m+1) → ℝ)) (r : ℝ) : ℝ≥0∞ := ∫⁻ W : Path, ENNReal.ofReal (R.F W V 0 r) ∂wiener

/-- The mean cost as a number in [0,∞]. -/
def total (r : ℝ) : ℝ≥0∞ := ∫⁻ V, R.pathMean V r ∂cutLaw (m+1)

theorem pathMean_meas : Measurable fun p : Tree (Fin (m+1) → ℝ) × ℝ => R.pathMean p.1 p.2 := by
  have : Measurable fun q : (Tree (Fin (m+1) → ℝ) × ℝ) × Path => ENNReal.ofReal (R.F q.2 q.1.1 0 q.1.2) :=
    (R.meas measurable_snd (measurable_fst.comp measurable_fst) measurable_const
      (measurable_snd.comp measurable_fst)).ennreal_ofReal
  exact this.lintegral_prod_right'

theorem total_meas : Measurable R.total := R.pathMean_meas.lintegral_prod_left'

/-- The path started afresh at x has the same law. -/
theorem pathMean_shift {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) (hx : 0 ≤ x) (hr : 0 < r) :
    ∫⁻ W : Path, ENNReal.ofReal (R.F W V x (x+r)) ∂wiener = R.pathMean V r := by
  have hm : Measurable fun W : Path => ENNReal.ofReal (R.F W V 0 r) :=
    (R.meas measurable_id measurable_const measurable_const measurable_const).ennreal_ofReal
  have h := (WienerClock.law hx one_pos).lintegral_comp hm
  rw [pathMean, ← h]
  refine lintegral_congr fun W => ?_
  rw [R.move (w := W) (w' := WienerClock.look x 1 W) (x := x) (k := W x) hV hr fun t ht => ?_, add_zero]
  simp [WienerClock.look, max_eq_left ht.1]

theorem mean_ok (hl : 0 < l) : R.mean l = (R.total l).toReal ∧ R.total l ≤ ENNReal.ofReal (l^3/12+1) := by
  have hm : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => R.F p.1 p.2 0 l :=
    R.meas measurable_fst measurable_snd measurable_const measurable_const
  have pos : ∀ᵐ p : Path × Tree (Fin (m+1) → ℝ) ∂wiener.prod (cutLaw (m+1)), 0 ≤ R.F p.1 p.2 0 l :=
    (Measure.quasiMeasurePreserving_snd.ae inside_ae).mono fun p hp => R.nonneg hp hl
  constructor
  · rw [mean, integral_eq_lintegral_of_nonneg_ae pos hm.aestronglyMeasurable,
      lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
    rfl
  · have h0 := inc_sq le_rfl hl
    have step : ∀ᵐ V ∂cutLaw (m+1), R.pathMean V l ≤ ENNReal.ofReal (l^3/12+1) := by
      filter_upwards [inside_ae] with V hV
      have i1 : Integrable (fun W : Path => l^3/12 + (W l - W 0)^2/(l-0)) wiener := (integrable_const _).add h0.1
      calc _ ≤ ∫⁻ W : Path, ENNReal.ofReal (l^3/12 + (W l - W 0)^2/(l-0)) ∂wiener :=
            lintegral_mono fun W => ENNReal.ofReal_le_ofReal ((R.le hV hl).trans_eq (by rw [cost]; simp))
        _ = _ := by
            rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun W => by positivity)]
            congr 1
            refine (integral_add (integrable_const _) h0.1).trans ?_
            rw [h0.2, integral_const, probReal_univ, one_smul]
    exact (lintegral_mono_ae step).trans (by simp)

theorem total_lt (hl : 0 < l) : R.total l < ∞ := (R.mean_ok hl).2.trans_lt ENNReal.ofReal_lt_top

theorem fresh_pair {ρ : ℝ → ℝ} (hρ : Measurable ρ) (i : Fin (m+1)) :
    Measurable fun p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) => (p.2, ρ (p.1 i)) :=
  measurable_snd.prodMk (hρ.comp ((measurable_pi_apply i).comp measurable_fst))

theorem fresh_comp {ρ : ℝ → ℝ} (hρ : Measurable ρ) (i : Fin (m+1)) :
    Measurable ((fun q : Tree (Fin (m+1) → ℝ) × ℝ => R.pathMean q.1 q.2) ∘
      fun p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) => (p.2, ρ (p.1 i))) :=
  R.pathMean_meas.comp (fresh_pair hρ i)

theorem fresh_meas {ρ : ℝ → ℝ} (hρ : Measurable ρ) (i : Fin (m+1)) :
    Measurable fun p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) => R.pathMean p.2 (ρ (p.1 i)) := R.fresh_comp hρ i

/-- One piece of the forced cut: its mean cost is that of a fresh interval of its length. -/
theorem piece (b : Bool) {ρ : ℝ → ℝ} (hρ : Measurable ρ) {e : ℝ → ℝ} (hx : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ e p)
    (hr : ∀ p ∈ Ioo (0:ℝ) 1, 0 < ρ p) :
    ∫⁻ V, ∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
      ENNReal.ofReal (R.F W (below b V) (e (V [] i)) (e (V [] i) + ρ (V [] i)))) 0 ∂wiener ∂cutLaw (m+1) =
      ∫⁻ y in Ioo 0 1, R.total (ρ y) * ENNReal.ofReal (midDens m y) := by
  have h1 : ∀ᵐ V ∂cutLaw (m+1), ∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
      ENNReal.ofReal (R.F W (below b V) (e (V [] i)) (e (V [] i) + ρ (V [] i)))) 0 ∂wiener =
      atBest (Mid (V [])) (fun i => R.pathMean (below b V) (ρ (V [] i))) 0 := by
    filter_upwards [inside_ae] with V hV
    rcases atBest_cases (Mid (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩ <;> simp only [h]
    · exact R.pathMean_shift (hV.below b) (hx _ (hV [] i)) (hr _ (hV [] i))
    · exact lintegral_zero
  have gm : Measurable fun p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) =>
      atBest (Mid p.1) (fun i => R.pathMean p.2 (ρ (p.1 i))) 0 := by
    have h1 (i : Fin (m+1)) : MeasurableSet {p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) | Mid p.1 i} :=
      measurable_fst (mid_meas i)
    have h2 (i : Fin (m+1)) : Measurable fun p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) =>
        R.pathMean p.2 (ρ (p.1 i)) := R.fresh_meas hρ i
    exact atBest_meas h1 h2 measurable_const
  have h2 : ∫⁻ V, atBest (Mid (V [])) (fun i => R.pathMean (below b V) (ρ (V [] i))) 0 ∂cutLaw (m+1) =
      ∫⁻ p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ), atBest (Mid p.1) (fun i => R.pathMean p.2 (ρ (p.1 i))) 0
        ∂(fracs m).prod (cutLaw (m+1)) := (side (fracs m) b).lintegral_comp gm
  have h3 := mid_law (m := m) (ψ := fun y => R.total (ρ y)) ((R.total_meas).comp hρ)
  rw [lintegral_congr_ae h1, h2, ← h3, lintegral_prod _ gm.aemeasurable]
  refine lintegral_congr fun U => ?_
  rcases atBest_cases (Mid U) with ⟨i, _, h⟩ | ⟨_, h⟩ <;> simp only [h]
  · rfl
  · exact lintegral_zero

/-- The mean cost of the forced cut. -/
theorem forced_mean (hl : 0 < l) : ∫⁻ p, ENNReal.ofReal (R.mid p.1 p.2 l) ∂wiener.prod (cutLaw (m+1)) =
    2 * ∫⁻ y in Ioo 0 1, R.total (y*l) * ENNReal.ofReal (midDens m y) := by
  rw [lintegral_prod_symm _ (R.mid_meas' l).ennreal_ofReal.aemeasurable]
  have e : ∀ᵐ V ∂cutLaw (m+1), ∫⁻ W : Path, ENNReal.ofReal (R.mid W V l) ∂wiener =
      (∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
        ENNReal.ofReal (R.F W (below false V) 0 (0 + V [] i*l))) 0 ∂wiener) +
      ∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
        ENNReal.ofReal (R.F W (below true V) (V [] i*l) (V [] i*l + (1-V [] i)*l))) 0 ∂wiener := by
    filter_upwards [inside_ae] with V hV
    have fm (b : Bool) (a c : ℝ) : Measurable fun W : Path => ENNReal.ofReal (R.F W (below b V) a c) :=
      (R.meas measurable_id measurable_const measurable_const measurable_const).ennreal_ofReal
    rcases atBest_cases (Mid (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩ <;> simp only [mid, h]
    · rw [← lintegral_add_left (fm _ _ _)]
      refine lintegral_congr fun W => ?_
      have hp := place_mem hl (hV [] i)
      rw [ENNReal.ofReal_add (R.nonneg (hV.below _) hp.1) (R.nonneg (hV.below _) hp.2),
        place_zero, zero_add, show V [] i*l + (1-V [] i)*l = l by ring]
    · simp
  have p1 := R.piece false (ρ := fun p => p*l) (by fun_prop) (e := fun _ => 0) (fun _ _ => le_rfl)
    fun p hp => mul_pos hp.1 hl
  have p2 := R.piece true (ρ := fun p => (1-p)*l) (by fun_prop) (e := fun p => p*l)
    (fun p hp => (mul_pos hp.1 hl).le) fun p hp => mul_pos (sub_pos.mpr hp.2) hl
  have hm : AEMeasurable (fun V : Tree (Fin (m+1) → ℝ) => ∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
      ENNReal.ofReal (R.F W (below false V) 0 (0 + V [] i*l))) 0 ∂wiener) (cutLaw (m+1)) := by
    have : Measurable fun q : Tree (Fin (m+1) → ℝ) × Path => atBest (Mid (q.1 [])) (fun i =>
        ENNReal.ofReal (R.F q.2 (below false q.1) 0 (0 + q.1 [] i*l))) 0 := by
      have hr : Measurable fun q : Tree (Fin (m+1) → ℝ) × Path => q.1 [] :=
        (measurable_pi_apply []).comp measurable_fst
      refine atBest_meas (fun i => hr (mid_meas i)) (fun i => (R.meas measurable_snd
        ((below_meas _).comp measurable_fst) measurable_const ?_).ennreal_ofReal) measurable_const
      exact (((measurable_pi_apply i).comp hr).mul_const l).const_add 0
    exact this.lintegral_prod_right'.aemeasurable
  rw [lintegral_congr_ae e, lintegral_add_left' hm, p1, p2, two_mul]
  congr 1
  have tm := R.total_meas
  exact total_flip (fun y => R.total (y*l)) m

/-- The mean cost almost satisfies the renewal equation. -/
theorem mean_step {e : ℝ} (l0 : 0 < l) (he : 0 ≤ e)
    (hD : ∫⁻ p, ENNReal.ofReal |R.F p.1 p.2 0 l - R.mid p.1 p.2 l| ∂wiener.prod (cutLaw (m+1)) ≤ ENNReal.ofReal e) :
    |R.mean l - 2 * ∫ y in Ioo 0 1, R.mean (y*l) * midDens m y| ≤ e := by
  have good : ∀ᵐ p : Path × Tree (Fin (m+1) → ℝ) ∂wiener.prod (cutLaw (m+1)), Inside p.2 :=
    Measure.quasiMeasurePreserving_snd.ae inside_ae
  have fpos {W : Path} {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) : 0 ≤ R.mid W V l := by
    rcases atBest_cases (Mid (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩ <;> simp only [mid, h]
    · have hp := place_mem l0 (hV [] i)
      exact add_nonneg (R.nonneg (hV.below _) hp.1) (R.nonneg (hV.below _) hp.2)
    · exact le_rfl
  have fm : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => R.F p.1 p.2 0 l :=
    R.meas measurable_fst measurable_snd measurable_const measurable_const
  have i1 : Integrable (fun p : Path × Tree (Fin (m+1) → ℝ) => R.F p.1 p.2 0 l) (wiener.prod (cutLaw (m+1))) := by
    refine ⟨fm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (good.mono fun p hp => R.nonneg hp l0),
      lintegral_prod_symm _ fm.ennreal_ofReal.aemeasurable]
    exact R.total_lt l0
  have i3 : Integrable (fun p : Path × Tree (Fin (m+1) → ℝ) => R.F p.1 p.2 0 l - R.mid p.1 p.2 l)
      (wiener.prod (cutLaw (m+1))) := by
    refine ⟨(fm.sub (R.mid_meas' l)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hD.trans_lt ENNReal.ofReal_lt_top
  have i2 : Integrable (fun p : Path × Tree (Fin (m+1) → ℝ) => R.mid p.1 p.2 l) (wiener.prod (cutLaw (m+1))) :=
    (i1.sub i3).congr (ae_of_all _ fun p => sub_sub_cancel _ _)
  have e' : ∫ p, R.mid p.1 p.2 l ∂wiener.prod (cutLaw (m+1)) =
      2 * ∫ y in Ioo 0 1, R.mean (y*l) * midDens m y := by
    rw [integral_eq_lintegral_of_nonneg_ae (good.mono fun p hp => fpos hp) i2.aestronglyMeasurable,
      R.forced_mean l0, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    congr 1
    have tm := R.total_meas
    have dm := (midDens_cont m).measurable
    have e1 : ∫ y in Ioo 0 1, R.mean (y*l) * midDens m y =
        ∫ y in Ioo 0 1, (R.total (y*l) * ENNReal.ofReal (midDens m y)).toReal :=
      setIntegral_congr_fun measurableSet_Ioo fun y hy => by
        rw [ENNReal.toReal_mul, ← (R.mean_ok (mul_pos hy.1 l0)).1, ENNReal.toReal_ofReal (midDens_nonneg hy).le]
    rw [e1, integral_toReal (by fun_prop)]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy =>
      ENNReal.mul_lt_top (R.total_lt (mul_pos hy.1 l0)) ENNReal.ofReal_lt_top)
  rw [← e', mean, ← integral_sub i1 i2]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) i3.abs.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal he hD

end Rule
end OracleCount.RandomCuts

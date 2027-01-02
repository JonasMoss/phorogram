import RandomCuts.Haar

/-! # Trees with one random cut per bin that see only the data

The data are the path S(x) = x²/2 + W(x), a density of slope one with white noise. Every bin has one
random cut. A rule looks at the falls of the empirical squared error at the cuts, and decides which
bins are cut. `early t` stops at the first cut that gains at most t. `price t` keeps the subtree with
the largest total gain minus t per cut. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open PricedTree (Field noise child)
variable {w : ℝ → ℝ} {a c u l p t : ℝ} {d : ℕ}

/-- The fall of the empirical squared error when (a,c) is cut at u. The data are x²/2 + w(x). -/
def seen (w : ℝ → ℝ) (a c u : ℝ) : ℝ := bump (fun x => x^2/2 + w x) a c u

/-- The seen gains at all nodes below (a,c), when the cut fractions are V. -/
def gainAt (w : ℝ → ℝ) : List Bool → Tree ℝ → ℝ → ℝ → ℝ
  | [], V, a, c => seen w a c (place a c (V []))
  | false :: v, V, a, c => gainAt w v (below false V) a (place a c (V []))
  | true :: v, V, a, c => gainAt w v (below true V) (place a c (V [])) c

/-- A rule decides from the seen gains whether a bin is cut that may be followed by d more rounds. -/
abbrev Rule := ℕ → (List Bool → ℝ) → Prop

/-- Stop early: cut if the gain is above the price. -/
def early (t : ℝ) : Rule := fun _ g => t < g []

/-- The largest total gain minus t per cut, over all trees with fewer than d levels of cuts. -/
def score (t : ℝ) (d : ℕ) (g : List Bool → ℝ) : ℝ := PricedTree.gain t d fun v => √(g v)

/-- Prune by price: cut if some tree below the bin has a positive score. -/
def price (t : ℝ) : Rule := fun d g => 0 < score t (d+1) g

open Classical in
/-- The true cost of the bins of a rule with at most d rounds of cuts. -/
def run (R : Rule) (w : ℝ → ℝ) : ℕ → Tree ℝ → ℝ → ℝ → ℝ
  | 0, _, a, c => cost w a c
  | d+1, V, a, c => if R d (fun v => gainAt w v V a c) then
      run R w d (below false V) a (place a c (V [])) + run R w d (below true V) (place a c (V [])) c
      else cost w a c

/-- One uniform cut fraction at every node. -/
def cuts : Measure (Tree ℝ) := treeLaw uniform
instance : IsProbabilityMeasure cuts := by unfold cuts; infer_instance

theorem in_ae : ∀ᵐ V ∂cuts, In V := all_nodes _ uniform_ae

/-! ### The same tree in terms of independent normal variables -/

/-- The root of the fall of the bias. -/
def half (l p : ℝ) : ℝ := √(l^3*(p*(1-p)))/2

def bent : List Bool → Tree ℝ → ℝ → ℝ
  | [], V, l => half l (V [])
  | false :: v, V, l => bent v (below false V) (l*V [])
  | true :: v, V, l => bent v (below true V) (l*(1-V []))

theorem seen_eq (h : a < c) (hp : p ∈ Ioo (0:ℝ) 1) :
    seen w a c (place a c p) = (zed w a c (place a c p) - half (c-a) p)^2 := by
  have hu := place_mem h hp
  rw [seen, ← zed_sq hu.1 hu.2]
  congr 1
  have q := sub_pos.mpr hp.2
  have l0 := sub_pos.mpr h
  have p0 := hp.1
  have e : (place a c p - a)*(c-place a c p)*(c-a) = (c-a)^3*(p*(1-p)) := by unfold place; ring
  have hr : 0 < (c-a)^3*(p*(1-p)) := by positivity
  have h1 : half (c-a) p = (c-a)^3*(p*(1-p))/2/√((c-a)^3*(p*(1-p))) := by
    rw [half, eq_div_iff (Real.sqrt_pos.mpr hr).ne', div_mul_eq_mul_div, Real.mul_self_sqrt hr.le]
  rw [zed, zed, e, h1, ← sub_div]
  congr 1
  unfold place; ring

theorem gainAt_eq (w : ℝ → ℝ) : ∀ (v : List Bool) {V : Tree ℝ} {a c : ℝ}, In V → a < c →
    gainAt w v V a c = (noiseAt w v V a c - bent v V (c-a))^2
  | [], V, a, c, hV, h => seen_eq h (hV [])
  | false :: v, V, a, c, hV, h => by
    have := gainAt_eq w v (hV.below false) (place_mem h (hV [])).1
    rw [gainAt, this, noiseAt, bent]; congr 3; unfold place; ring
  | true :: v, V, a, c, hV, h => by
    have := gainAt_eq w v (hV.below true) (place_mem h (hV [])).2
    rw [gainAt, this, noiseAt, bent]; congr 3; unfold place; ring

/-- The gains in terms of the noise. -/
def view (V : Tree ℝ) (l : ℝ) (Z : Field) : List Bool → ℝ := fun v => (Z v - bent v V l)^2

open Classical in
/-- The cost without the noise of the whole interval. -/
def excess (R : Rule) : ℕ → Tree ℝ → ℝ → Field → ℝ
  | 0, _, l, _ => l^3/12
  | d+1, V, l, Z => if R d (view V l Z) then Z []^2 + excess R d (below false V) (l*V []) (child false Z) +
      excess R d (below true V) (l*(1-V [])) (child true Z) else l^3/12

theorem run_eq (R : Rule) (w : ℝ → ℝ) (d : ℕ) : ∀ {V : Tree ℝ} {a c : ℝ}, In V → a < c →
    run R w d V a c = (w c - w a)^2/(c-a) + excess R d V (c-a) (fun v => noiseAt w v V a c) := by
  induction d with
  | zero => intro V a c _ _; rw [run, excess, cost]; ring
  | succ d ih =>
    intro V a c hV h
    have hp := place_mem h (hV [])
    have hv : (fun v => gainAt w v V a c) = view V (c-a) fun v => noiseAt w v V a c :=
      funext fun v => gainAt_eq w v hV h
    rw [run, excess, hv]
    split_ifs
    · have hz : noiseAt w [] V a c ^ 2 = bump w a c (place a c (V [])) := zed_sq hp.1 hp.2
      have e1 : place a c (V []) - a = (c-a)*V [] := by unfold place; ring
      have e2 : c - place a c (V []) = (c-a)*(1-V []) := by unfold place; ring
      rw [ih (hV.below false) hp.1, ih (hV.below true) hp.2, hz, bump, e1, e2]
      have c1 : child false (fun v => noiseAt w v V a c) =
          fun v => noiseAt w v (below false V) a (place a c (V [])) := rfl
      have c2 : child true (fun v => noiseAt w v V a c) =
          fun v => noiseAt w v (below true V) (place a c (V [])) c := rfl
      rw [c1, c2]; ring
    · rw [cost]; ring

/-! ### Measurability and means -/

theorem noiseAt_meas {Ω : Type*} [MeasurableSpace Ω] : ∀ (v : List Bool) {W : Ω → Path} {V : Ω → Tree ℝ}
    {f g : Ω → ℝ}, Measurable W → Measurable V → Measurable f → Measurable g →
    Measurable fun o => noiseAt (W o) v (V o) (f o) (g o)
  | v, W, V, f, g, hW, hV, hf, hg => by
    have ev {f : Ω → ℝ} (hf : Measurable f) : Measurable fun o => W o (f o) :=
      BrownianRange.eval_joint.comp (hf.prodMk hW)
    have hr : Measurable fun o => V o [] := (measurable_pi_apply []).comp hV
    have hp : Measurable fun o => place (f o) (g o) (V o []) := by unfold place; fun_prop
    have hu : Measurable fun o => W o (place (f o) (g o) (V o [])) := ev hp
    have ha : Measurable fun o => W o (f o) := ev hf
    have hc : Measurable fun o => W o (g o) := ev hg
    rcases v with _ | ⟨_ | _, v⟩
    · change Measurable fun o => zed (W o) (f o) (g o) (place (f o) (g o) (V o []))
      have h1 := ((hu.sub ha).mul (hg.sub hp)).sub ((hc.sub hu).mul (hp.sub hf))
      exact h1.div (((hp.sub hf).mul (hg.sub hp)).mul (hg.sub hf)).sqrt
    · exact noiseAt_meas v hW ((below_meas _).comp hV) hf hp
    · exact noiseAt_meas v hW ((below_meas _).comp hV) hp hg

theorem bent_meas {Ω : Type*} [MeasurableSpace Ω] : ∀ (v : List Bool) {V : Ω → Tree ℝ} {f : Ω → ℝ},
    Measurable V → Measurable f → Measurable fun o => bent v (V o) (f o)
  | v, V, f, hV, hf => by
    have hr : Measurable fun o => V o [] := (measurable_pi_apply []).comp hV
    rcases v with _ | ⟨_ | _, v⟩
    · change Measurable fun o => half (f o) (V o [])
      unfold half; fun_prop
    · exact bent_meas v ((below_meas _).comp hV) (hf.mul hr)
    · exact bent_meas v ((below_meas _).comp hV) (hf.mul (hr.const_sub 1))

theorem view_meas {Ω : Type*} [MeasurableSpace Ω] {V : Ω → Tree ℝ} {f : Ω → ℝ} {Z : Ω → Field}
    (hV : Measurable V) (hf : Measurable f) (hZ : Measurable Z) :
    Measurable fun o => view (V o) (f o) (Z o) :=
  Measurable.of_eval fun v => (((measurable_pi_apply v).comp hZ).sub (bent_meas v hV hf)).pow_const 2

/-- The decisions are measurable. -/
def Rule.Meas (R : Rule) : Prop := ∀ d, MeasurableSet {g | R d g}

theorem early_meas (t : ℝ) : (early t).Meas := fun _ =>
  measurableSet_lt measurable_const (measurable_pi_apply [])

theorem score_meas (t : ℝ) (d : ℕ) : Measurable (score t d) := by
  have : Measurable fun g : List Bool → ℝ => (fun v => √(g v) : Field) :=
    Measurable.of_eval fun v => (measurable_pi_apply v).sqrt
  exact (PricedTree.gain_meas t d).comp this

theorem price_meas (t : ℝ) : (price t).Meas := fun d => measurableSet_lt measurable_const (score_meas t (d+1))

theorem excess_meas {R : Rule} (hR : R.Meas) (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {V : Ω → Tree ℝ} {f : Ω → ℝ} {Z : Ω → Field}, Measurable V → Measurable f → Measurable Z →
    Measurable fun o => excess R d (V o) (f o) (Z o) := by
  induction d with
  | zero => intro V f Z _ hf _; exact (hf.pow_const 3).div_const 12
  | succ d ih =>
    intro V f Z hV hf hZ
    have hr : Measurable fun o => V o [] := (measurable_pi_apply []).comp hV
    have hz : Measurable fun o => Z o [] := (measurable_pi_apply []).comp hZ
    refine Measurable.ite (view_meas hV hf hZ (hR d)) ?_ ((hf.pow_const 3).div_const 12)
    exact ((hz.pow_const 2).add (ih ((below_meas _).comp hV) (hf.mul hr) ((PricedTree.child_meas _).comp hZ))).add
      (ih ((below_meas _).comp hV) (hf.mul (hr.const_sub 1)) ((PricedTree.child_meas _).comp hZ))

/-- The sum of the squares of all noise variables of the first d levels. -/
def full : ℕ → Field → ℝ
  | 0, _ => 0
  | d+1, Z => Z []^2 + full d (child false Z) + full d (child true Z)

theorem full_nonneg (d : ℕ) : ∀ Z, 0 ≤ full d Z := by
  induction d with
  | zero => intro Z; exact le_rfl
  | succ d ih => intro Z; have := ih (child false Z); have := ih (child true Z); rw [full]; positivity

theorem child_law (b : Bool) : MeasurePreserving (child b) noise noise :=
  measurePreserving_snd.comp (side (gaussianReal 0 1) b)

theorem root_law : MeasurePreserving (fun Z : Field => Z []) noise (gaussianReal 0 1) :=
  measurePreserving_fst.comp (side (gaussianReal 0 1) false)

theorem full_int (d : ℕ) : Integrable (full d) noise := by
  induction d with
  | zero => exact integrable_const _
  | succ d ih =>
    have h0 : Integrable (fun Z : Field => Z []^2) noise := root_law.integrable_comp_of_integrable PricedTree.sq_int
    exact (h0.add ((child_law false).integrable_comp_of_integrable ih)).add
      ((child_law true).integrable_comp_of_integrable ih)

theorem split_cube {l p : ℝ} (hl : 0 ≤ l) (hp : p ∈ Ioo (0:ℝ) 1) : (l*p)^3/12 + (l*(1-p))^3/12 ≤ l^3/12 := by
  have h1 := hp.1; have h2 := sub_pos.mpr hp.2
  have : 0 ≤ l^3*(p*(1-p)) := by positivity
  nlinarith

theorem excess_bound (R : Rule) (d : ℕ) : ∀ {V : Tree ℝ} {l : ℝ} (Z : Field), In V → 0 ≤ l →
    0 ≤ excess R d V l Z ∧ excess R d V l Z ≤ l^3/12 + full d Z := by
  induction d with
  | zero => intro V l Z _ hl; rw [excess, full]; constructor <;> [positivity; simp]
  | succ d ih =>
    intro V l Z hV hl
    have h1 := (hV []).1
    have h2 := sub_pos.mpr (hV []).2
    have a := ih (child false Z) (hV.below false) (l := l*V []) (by positivity)
    have b := ih (child true Z) (hV.below true) (l := l*(1-V [])) (by positivity)
    have c := split_cube hl (hV [])
    have f := full_nonneg (d+1) Z
    rw [excess]
    split_ifs
    · refine ⟨by have := a.1; have := b.1; positivity, ?_⟩
      rw [full]; linarith [a.2, b.2]
    · exact ⟨by positivity, by linarith⟩

/-- Independent cuts and noise. -/
def base : Measure (Tree ℝ × Field) := cuts.prod noise
instance : IsProbabilityMeasure base := by unfold base; infer_instance

theorem base_in : ∀ᵐ q ∂base, In q.1 := Measure.quasiMeasurePreserving_fst.ae in_ae

theorem excess_int {R : Rule} (hR : R.Meas) (d : ℕ) (hl : 0 ≤ l) :
    Integrable (fun q : Tree ℝ × Field => excess R d q.1 l q.2) base := by
  refine Integrable.mono' ((integrable_const (l^3/12)).add ((full_int d).comp_snd cuts))
    (excess_meas hR d measurable_fst measurable_const measurable_snd).aestronglyMeasurable ?_
  filter_upwards [base_in] with q hq
  have := excess_bound R d q.2 hq hl
  rw [Real.norm_of_nonneg this.1]; exact this.2

/-- The mean of the cost without the noise of the interval. -/
def mean (R : Rule) (d : ℕ) (l : ℝ) : ℝ := ∫ q, excess R d q.1 l q.2 ∂base

/-- A Brownian path and random cuts give independent noise variables. -/
theorem to_base (hl : 0 < l) : MeasurePreserving
    (fun p : Path × Tree ℝ => (p.2, fun v => noiseAt p.1 v p.2 0 l)) (wiener.prod cuts) base := by
  have h : MeasurePreserving (fun p : Tree ℝ × Path => (p.1, fun v => noiseAt p.2 v p.1 0 l)) (cuts.prod wiener) base :=
    (MeasurePreserving.id cuts).skew_product (g := fun (V : Tree ℝ) (W : Path) v => noiseAt W v V 0 l)
      (Measurable.of_eval fun v => noiseAt_meas v measurable_snd measurable_fst measurable_const measurable_const)
      (in_ae.mono fun V hV => (noise_law hV le_rfl hl).map_eq)
  exact h.comp Measure.measurePreserving_swap

theorem run_mean {R : Rule} (hR : R.Meas) (d : ℕ) (hl : 0 < l) :
    Integrable (fun p : Path × Tree ℝ => run R p.1 d p.2 0 l) (wiener.prod cuts) ∧
      ∫ p : Path × Tree ℝ, run R p.1 d p.2 0 l ∂wiener.prod cuts = 1 + mean R d l := by
  have h0 := inc_sq le_rfl hl
  have i1 : Integrable (fun p : Path × Tree ℝ => (p.1 l - p.1 0)^2/(l-0)) (wiener.prod cuts) := h0.1.comp_fst cuts
  have i2 := (to_base hl).integrable_comp_of_integrable (excess_int hR d hl.le)
  have e : (fun p : Path × Tree ℝ => run R p.1 d p.2 0 l) =ᵐ[wiener.prod cuts] fun p =>
      (p.1 l - p.1 0)^2/(l-0) + excess R d p.2 l (fun v => noiseAt p.1 v p.2 0 l) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae in_ae] with p hp
    have := run_eq R p.1 d hp hl
    rw [sub_zero] at this ⊢; exact this
  refine ⟨(i1.add i2).congr e.symm, ?_⟩
  rw [integral_congr_ae e]
  refine (integral_add i1 i2).trans ?_
  have e1 := integral_fun_fst (μ := wiener) (ν := cuts) fun W : Path => (W l - W 0)^2/(l-0)
  rw [probReal_univ, one_smul, h0.2] at e1
  rw [e1, mean]
  congr 1
  rw [← (to_base hl).map_eq, integral_map (to_base hl).measurable.aemeasurable
    (excess_meas hR d measurable_fst measurable_const measurable_snd).aestronglyMeasurable]
  rfl

end OracleCount.RandomCuts

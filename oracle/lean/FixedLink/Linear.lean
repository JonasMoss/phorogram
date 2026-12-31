import FixedLink.Paths
import Mathlib.Tactic

/-! # Cuts of a linear density: the error is measured in natural lengths

Let f(x) = 1 + b(x - 1/2) with 0 < |b| < 2, and fit k ≥ 2 bins by least squares.

* `linear_cuts`: n^(1/3) times the error of the cuts tends in law to the highest point of a sum of
  Brownian motions minus |b|/8 times the sum of the squared changes of the bin widths. The width
  1/k of the bins does not occur in the process, only the values of f at the cuts.
* `one_cut`: with all other cuts held fixed, the highest point has the law of V/θ, where
  θ = (f'²/f)^(1/3) at the cut and V is the highest point of B(v) - v²/4.
* `two_bins`: for two bins the error of the cut in natural lengths tends in law to V, for every b. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open CutLaw GeneralPilot
open HistogramAIC.Linear (Pair law)
variable {k : ℕ} {b w : ℝ}

/-- The linear density with slope b. -/
def line (b x : ℝ) : ℝ := 1 + b*(x - 1/2)

/-- θ = (f'²/f)^(1/3). -/
def theta (f : ℝ → ℝ) (x : ℝ) : ℝ := ((deriv f x)^2 / f x)^(1/3:ℝ)

/-- The natural length 1/(θ n^(1/3)). -/
def natLen (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := 1 / (theta f x * (n:ℝ)^(1/3:ℝ))

/-- The limit process for a linear density. The displacement u moves the inner cuts, and p has one
two-sided Brownian motion for each cut. The bin width 1/k does not occur. -/
def cutPath (b : ℝ) (k : ℕ) (p : Paths k) (u : Fin (k+1) → ℝ) : ℝ :=
  ∑ j, √(line b (even k j)) * B (p j) (u j) - |b|/8 * ∑ i : Fin k, (u i.succ - u i.castSucc)^2

theorem line_tilt (b : ℝ) : line b = tilt (b/2) := by funext x; unfold line tilt; ring

theorem half_abs (hb : |b| < 2) : |b/2| < 1 := by rw [abs_div, abs_two]; linarith

theorem line_deriv (b x : ℝ) : deriv (line b) x = b := by
  have h : HasDerivAt (line b) b x := by
    exact ((((hasDerivAt_id' x).sub_const (1/2)).const_mul b).const_add 1).congr_deriv (mul_one b)
  exact h.deriv

theorem even_mem (hk : 0 < k) (j : Fin (k+1)) : even k j ∈ Icc (0:ℝ) 1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have : (j:ℕ) ≤ k := Nat.lt_succ_iff.mp j.2
  have : ((j:ℕ):ℝ) ≤ k := by exact_mod_cast this
  exact ⟨by unfold even; positivity, by unfold even; rwa [div_le_one hk']⟩

theorem line_pos (hb : |b| < 2) (hk : 0 < k) (j : Fin (k+1)) : 0 < line b (even k j) := by
  rw [line_tilt]; exact (tilt_density' (half_abs hb)).pos _ (even_mem hk j)

/-- **The jump of the best histogram is the slope times the bin width.** -/
theorem line_jump (hk : 0 < k) {j : Fin (k+1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last k) :
    jump (height (tilt (b/2)) (even k)) j = -b/k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr h0
  obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.mpr h1
  have hh (i : Fin k) : height (tilt (b/2)) (even k) i =
      1 + b/2*(even k i.castSucc + even k i.succ - 1) := by
    have h2 : even k i.succ - even k i.castSucc ≠ 0 := by rw [even_step hk]; positivity
    unfold height mass width
    rw [tilt_int, mul_div_cancel_left₀ _ h2]
  have a : (Fin.cons 0 (height (tilt (b/2)) (even k)) : Fin (k+1) → ℝ) i.succ =
    height (tilt (b/2)) (even k) i := by simp
  have c : (Fin.snoc (height (tilt (b/2)) (even k)) 0 : Fin (k+1) → ℝ) i.succ =
    height (tilt (b/2)) (even k) i' := by rw [← hi']; simp
  unfold jump
  rw [a, c, hh, hh]
  have h3 := even_step hk i
  have h4 := even_step hk i'
  rw [hi'] at h4 ⊢
  have e : even k i'.succ = even k i.castSucc + 1/k + 1/k := by linarith
  have e' : even k i.succ = even k i.castSucc + 1/k := by linarith
  rw [e, e']
  field_simp; ring

/-- Half the second derivative of the loss. -/
theorem line_curve (hb : |b| < 2) (hk : 0 < k) (hw : 0 < w) (hw' : w < 1/k)
    {u : Fin (k+1) → ℝ} (hu : Moves u) :
    CutLaw.curve (fun t => loss (tilt (b/2)) (average (tilt (b/2)) t)) (even k) u =
      b^2/(4*k) * ∑ i : Fin k, (u i.succ - u i.castSucc)^2 := by
  rw [CutLaw.curve, tilt_second (half_abs hb) hk hw hw' hu.1 hu.2, ← Finset.mul_sum]
  field_simp; ring

/-- The Brownian motion at a cut in new units, with a sign that depends on the slope. -/
def unit (b c : ℝ) (q : Pair) : Pair := if 0 < b then turn (stretch (1/c) q) else stretch (1/c) q

theorem unit_law (b : ℝ) {c : ℝ} (hc : 0 < c) : MeasurePreserving (unit b c) law law := by
  unfold unit
  split_ifs
  · exact turn_law.comp (stretch_law (one_div_pos.2 hc))
  · exact stretch_law (one_div_pos.2 hc)

theorem unit_B (b : ℝ) {c : ℝ} (hc : 0 < c) (q : Pair) (x : ℝ) :
    -b * B (unit b c q) (c*x) = |b| * (√c * B q x) := by
  have h1 : B (stretch (1/c) q) (c*x) = √c * B q x := by
    rw [B_stretch (one_div_pos.2 hc), ← mul_assoc, one_div_mul_cancel hc.ne', one_mul, one_div,
      Real.sqrt_inv, div_inv_eq_mul, mul_comm]
  unfold unit
  split_ifs with h
  · rw [B_turn, h1, abs_of_pos h]; ring
  · rw [h1, abs_of_nonpos (not_lt.1 h)]

def units (b : ℝ) (k : ℕ) (p : Paths k) : Paths k := fun j => unit b (line b (even k j)) (p j)

theorem units_law (hb : |b| < 2) (hk : 0 < k) : MeasurePreserving (units b k) (paths k) (paths k) :=
  measurePreserving_pi _ _ fun j => unit_law b (line_pos hb hk j)

/-- The process of the limit theorem is a positive multiple of `cutPath`. -/
theorem path_units (hb : |b| < 2) (hk : 0 < k) (hw : 0 < w) (hw' : w < 1/k)
    (p : Paths k) {u : Fin (k+1) → ℝ} (hu : Moves u) :
    path (tilt (b/2)) (even k) (fun j => 2 * jump (height (tilt (b/2)) (even k)) j)
      (fun t => loss (tilt (b/2)) (average (tilt (b/2)) t)) (units b k p) u =
      2*|b|/k * cutPath b k p u := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold path cutPath
  rw [line_curve hb hk hw hw' hu, mul_sub]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : j = 0
    · subst h0; simp [hu.1]
    by_cases h1 : j = Fin.last k
    · subst h1; simp [hu.2]
    beta_reduce
    rw [line_jump hk h0 h1]
    have := unit_B b (line_pos hb hk j) (p j) (u j)
    rw [← line_tilt]
    change 2 * (-b/k) * B (unit b (line b (even k j)) (p j)) _ = _
    linear_combination (2/(k:ℝ)) * this
  · rw [← sq_abs b]; field_simp; ring

theorem line_dens (hb : |b| < 2) : Density (line b) := by
  rw [line_tilt]; exact tilt_density' (half_abs hb)

/-- **The error of the cuts for a linear density.** Let f(x) = 1 + b(x - 1/2) with 0 < |b| < 2,
and fit k ≥ 2 bins of width at least w < 1/k by least squares, up to an error o n with
n^(2/3) o n → 0. The best cuts for f are j/k. The process `cutPath b k` has almost surely exactly
one highest point U, and n^(1/3) times the error of the cuts tends in law to U. -/
theorem linear_cuts (hb0 : b ≠ 0) (hb : |b| < 2) (hk : 2 ≤ k) (hw : 0 < w) (hw' : w < 1/k) :
    haveI := (line_dens hb).prob
    BestCuts (line b) k w (even k) ∧
    ∃ U : Paths k → Fin (k+1) → ℝ, Measurable U ∧
      (∀ᵐ p ∂paths k, IsPeak (cutPath b k p) (U p)) ∧
      ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * o n) atTop (𝓝 0) → (∀ n, Fits w (o n) (T n)) →
      TendstoInDistribution (fun (n : ℕ) X => (n:ℝ)^(1/3:ℝ) • (T n X - even k)) atTop U
        (fun n => sampleLaw (line b) n) (paths k) := by
  have := (line_dens hb).prob
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hs : BestCuts (line b) k w (even k) := by
    rw [line_tilt]
    exact tilt_best' (div_ne_zero hb0 two_ne_zero) (half_abs hb) hk0 hw hw'
  refine ⟨hs, ?_⟩
  obtain ⟨U, hm, hU, h⟩ := square_law (line_dens hb) hw hk hs
  have hl := units_law hb hk0
  refine ⟨U ∘ units b k, hm.comp hl.measurable, ?_, fun o T ho hT => ?_⟩
  · filter_upwards [hl.quasiMeasurePreserving.ae hU] with p hp
    refine ⟨hp.moves, fun v hv hne => ?_⟩
    have h1 := hp.best v hv hne
    simp only [line_tilt] at h1 hp
    rw [path_units hb hk0 hw hw' p hv, path_units hb hk0 hw hw' p hp.moves] at h1
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  · refine law_limit ((h o T ho hT).1.continuous_comp continuous_fst) ?_
    exact ⟨hm.aemeasurable, (hm.comp hl.measurable).aemeasurable,
      ((Measure.map_map hm hl.measurable).symm.trans (by rw [hl.map_eq]; rfl)).symm⟩

/-- The displacement x of the cut j alone. -/
theorem single_moves {j : Fin (k+1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last k) (x : ℝ) :
    Moves (Pi.single j x : Fin (k+1) → ℝ) :=
  ⟨Pi.single_eq_of_ne h0.symm _, Pi.single_eq_of_ne h1.symm _⟩

theorem single_path {j : Fin (k+1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last k) (p : Paths k) (x : ℝ) :
    cutPath b k p (Pi.single j x) = √(line b (even k j)) * B (p j) x - |b|/4 * x^2 := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr h0
  obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.mpr h1
  have hne : i ≠ i' := by
    rintro rfl
    exact absurd hi' (Fin.castSucc_lt_succ (i := i)).ne
  unfold cutPath
  rw [Finset.sum_eq_single_of_mem i.succ (Finset.mem_univ _) fun l _ hl => by
    rw [Pi.single_eq_of_ne hl, B_zero, mul_zero], Pi.single_eq_same,
    Finset.sum_eq_add_of_mem i i' (Finset.mem_univ _) (Finset.mem_univ _) hne fun l _ hl => ?_]
  · have a : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    have c : i'.succ ≠ i.succ := fun h => hne (Fin.succ_injective _ h).symm
    rw [Pi.single_eq_same, hi', Pi.single_eq_same, Pi.single_eq_of_ne a, Pi.single_eq_of_ne c]
    ring
  · have a : l.succ ≠ i.succ := fun h => hl.1 (Fin.succ_injective _ h)
    have c : l.castSucc ≠ i.succ := fun h => hl.2 (Fin.castSucc_injective _ (h.trans hi'.symm))
    rw [Pi.single_eq_of_ne a, Pi.single_eq_of_ne c]
    ring

/-- The spot of `exists_spot`: the highest point of B(v) - v²/4. -/
structure Spot (V : Pair → ℝ) : Prop where
  meas : Measurable V
  top : ∀ᵐ q ∂law, ∀ v, v ≠ V q → B q v - v^2/4 < B q (V q) - V q^2/4

theorem theta_pos (hb0 : b ≠ 0) {x : ℝ} (hx : 0 < line b x) : 0 < theta (line b) x := by
  unfold theta; rw [line_deriv]
  have := sq_pos_of_ne_zero hb0
  positivity

theorem theta_cube (hb0 : b ≠ 0) {x : ℝ} (hx : 0 < line b x) :
    theta (line b) x^3 = b^2 / line b x := by
  unfold theta; rw [line_deriv, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- **One cut alone errs by V natural lengths.** Let all cuts but the inner cut j be held fixed.
The process then has almost surely exactly one highest point, and it has the law of V/θ, where
θ = (f'²/f)^(1/3) at the cut j/k. The law of V does not depend on b, k or j. -/
theorem one_cut {V : Pair → ℝ} (hV : Spot V) (hb0 : b ≠ 0) (hb : |b| < 2)
    {j : Fin (k+1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last k) :
    ∃ U : Paths k → ℝ, Measurable U ∧
      (∀ᵐ p ∂paths k, ∀ x, x ≠ U p →
        cutPath b k p (Pi.single j x) < cutPath b k p (Pi.single j (U p))) ∧
      IdentDistrib U (fun q => V q / theta (line b) (even k j)) (paths k) law := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    subst h; exact h0 (Subsingleton.elim (α := Fin 1) _ _)
  have hf := line_pos hb hk j
  set c := line b (even k j)
  have ht : 0 < theta (line b) (even k j) := theta_pos hb0 hf
  have h3 : theta (line b) (even k j)^3 = b^2/c := theta_cube hb0 hf
  set θ := theta (line b) (even k j)
  have hs := stretch_law (one_div_pos.2 ht)
  have hp := hs.comp (eval_mp (k := k) j)
  let U : Paths k → ℝ := fun p => V (stretch (1/θ) (p j)) / θ
  have hU : Measurable U := (hV.meas.comp hp.measurable).div_const _
  refine ⟨U, hU, ?_, hU.aemeasurable, (hV.meas.div_const _).aemeasurable, ?_⟩
  · filter_upwards [hp.quasiMeasurePreserving.ae hV.top] with p h x hx
    have hB (y : ℝ) : B (stretch (1/θ) (p j)) (θ*y) - (θ*y)^2/4 =
        √θ/√c * cutPath b k p (Pi.single j y) := by
      have e : √θ * |b| = θ^2 * √c := by
        refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hf.le, sq_abs]
        have : b^2 = θ^3*c := by rw [h3, div_mul_cancel₀ _ hf.ne']
        rw [this]; ring
      rw [single_path h0 h1, B_stretch (one_div_pos.2 ht), ← mul_assoc, one_div_mul_cancel ht.ne',
        one_mul, one_div, Real.sqrt_inv, div_inv_eq_mul]
      have hc : 0 < √c := Real.sqrt_pos.2 hf
      change _ = √θ/√c * (√c * B (p j) y - |b|/4*y^2)
      field_simp
      linear_combination (y^2) * e
    have h4 : V (stretch (1/θ) (p j)) = θ * U p := by simp only [U]; field_simp
    have h5 := h (θ*x) (by
      change θ*x ≠ V (stretch (1/θ) (p j))
      rw [h4]; exact fun e => hx (mul_left_cancel₀ ht.ne' e))
    change _ < B (stretch (1/θ) (p j)) (V (stretch (1/θ) (p j))) -
      V (stretch (1/θ) (p j))^2/4 at h5
    change B (stretch (1/θ) (p j)) (θ*x) - _ < _ at h5
    rw [h4, hB, hB] at h5
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  · change Measure.map ((fun q => V q / θ) ∘ (stretch (1/θ) ∘ fun p : Paths k => p j)) _ = _
    rw [← Measure.map_map (hV.meas.div_const _) hp.measurable, hp.map_eq]

/-- **Two bins: the error of the cut in natural lengths has one limit law for every slope.** -/
theorem two_bins {V : Pair → ℝ} (hV : Spot V) (hb0 : b ≠ 0) (hb : |b| < 2) (hw : 0 < w)
    (hw' : w < 1/2) {o : ℕ → ℝ} {T : ∀ n, (Fin n → ℝ) → Fin 3 → ℝ}
    (ho : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * o n) atTop (𝓝 0))
    (hT : ∀ n, Fits w (o n) (T n)) :
    haveI := (line_dens hb).prob
    TendstoInDistribution (fun (n : ℕ) X => (T n X 1 - 1/2) / natLen (line b) n (1/2)) atTop V
      (fun n => sampleLaw (line b) n) law := by
  have := (line_dens hb).prob
  obtain ⟨-, U, hm, hU, h⟩ := linear_cuts (k := 2) hb0 hb le_rfl hw (by exact_mod_cast hw')
  have h0 : (1 : Fin 3) ≠ 0 := by decide
  have h1 : (1 : Fin 3) ≠ Fin.last 2 := by decide
  obtain ⟨U', hm', hU', hd⟩ := one_cut (k := 2) hV hb0 hb h0 h1
  have he : (1/2:ℝ) = even 2 1 := by norm_num [even]
  have hθ := theta_pos hb0 (line_pos hb two_pos (1 : Fin 3))
  rw [← he] at hd hθ
  set θ := theta (line b) (1/2)
  have hlim := (h o T ho hT).continuous_comp (g := fun u : Fin 3 → ℝ => θ * u 1) (by fun_prop)
  have hae : (fun p => U p 1) =ᵐ[paths 2] U' := by
    filter_upwards [hU, hU'] with p h2 h3
    by_contra hne
    have h4 := h3 _ hne
    have hs : Pi.single 1 (U p 1) = U p := by
      funext j
      fin_cases j
      · simpa using h2.moves.1.symm
      · simp
      · simpa using h2.moves.2.symm
    rw [hs] at h4
    exact absurd (h2.le (single_moves h0 h1 (U' p))) (not_le.2 h4)
  have hid : IdentDistrib (fun p => θ * U p 1) V (paths 2) law := by
    have h5 := hd.comp (u := fun x => θ * x) (by fun_prop)
    have e : (fun x => θ * x) ∘ (fun q => V q / θ) = V := by
      funext q; simp only [Function.comp]; field_simp
    rw [e] at h5
    refine IdentDistrib.trans (IdentDistrib.of_ae_eq (by fun_prop) ?_) h5
    filter_upwards [hae] with p hp
    simp only [Function.comp, ← hp]
  refine (law_limit hlim hid).congr (fun n => ae_of_all _ fun X => ?_) (ae_eq_refl _)
  simp only [Function.comp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← he, natLen]
  rw [div_div_eq_mul_div, div_one]
  ring

end OracleCount.FactorFour.FixedLink

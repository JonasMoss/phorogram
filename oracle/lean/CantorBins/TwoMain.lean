module

public import CantorBins.SlowTower
public import CantorBins.StairMain
public import TameBins.LinksUnit
import Mathlib.Tactic

/-!
# A density with slope zero on most of [0,1], and two limits of its counts

`cantor` collects all properties of one density. The requirement for a stage with a positive slope
is the normal limit with the variance `limitVar`, and one number of bins with high probability. The
requirement for a stage with many flat intervals is the normal limit with the variance `mixedVar`.
`slow_slope` and `two_limits` are parts of it.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins
open TameBins

variable {h : ℝ → ℝ} {f : ℝ → ℝ}

theorem Around.near {δ δ' : ℝ} {g : ℝ → ℝ} (hf : Around g δ f) (hm : StrictMonoOn f (Icc 0 1))
    (hd : δ ≤ δ') : Stair.NearTo g δ' f :=
  ⟨hf.density, hf.domain, hm, (hf.mono hd).close⟩

/-- A positive slope gives one number of bins with high probability. -/
theorem one_number_dens (hh : Nice h) (hp : ∀ x, 0 < h x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 - ε ≤ (samples (dens h) n).real
      {X | least (dens h) (Icc 0 1) X = greatest (dens h) (Icc 0 1) X} := by
  obtain ⟨C, c, hc, h1⟩ := unique_dens hh.slope hh.smooth hp
  have hd := hh.slope.density
  have hD := isDomain_dens h
  have h2 : Tendsto (fun n : ℕ => C * Real.exp (-(c * (n : ℝ) ^ (1 / 6 : ℝ)))) atTop (𝓝 0) := by
    have h3 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul C
  filter_upwards [h2.eventually_le_const hε] with n hn
  have := hd.prob_samples n
  have hm : NullMeasurableSet {X : Fin n → ℝ | least (dens h) (Icc 0 1) X =
      greatest (dens h) (Icc 0 1) X} (samples (dens h) n) :=
    nullMeasurableSet_eq_fun (aemeasurable_least hd hD n) (aemeasurable_greatest hd hD n)
  have h3 := probReal_compl_eq_one_sub₀ hm
  have h4 : (samples (dens h) n).real {X : Fin n → ℝ | least (dens h) (Icc 0 1) X =
      greatest (dens h) (Icc 0 1) X}ᶜ ≤
      (samples (dens h) n).real {X | ¬ ∃! s, FreeCuts.IsOptimal (dens h) X s} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_mem hd hD n] with X hX h5 h6
    refine h5 ?_
    obtain ⟨s, hs, hu⟩ := h6
    have h7 : best (dens h) (Icc 0 1) X = {contents s} := by
      rw [best_unit hh.slope.isDensity hX, ← image_singleton]
      congr 1
      exact eq_singleton_iff_unique_mem.2 ⟨hs, hu⟩
    change least _ _ X = greatest _ _ X
    rw [least, greatest, h7]; simp
  linarith [h1 n]

/-- The requirement for a stage with a positive slope. -/
def Smooth (K : ℕ) (f : ℝ → ℝ) : Prop := StrictMonoOn f (Icc 0 1) → ∃ n : ℕ, K ≤ n ∧
  Stair.Close (1 / (K + 1)) limitVar f n ∧
    1 - 1 / ((K : ℝ) + 1) ≤ (samples f n).real {X | least f (Icc 0 1) X = greatest f (Icc 0 1) X}

theorem smooth_near (K : ℕ) (hh : Nice h) (hp : ∀ x, 0 < h x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around (dens h) δ f → Smooth K f := by
  have hd := hh.slope.density
  have hD := isDomain_dens h
  have hK : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  have h1 := Stair.no_steps (shape_dens hh.slope hh.smooth hh.germs) hD ⟨_, hh.slope.le_two⟩
    (fun S hS => by
      obtain ⟨x, hx⟩ := hS.nonempty
      exact (hp x).ne' (flat_zero hh.slope hS x hx).2) hK
  obtain ⟨n, ⟨δ, h0, -, h2⟩, h3, h4⟩ :=
    (h1.and ((one_number_dens hh hp (half_pos hK)).and (eventually_ge_atTop K))).exists
  obtain ⟨δ', h0', h5⟩ := one_number hd hD n (half_pos hK)
  refine ⟨min δ δ', lt_min h0 h0', fun f hf hm => ⟨n, h4, h2 f (hf.near hm (min_le_left _ _)), ?_⟩⟩
  linarith [h5 f (hf.mono (min_le_right _ _))]

/-- The requirement for a stage with flat intervals. -/
def Steps (K : ℕ) (t f : ℝ → ℝ) : Prop := (∀ x ∈ Icc (0 : ℝ) 1, |f x - dens t x| ≤ 1 / (K + 1)) ∧
  (StrictMonoOn f (Icc 0 1) → ∃ n : ℕ, K ≤ n ∧
    Stair.Close (1 / (K + 1)) (mixedVar (slopeMass (dens t))) f n)

/-- A flat interval has a small probability if the slope is zero on short intervals only. -/
theorem flat_small (hh : Nice h) {r : ℝ} (hs : Short r h) {S : Set ℝ} (hS : IsFlat (dens h) S) :
    (law (dens h)).real S ≤ 3 / 2 * r := by
  have h0 := flat_zero hh.slope hS
  have key : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y - x ≤ r := fun x hx y hy _ =>
    (hs x y (h0 x hx).1.1 (h0 y hy).1.2 fun z hz => (h0 z (hS.interval.out hx hy hz)).2).le
  obtain ⟨x, hx⟩ := hS.nonempty
  have hr : 0 ≤ r := by simpa using key x hx x hx le_rfl
  refine (hh.slope.law_le hS.isOpen.measurableSet fun x hx => (h0 x hx).1).trans ?_
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hr ?_) (by norm_num)
  refine (Real.volume_le_diam S).trans (Metric.ediam_le fun x hx y hy => ?_)
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, abs_le]
  rcases le_total x y with h1 | h1
  · constructor <;> linarith [key x hx y hy h1]
  · constructor <;> linarith [key y hy x hx h1]

theorem steps_near (K : ℕ) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / (K + 1) ∧ ∀ t, Nice t → Short r t →
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around (dens t) δ f → Steps K t f := by
  have hK : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  obtain ⟨ρ, hρ, h1⟩ := Stair.staircase hK
  refine ⟨min (1 / (K + 1)) (ρ / 2), by positivity, min_le_left _ _, fun t ht hs => ?_⟩
  have hS := shape_dens ht.slope ht.smooth ht.germs
  obtain ⟨m, J, hJ⟩ := exists_flats hS
  have h2 := h1 (dens t) m J hS (isDomain_dens t) ⟨_, ht.slope.le_two⟩ hJ fun k =>
    (flat_small ht hs (hJ.flat k)).trans (by linarith [min_le_right (1 / ((K : ℝ) + 1)) (ρ / 2)])
  obtain ⟨n, ⟨δ, h0, -, h3⟩, h4⟩ := (h2.and (eventually_ge_atTop K)).exists
  exact ⟨min δ (1 / (K + 1)), lt_min h0 hK, fun f hf => ⟨(hf.mono (min_le_right _ _)).close,
    fun hm => ⟨n, h4, h3 f (hf.near hm (min_le_left _ _))⟩⟩⟩

/-- **One density with all properties.** -/
theorem cantor {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) : ∃ f, NearOne η f ∧
    StrictMonoOn f (Icc 0 1) ∧ ContDiffOn ℝ 1 f (Icc 0 1) ∧ slopeMass f ≤ η ∧
    (∃ N : ℕ → ℕ, StrictMono N ∧ NormalAlong N limitVar f ∧
      Tendsto (fun j => (samples f (N j)).real
        {X | least f (Icc 0 1) X = greatest f (Icc 0 1) X}) atTop (𝓝 1)) ∧
    ∃ N' : ℕ → ℕ, StrictMono N' ∧ NormalAlong N' (mixedVar (slopeMass f)) f := by
  choose r hr0 hr hsteps using steps_near
  obtain ⟨g, sg, gB, hpos, hvol, hQ, t, ht⟩ := tower (B := η / 2) (θ := η / 2) (r := r)
    (Q := Smooth) (Q' := Steps) (by linarith) (by linarith) (by linarith) (by linarith) hr0 hr
    (fun K h hh hp => smooth_near K hh hp) fun K t ht hs => hsteps K t ht hs
  have hd := sg.density
  have hD := isDomain_dens g
  have hm := sg.strictMono hpos
  have e0 (j : ℕ) : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  have e1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have sub {n : ℕ → ℕ} (hn : ∀ K, K ≤ n K) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (n ∘ φ) :=
    strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hn tendsto_id)
  refine ⟨dens g, ⟨hd, hD, fun x hx => (sg.near gB hx).trans (by linarith)⟩, hm, sg.contDiffOn,
    sg.slopeMass_le.trans (by linarith), ?_, ?_⟩
  · choose n hn hc hu using fun K => hQ K hm
    obtain ⟨φ, h2, h3⟩ := sub hn
    refine ⟨n ∘ φ, h3, Stair.normalAlong_of_stage hd hD (fun j => e0 (φ j))
      (e1.comp h2.tendsto_atTop) tendsto_const_nhds fun j => hc (φ j), ?_⟩
    have h4 : Tendsto (fun j => 1 - 1 / ((φ j : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (e1.comp h2.tendsto_atTop).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds (fun j => hu (φ j))
      fun j => ?_
    have := hd.prob_samples ((n ∘ φ) j)
    exact measureReal_le_one
  · choose n hn hc using fun K => (ht K).2.2.1.2 hm
    obtain ⟨φ, h2, h3⟩ := sub hn
    -- the slope masses of the stages converge
    have h4 : Tendsto (fun K => slopeMass (dens (t K))) atTop (𝓝 (slopeMass (dens g))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h5 : Tendsto (fun K : ℕ => 1 / ((K : ℝ) + 1) +
          3 / 2 * (η / 2 * (1 / 2) ^ (K + 2))) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).comp (tendsto_add_atTop_nat 2)
        simpa using e1.add ((this.const_mul (η / 2)).const_mul (3 / 2))
      refine squeeze_zero (fun _ => dist_nonneg) (fun K => ?_) h5
      obtain ⟨nt, -, ⟨hcl, -⟩, v1, v2⟩ := ht K
      have a1 := slopeMass_close sg nt.slope hcl
      have a2 := slopeMass_close nt.slope sg fun x hx => (abs_sub_comm _ _).trans_le (hcl x hx)
      have v3 : volume.real {x ∈ Icc (0 : ℝ) 1 | g x = 0 ∧ t K x ≠ 0} ≤
          η / 2 * (1 / 2) ^ (K + 2) := v2.trans' (unit_mono fun x _ hx => ⟨hx.2, hx.1⟩)
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    exact ⟨n ∘ φ, h3, Stair.normalAlong_of_stage hd hD (fun j => e0 (φ j))
      (e1.comp h2.tendsto_atTop)
      (((Stair.continuous_mixedVar.tendsto _).comp h4).comp h2.tendsto_atTop) fun j => hc (φ j)⟩

/-- **`SlowSlope` holds.** -/
theorem slow_slope : SlowSlope := fun _ h0 h1 => by
  obtain ⟨f, a, b, c, d, h, -⟩ := cantor h0 h1
  exact ⟨f, a, b, c, d, h⟩

/-- **`TwoLimits` holds.** -/
theorem two_limits : TwoLimits := fun _ h0 h1 => by
  obtain ⟨f, a, b, c, d, ⟨N, h2, h3, -⟩, N', h4, h5⟩ := cantor h0 h1
  exact ⟨f, a, b, c, d, N, N', h2, h4, h3, h5⟩

end CantorBins

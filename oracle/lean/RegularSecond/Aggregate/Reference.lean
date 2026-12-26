module

public import RegularSecond.Aggregate.Sample

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

def energy (f : ℝ → ℝ) : ℝ := ∫ x, f x ^ 2 ∂unitVol

theorem pilot_close (hf : UnitDensity f f') {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in typical f, sqDist (splinePilot (cells d.n 1) d.X) f ≤ ε := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  change Likely f fun n X => sqDist (splinePilot (cells n 1) X) f ≤ ε
  have hC := h.pos
  have lim := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_measure_of_le (u := fun n : ℕ => (C+8) * (n:ℝ)^(-(3/4) : ℝ) / ε)
    (by simpa using (lim.const_mul (C+8)).div_const ε) ?_
  filter_upwards [cells_ord one_pos, eventually_ge_atTop 1] with n ⟨hj, hu, hi⟩ hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have := hf.toUnitH1.isProbability_sample n
  set J := cells n 1
  obtain ⟨ha, hb⟩ := pilot_risk hf.toUnitH1 h hp hn hj
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun X =>
    sqDist_nonneg (splinePilot J X) f) ha ε
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono (s₂ := {x | ε ≤ sqDist (splinePilot J x) f}) fun X hX => (not_le.mp hX).le).trans ?_)
  rw [le_div_iff₀ he, mul_comm]
  refine hm.trans (hb.trans ?_)
  change C / (J:ℝ)^3 + 4 * J / n ≤ _
  have hi' : (J:ℝ)⁻¹ ≤ (n:ℝ)^(-(1/4) : ℝ) := by simpa [J, cells] using hi.2
  have hu' : (J:ℝ) ≤ 2 * (n:ℝ)^(1/4 : ℝ) := by simpa [J,cells, one_add_one_eq_two] using hu.2
  rw [div_eq_mul_inv, ← inv_pow]
  calc _ ≤ C * ((n:ℝ)^(-(1/4) : ℝ))^3 + 4 * (2 * (n:ℝ)^(1/4 : ℝ)) / n := by gcongr
       _ = _ := by
        rw [← rpow_mul_natCast hn'.le, div_eq_mul_inv (4 * _) (n:ℝ), ← rpow_neg_one (n:ℝ), mul_assoc 4,
          mul_assoc 2, ← rpow_add hn']
        norm_num
        ring

theorem empirical_square {J : ℕ} (hj : 0 < J) (d : Draw) :
    emp d (splinePilot J d.X) = energy (splinePilot J d.X) := by
  let g := splinePilot J d.X
  have hg : MemLp g 2 unitVol := by unfold g; rw [pilot_eq]; exact hatSum_memLp _ _
  have ih (i : Fin d.n) : Integrable (fun x => hatKernel J x (d.X i) * g x) unitVol :=
    (hatSum_memLp J _).integrable_mul hg
  have eq (i : Fin d.n) : ∫ x, hatKernel J x (d.X i) * g x ∂unitVol = g (d.X i) := by
    simp_rw [hatKernel_symm J _ (d.X i)]
    rw [← ii_eq]
    unfold g
    rw [pilot_eq]
    exact kerOp_hatSum hj _ _
  change (∑ i, g (d.X i)) / d.n = ∫ x, g x ^ 2 ∂unitVol
  have ex (x) : g x ^ 2 = (∑ i, hatKernel J x (d.X i) * g x) / d.n := by
    rw [← Finset.sum_mul, sq]
    unfold g splinePilot linPilot
    ring
  simp_rw [ex]
  rw [integral_div, integral_finsetSum _ (fun i _ => ih i)]
  simp_rw [eq]

theorem energy_lower {g : ℝ → ℝ} (hf : MemLp f 2 unitVol) (hg : MemLp g 2 unitVol)
    {a : ℝ} (ha : 0 < a) :
    a * (energy f - energy g) ≤ a^2 * energy f + sqDist g f := by
  have hi : Integrable (fun x => (g x-f x)^2) unitVol := (hg.sub hf).integrable_sq
  unfold energy sqDist
  rw [ii_eq, ← integral_sub hf.integrable_sq hg.integrable_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hf.integrable_sq.const_mul _) hi]
  refine integral_mono ((hf.integrable_sq.sub hg.integrable_sq).const_mul _)
    ((hf.integrable_sq.const_mul _).add (hg.sub hf).integrable_sq) fun x => ?_
  nlinarith [sq_nonneg (a*f x + (g x-f x)), mul_nonneg ha.le (sq_nonneg (g x-f x))]


def W (d : Draw) := ∑ c ∈ resolutions, globalWeight d.n d.X c

theorem wpos (d : Draw) : 0 < W d := by
  have h1 : (1:ℝ) ∈ resolutions := by simp [resolutions]
  have hm : 0 < (resolutions.filter fun x => cells d.n x = cells d.n 1).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩
  exact Finset.sum_pos' (fun i _ => by unfold globalWeight; dsimp; positivity)
    ⟨1, h1, div_pos (exp_pos _) (by exact_mod_cast hm)⟩

private theorem logit {n J tr q E b : ℝ} (hn : 2 ≤ n) (hq : 0 ≤ q)
    (ht : tr ≤ 4 * J) (hj : 0 ≤ J) (he : 18 * J ≤ n * b)
    (h : E + b ≤ q - 1) :
    n * E / 4 ≤ -(n * ((2*tr - (n+1)*q)/(n-1) + 1) + 2*min J (2*n^(1/4 : ℝ))) / 4 := by
  have ht' : n * ((2*tr - (n+1)*q)/(n-1)) ≤ 16*J - n*q := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < n-1)]
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ n by linarith)]
  linarith [min_le_left J (2*n^(1/4 : ℝ)), mul_le_mul_of_nonneg_left h (show 0 ≤ n by linarith)]

/-- Any fixed exponent strictly below the population reference is eventually attained. -/
theorem reference_on {l : Filter Draw} (hs : Tendsto Draw.n l atTop)
    (hin : ∀ᶠ d in l, Inside d.X)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in l, sqDist (splinePilot (cells d.n 1) d.X) f ≤ ε)
    (hf : UnitDensity f f') {E : ℝ} (he : E < energy f - 1) :
    ∀ᶠ d in l, exp (N d * E / 4) ≤ resolutions.card * W d := by
  have hgrows : Tendsto N l atTop := tendsto_natCast_atTop_atTop.comp hs
  have hv : Tendsto (fun d => N d ^ (-(3/4):ℝ)) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/4)).comp hgrows
  let b := (energy f - 1 - E) / 3
  have hb : 0 < b := by unfold b; linarith
  have he0 : 0 ≤ energy f := integral_nonneg fun _ => sq_nonneg _
  let a := b / (energy f + 1)
  have ha : 0 < a := by unfold a; positivity
  have hae : a * energy f ≤ b := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [hin, hclose _ (mul_pos ha hb),
    hs.eventually (cells_ord one_pos), hgrows.eventually (eventually_ge_atTop 2),
    hv.eventually
      (gt_mem_nhds (show 0 < b/36 by positivity))] with d hx hdist hJ hn hsmall
  let J := cells d.n 1
  have hj : 0 < J := hJ.1
  have hn0 : 0 < N d := by linarith
  have hjb : 18 * (J:ℝ) ≤ N d * b := by
    have hu : (J:ℝ) ≤ 2 * N d ^ (1/4 : ℝ) := by
      simpa [J,cells,N,one_add_one_eq_two] using hJ.2.1.2
    have heq : N d * N d ^ (-(3/4) : ℝ) = N d ^ (1/4 : ℝ) := by
      rw [← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
    have := mul_le_mul_of_nonneg_left hsmall.le hn0.le
    linarith
  have hg : MemLp (splinePilot J d.X) 2 unitVol := by rw [pilot_eq]; exact hatSum_memLp _ _
  have hq := energy_lower (hf.toUnitH1.memLp.restrict _) hg ha
  have hl : E + b ≤ emp d (splinePilot J d.X) - 1 := by
    rw [empirical_square hj]
    change sqDist (splinePilot J d.X) f ≤ a * b at hdist
    have : E + 1 + 3 * b = energy f := by unfold b; ring
    apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonneg_left hae ha.le, congrArg (fun y => a * y) this]
  have ht : (∑ i, hatKernel J (d.X i) (d.X i)) / N d ≤ 4 * J := by
    rw [div_le_iff₀ hn0, mul_comm]
    simpa [N] using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      hatKernel_diag_le hj (Ioc_subset_Icc_self (hx i)))
  have h1 : (1:ℝ) ∈ resolutions := by simp [resolutions]
  let M := resolutions.filter fun x => cells d.n x = J
  have hM : (0:ℝ) < M.card := by
    exact_mod_cast (show 0 < M.card from Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩)
  have hw : globalWeight d.n d.X 1 ≤ W d := Finset.single_le_sum
    (fun i _ => by unfold globalWeight; dsimp; positivity) h1
  calc _ ≤ (M.card : ℝ) * globalWeight d.n d.X 1 := by
        have h0 : 0 ≤ emp d (splinePilot J d.X) := by
          rw [empirical_square hj]; exact integral_nonneg fun _ => sq_nonneg _
        have hh := Real.exp_le_exp.mpr (logit hn h0 ht (by positivity) hjb hl)
        unfold globalWeight
        dsimp only
        rw [mul_div_cancel₀ _ hM.ne']
        exact hh
       _ ≤ _ := mul_le_mul (by exact_mod_cast Finset.card_filter_le _ _) hw
          (by unfold globalWeight; dsimp; positivity) (by positivity)

theorem reference (hf : UnitDensity f f') {E : ℝ} (he : E < energy f - 1) :
    ∀ᶠ d in typical f, exp (N d * E / 4) ≤ resolutions.card * W d := by
  exact reference_on (sizes f) (inside hf.toUnitH1) (fun _ => pilot_close hf) hf he

end OracleCount.RegularSecond.Aggregate

module

public import TwoNormal.JoinTools
import Mathlib.Tactic

/-!
# The number of bins in the flat intervals

`flatCount`: with a knot near the bump the bins on both sides are the crossings of the two short
chords, and without one they are the crossings of the long chord. By `Decision` and `NoTie` the data
tell which case it is, so the number of bins is `pinNo`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open TameBins.FlatPiece (smp num ups lam)
open FreeCuts (Knot)
open OracleCount (iidLaw)

variable {h g : ℝ → ℝ} {n K : ℕ} {J : Fin K → Set ℝ}

/-! ## The scales -/

theorem tendsto_θ : Tendsto θ atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (h1.inv_tendsto_atTop).congr fun n => (one_div _).symm

theorem θ_pos (hn : 1 < n) : 0 < θ n := by
  have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  unfold θ; positivity

/-- The zone around the bump becomes small. -/
theorem reach_small {p : ℝ} (hp : 0 < p) : ∀ᶠ n : ℕ in atTop, 0 < reach n p ∧ reach n p < 1 / 2 := by
  have h1 : Tendsto (fun n : ℕ => reach n p) atTop (𝓝 0) := by
    have h2 := (tendsto_θ.rpow_const (p := 1 / 4) (.inr (by norm_num))).div_const p
    simpa [reach, Real.zero_rpow] using h2
  filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_gt_atTop 1] with n h3 h4
  have := θ_pos h4
  exact ⟨by unfold reach; positivity, h3⟩

theorem sqrt_large (B : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, B ≤ η * √n := by
  have h1 : Tendsto (fun n : ℕ => η * √n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη
  exact h1.eventually_ge_atTop B

/-! ## The flat intervals -/

/-- The ends of a flat interval do not matter for a law with a density. -/
theorem real_ico {S : Set ℝ} (hS : S = Ioo (sInf S) (sSup S)) :
    (law g).real (Ico (sInf S) (sSup S)) = (law g).real S := by
  have hac : law g ≪ volume := withDensity_absolutelyContinuous _ _
  have h1 : Ioo (sInf S) (sSup S) =ᵐ[law g] Ico (sInf S) (sSup S) :=
    hac.ae_le Ioo_ae_eq_Ico
  rw [← measureReal_congr h1, ← hS]

/-- The probability of a flat interval, and its ends. -/
theorem flat_facts (hh : Level h) (hJ : Flats h J) (k : Fin K) :
    0 < (law h).real (J k) ∧ (law h).real (J k) ≤ 1 ∧ sInf (J k) < sSup (J k) ∧
      J k = Ioo (sInf (J k)) (sSup (J k)) := by
  have hd := hh.shape.density
  have := hd.prob
  obtain ⟨c, -, h1, h2, -⟩ := (hJ.flat k).shape hd
  exact ⟨(FlatPiece.flat_ends hd (hJ.flat k)).1, measureReal_le_one, h1, h2⟩

/-- A number below finitely many positive numbers. -/
theorem exists_below (γ : Fin K → ℝ) (hγ : ∀ k, 0 < γ k) : ∃ c, 0 < c ∧ ∀ k, c ≤ γ k := by
  have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ k, c ≤ γ k := eventually_all.2 fun k =>
    (eventually_lt_nhds (hγ k)).filter_mono nhdsWithin_le_nhds |>.mono fun x hx => le_of_lt hx
  obtain ⟨c, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨c, h3, h2⟩

/-- **No tie**, for the sample from the density with bumps. -/
theorem noTie (hT : NoTie) (hB : Bumped) (hh : Level h) (hJ : Flats h J) {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ Usually h J η fun n X _ S p =>
      γ < |4 * tilt n p (part S X) ^ 2 - relief n p (part S X)| := by
  set ζ := η / (K + 1) / 2 with hζ
  have z0 : 0 < ζ := by positivity
  set A := √(1 / ζ)
  have hA : 0 < A := by positivity
  have hA2 : 1 / A ^ 2 = ζ := by rw [Real.sq_sqrt (by positivity)]; simp
  choose γ hγ hE using fun k => hT _ A ζ (flat_facts hh hJ k).1 (flat_facts hh hJ k).2.1 z0
  obtain ⟨c, c0, hc⟩ := exists_below γ hγ
  refine ⟨c, c0, usually_of_each hη.le fun k => ?_⟩
  obtain ⟨-, -, C, hC⟩ := hB h K J hh hJ
  filter_upwards [hE k, hC, eventually_gt_atTop 0] with n h1 ⟨h2, h3, _, h4⟩ hn
  obtain ⟨hP, hR⟩ := h4 k
  have hd := h3.density
  have := hd.prob
  set p := (law h).real (J k)
  have e : (law (bumped h J n)).real (Ico (sInf (J k)) (sSup (J k))) = p :=
    (real_ico (flat_facts hh hJ k).2.2.2).trans (h3.mass k)
  let T (m : ℕ) : Set (Fin m → ℝ) := {Y | |(m : ℝ) - n * p| ≤ A * √n ∧
    |4 * tilt n p Y ^ 2 - relief n p Y| ≤ γ k}
  obtain ⟨S, m1, m2, m3⟩ := split_event hR (T := T) (η := ζ) fun m => by
    by_cases hm : |(m : ℝ) - n * p| ≤ A * √n
    · simpa [T, hm] using h1 m hm
    · simp [T, hm, z0.le]
  have h5 := num_far hd (sInf (J k)) (sSup (J k)) hn hA
  rw [hA2, e] at h5
  set F := {X : Fin n → ℝ | A * √n ≤ |(num (sInf (J k)) (sSup (J k)) X : ℝ) - n * p|}
  have h6 : (samples (bumped h J n) n).real (toMeasurable (samples (bumped h J n) n) F) ≤ ζ := by
    rw [measureReal_def, measure_toMeasurable]; exact h5
  have h7 : ζ + ζ = η / (K + 1) := by rw [hζ]; ring
  refine ⟨S ∪ toMeasurable (samples (bumped h J n) n) F, m1.union (measurableSet_toMeasurable _ _),
    ((measureReal_union_le _ _).trans (add_le_add m2 h6)).trans h7.le, fun X hX _ => ?_⟩
  have a1 := m3 X fun h => hX (.inl h)
  have a2 : ¬ A * √n ≤ |(num (sInf (J k)) (sSup (J k)) X : ℝ) - n * p| := fun h =>
    hX (.inr (subset_toMeasurable _ _ h))
  by_contra h6
  exact a1 ⟨(not_le.1 a2).le, (not_lt.1 h6).trans (hc k)⟩

theorem Follows.mono {α β e e' : ℝ} {v : ℝ → ℝ} {s : List Knot} (h : Follows n α β e v s)
    (he : e ≤ e') : Follows n α β e' v s := by
  obtain ⟨h1, t₁, t₂, h2⟩ := h
  refine ⟨h1.imp_right fun ⟨r, d, a1, a2, a3⟩ => ⟨r, d, a1.trans he, a2.trans he, a3⟩, t₁, t₂,
    fun a b x1 x2 x3 x4 x5 => ?_⟩
  obtain ⟨r, d, a1, a2, a3⟩ := h2 a b x1 x2 x3 x4 x5
  exact ⟨r, d, a1.trans he, a2.trans he, a3⟩

/-- **The number of bins in the flat intervals.** -/
theorem flatCount (hF : FlatFew) (hL : FlatLines) (hD : Decision) (hT : NoTie) (hC : LineCount)
    (hB : Bumped) : FlatCount := by
  intro h K J hh hJ C η hη
  set ζ := η / 8 with hζ
  have z0 : 0 < ζ := by positivity
  obtain ⟨γ, g0, u1⟩ := hC h K J hh hJ ζ z0
  obtain ⟨c, c0, u2⟩ := noTie hT hB hh hJ z0
  have u3 := hL h K J hh hJ (min γ ζ) (by positivity)
  have u4 := hD h K J hh hJ (min c ζ) (by positivity)
  have u5 := (hF h K J hh hJ).2 ζ z0
  have hr : ∀ᶠ n : ℕ in atTop, ∀ k, 0 < reach n ((law h).real (J k)) ∧
      reach n ((law h).real (J k)) < 1 / 2 :=
    eventually_all.2 fun k => reach_small (flat_facts hh hJ k).1
  refine ((((u1.and u2).and u3).and u4).and u5).mono (by
    linarith [min_le_right γ ζ, min_le_right c ζ]) ?_
  filter_upwards [hr, sqrt_large (2 * C + 2) (show 0 < η / 2 by positivity)]
    with n h1 h2 X s hs k ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ hN
  obtain ⟨r0, r1⟩ := h1 k
  obtain ⟨-, -, hJ1, -⟩ := flat_facts hh hJ k
  obtain ⟨b1, b2, b3, b4⟩ := a1 C hN
  set p := (law h).real (J k)
  set Y := part (J k) X
  have hst : Steps s := (Gap.isCore_iff.1 hs.1).2.1
  have hw := sub_pos.2 hJ1
  have x1 : sInf (J k) ≤ zoneL (J k) n p := by unfold zoneL; nlinarith
  have x2 : zoneL (J k) n p < zoneR (J k) n p := by unfold zoneL zoneR; nlinarith
  have x3 : zoneR (J k) n p ≤ sSup (J k) := by unfold zoneR; nlinarith
  obtain ⟨y1, y2⟩ := inside_three hst x1 x2 x3
  have y1 : (Rest.inside (Icc (sInf (J k)) (zoneL (J k) n p)) s : ℝ) +
    Rest.inside (Icc (zoneR (J k) n p) (sSup (J k))) s ≤ Rest.inside (shut (J k)) s := by
      exact_mod_cast y1
  have y2 : (Rest.inside (shut (J k)) s : ℝ) ≤
    Rest.inside (Icc (sInf (J k)) (zoneL (J k) n p)) s +
      Rest.inside (Icc (zoneL (J k) n p) (zoneR (J k) n p)) s +
        Rest.inside (Icc (zoneR (J k) n p) (sSup (J k))) s + 2 := by exact_mod_cast y2
  have hγ : min γ ζ * √n ≤ γ * √n := by gcongr; exact min_le_left _ _
  have hmin := min_le_left c ζ
  have key {l r : ℕ} (hl : |(Rest.inside (Icc (sInf (J k)) (zoneL (J k) n p)) s : ℝ) - l| ≤
      ζ * √n + C) (hr : |(Rest.inside (Icc (zoneR (J k) n p) (sSup (J k))) s : ℝ) - r| ≤
      ζ * √n + C) : |(Rest.inside (shut (J k)) s : ℝ) - (l + r : ℕ)| ≤ η * √n := by
    obtain ⟨c1, c2⟩ := abs_le.1 hl
    obtain ⟨c3, c4⟩ := abs_le.1 hr
    have : ζ * √n = η * √n / 8 := by rw [hζ]; ring
    have : 0 ≤ η * √n := by positivity
    push_cast
    rw [abs_le]; constructor <;> linarith
  by_cases ht : Touches (J k) n p s
  · obtain ⟨c1, c2⟩ := a3.1 ht
    have c3 := a4.1 ht
    have c4 : 4 * tilt n p Y ^ 2 < relief n p Y := by
      by_contra c5
      rw [abs_of_nonneg (by linarith)] at a2
      linarith
    rw [pinNo, ite_eq_left c4]
    exact key (b1 (c1.mono hγ)) (b3 (c2.mono hγ))
  · obtain ⟨c1, c2⟩ := a3.2 ht
    have c3 := a4.2 ht
    have c4 : ¬ 4 * tilt n p Y ^ 2 < relief n p Y := fun c5 => by
      rw [abs_of_neg (by linarith)] at a2
      linarith
    rw [pinNo, ite_eq_right c4]
    exact key (b2 (c1.mono hγ)) (b4 (c2.mono hγ))

end TwoNormal

module

public import VarRough.BlockLaw
public import VarRough.NearCut
public import CountClt.PiecesClass
import Mathlib.Tactic

/-! # The probability of a cut where the density is nearly linear

`near_cutter`: let f be close to lines of slope κ with k₀ ≤ |κ| ≤ K₀, seen from the points of a
block, up to a fixed distance h. Then, with a probability bounded below, the block has a cut as soon
as its guards hold. The event and the position of the cut depend on the data in the block only.
Nothing is asked of f farther away than h, except that it is a density in H¹. The constants do not
depend on f. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open GeneralPilot OracleCount.AlmostSure SharpRisk OracleCount.CLT

/-- A good block: f lies between lo and hi, and f is close to lines of one slope. -/
structure GoodBlock (f : ℝ → ℝ) (lo hi k₀ K₀ h η : ℝ) (n : ℕ) (c d : ℝ) : Prop where
  low : ∀ x ∈ Icc c d, lo ≤ f x
  high : ∀ x ∈ Icc c d, f x ≤ hi
  line : ∃ κ, k₀ ≤ |κ| ∧ |κ| ≤ K₀ ∧ NearLine f κ h η ((n:ℝ)^(1/3:ℝ)) c d

/-- The cutter for the good blocks. -/
structure NearCutter (f : ℝ → ℝ) (lo hi k₀ K₀ h η b B p : ℝ) (G : ℝ → ℝ → Set Batch)
    (τ : ℝ → ℝ → Batch → ℝ) (n : ℕ) : Prop where
  event : ∀ c d, IsBlock n b c d → GoodBlock f lo hi k₀ K₀ h η n c d →
    MeasurableSet[countField (Ico c d)] (G c d)
  likely : ∀ c d, IsBlock n b c d → GoodBlock f lo hi k₀ K₀ h η n c d →
    p ≤ (poissonSample (densLaw f) n).real (G c d)
  own : ∀ c d, IsBlock n b c d → GoodBlock f lo hi k₀ K₀ h η n c d → ∀ w w' : Batch,
    (∀ S, MeasurableSet S → S ⊆ Ico c d → countIn S w' = countIn S w) → τ c d w' = τ c d w
  middle : ∀ c d, IsBlock n b c d → GoodBlock f lo hi k₀ K₀ h η n c d → ∀ w ∈ G c d,
    (3*c + d)/4 ≤ τ c d w ∧ τ c d w ≤ (c + 3*d)/4
  cut : ∀ c d, IsBlock n b c d → GoodBlock f lo hi k₀ K₀ h η n c d → ∀ w ∈ G c d,
    Guard f n B c d w → Splits f n w c d (τ c d w)

/-- **The probability of a cut**, for all densities in H¹ at once. -/
theorem near_cutter {lo hi k₀ K₀ B : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hk₀ : 0 < k₀) (hK₀ : k₀ ≤ K₀)
    (hB' : 0 ≤ B) : ∃ (b p η : ℝ) (G : (ℝ → ℝ) → ℕ → ℝ → ℝ → Set Batch)
      (τ : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ), 0 < b ∧ 0 < p ∧ 0 < η ∧
      ∀ h : ℝ, 0 < h → ∀ᶠ n : ℕ in atTop, ∀ f : ℝ → ℝ, Continuous f → H1Density f →
        NearCutter f lo hi k₀ K₀ h η b B p (G f n) (τ f n) n := by
  let Λ := 2/k₀
  have hΛ : 0 < Λ := by positivity
  let Λ' := Λ*K₀ + 1/4
  have hΛ' : 2 ≤ Λ' := by
    have : 2 ≤ Λ*K₀ := by
      simp only [Λ]; rw [div_mul_eq_mul_div, le_div_iff₀ hk₀]; linarith
    simp only [Λ']; linarith
  let D := Λ'^2
  have hD : 1 ≤ D := one_le_pow₀ (by linarith)
  let C₁ := 61*D
  let M := 5*D
  let ρ := 1/(22000*D)
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by unfold ρ; rw [div_le_one (by positivity)]; linarith
  have hC : 0 < C₁ := by positivity
  have hM : 0 < M := by positivity
  let K := C₁ + (M+1)/ρ + 1
  let C := rough Λ B K (ρ+Λ)
  have hC0 : 0 ≤ C := by simp only [C, rough, K]; positivity
  let m := 4*C + 1
  have hm : 1 ≤ m := by simp only [m]; linarith
  let b := 4*(2+2*m)+4
  have hb : 0 < b := by positivity
  let η := min (k₀/16) (1/(8*(Λ*(3+2*m))))
  have hη : 0 < η := by positivity
  have hη1 : Λ*(η*(3+2*m)) ≤ 1/8 := by
    have h1 : η ≤ 1/(8*(Λ*(3+2*m))) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hhi : 0 < hi := hlo.trans_le hlh
  obtain ⟨q, hq, hsp⟩ := shape_prob_unif (lo := min lo (1/2)) (hi := max hi 2) (by positivity)
    (by positivity) hΛ hC hM hρ hρ1 hρ hb
  refine ⟨b, q, η, fun f => shapeEvent (lawTime (densLaw f)) Λ C₁ M ρ ρ b,
    fun f => shapeMark (lawTime (densLaw f)) Λ C₁ M ρ ρ b, hb, hq, hη, fun h hh => ?_⟩
  have hTlim : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hsp, eventually_gt_atTop 0, hTlim.eventually_ge_atTop 1,
    hTlim.eventually_ge_atTop ((2+2*m)/h), hTlim.eventually_ge_atTop (4*b),
    hTlim.eventually_ge_atTop (4*b*hi),
    hTlim.eventually_gt_atTop (65536*C^2/((Λ*k₀)^2*h^3))]
    with n hsp hn0 hT1 hT2 hT3 hT4 hT5 f hf hd
  have := hd.prob
  have : NullSingletonClass (densLaw f) := densLaw_null
  have hn : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  -- what the shape gives in a good block
  have main (c d : ℝ) (hB : IsBlock n b c d) (hg : GoodBlock f lo hi k₀ K₀ h η n c d) :
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
        Steady μ (min lo (1/2)) (max hi 2) ∧
        (∀ S, MeasurableSet S → S ⊆ Ico c d → μ.real S = (densLaw f).real S) ∧
        ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, lawTime (densLaw f) y - lawTime (densLaw f) x =
          lawTime μ y - lawTime μ x := by
    have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := by linarith
    have hcd : c < d := by
      have h1 := hB.2.2.1
      by_contra! h2
      nlinarith [mul_nonneg hT0.le (sub_nonneg.mpr h2)]
    have hlen : d - c ≤ 2*b/(n:ℝ)^(1/3:ℝ) := by
      rw [le_div_iff₀ hT0, mul_comm]; exact hB.2.2.2
    obtain ⟨μ, i1, i2, h1, h2⟩ := exists_patch (P := densLaw f) (lo := lo) (hi := hi) hB.1 hcd
      hB.2.1 hlo (hlen.trans (by rw [div_le_iff₀ hT0]; linarith))
      ((mul_le_mul_of_nonneg_left hlen hhi.le).trans (by
        rw [mul_div_assoc', div_le_iff₀ hT0]; linarith))
      fun x y hx hxy hy => by
        rw [← time_sub hxy, densLaw_time hd (hB.1.trans hx) hxy (hy.trans hB.2.1)]
        have hI := hf.intervalIntegrable (μ := volume) x y
        have e (a : ℝ) : a*(y-x) = ∫ _ in x..y, a := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [e, e]
        exact ⟨intervalIntegral.integral_mono_on hxy (by simp) hI fun z hz =>
            hg.low z ⟨hx.trans hz.1, hz.2.trans hy⟩,
          intervalIntegral.integral_mono_on hxy hI (by simp) fun z hz =>
            hg.high z ⟨hx.trans hz.1, hz.2.trans hy⟩⟩
    refine ⟨μ, i1, i2, h1, fun S hS hSA => h2 S hS (hSA.trans Ico_subset_Icc_self), ?_⟩
    have mono {x y : ℝ} (hx : x ∈ Icc c d) (hy : y ∈ Icc c d) (hxy : x ≤ y) :
        lawTime (densLaw f) y - lawTime (densLaw f) x = lawTime μ y - lawTime μ x := by
      rw [time_sub hxy, time_sub hxy, h2 _ measurableSet_Ioc
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2))]
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · exact mono hx hy hxy
    · linarith [mono hy hx hxy]
  refine ⟨fun c d hB hg => ?_, fun c d hB hg => ?_, fun c d hB hg w w' hw => ?_,
    fun c d hB hg w hw => ?_, fun c d hB hg w hw hG => ?_⟩
  · obtain ⟨μ, i1, i2, h1, h2, h3⟩ := main c d hB hg
    rw [shapeEvent_congr hn0 hb hB h3]
    exact (hsp μ h1 c d hB).1
  · obtain ⟨μ, i1, i2, h1, h2, h3⟩ := main c d hB hg
    have h4 := hsp μ h1 c d hB
    rw [shapeEvent_congr hn0 hb hB h3, measureReal_def, ← block_law measurableSet_Ico h2 n h4.1,
      ← measureReal_def]
    exact h4.2.1
  · obtain ⟨μ, i1, i2, h1, h2, h3⟩ := main c d hB hg
    rw [shapeMark_congr hn0 hb hB h3, shapeMark_congr hn0 hb hB h3]
    exact (hsp μ h1 c d hB).2.2.1 w w' hw
  · obtain ⟨μ, i1, i2, h1, h2, h3⟩ := main c d hB hg
    rw [shapeEvent_congr hn0 hb hB h3] at hw
    rw [shapeMark_congr hn0 hb hB h3]
    have := (hsp μ h1 c d hB).2.2.2 w hw
    exact ⟨this.1, this.2.1⟩
  obtain ⟨μ, i1, i2, hμ1, -, hμ3⟩ := main c d hB hg
  rw [shapeEvent_congr hn0 hb hB hμ3] at hw
  rw [shapeMark_congr hn0 hb hB hμ3]
  obtain ⟨h1, h2, h3, h4, h5⟩ := (hsp μ hμ1 c d hB).2.2.2 w hw
  obtain ⟨κ, hκ0, hκ1, hN⟩ := hg.line
  obtain ⟨hc, hd1, hb1, -⟩ := hB
  set x := shapeMark (lawTime μ) Λ C₁ M ρ ρ b n c d w
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  have hR : (2+2*m)/T < (d-c)/4 := by rw [div_lt_iff₀ hT]; unfold b at hb1; linarith
  have hR0 : 0 < (2+2*m)/T := by positivity
  have hxI : x ∈ Icc c d := ⟨by linarith, by linarith⟩
  have hpath {t : ℝ} (ht : x + t/T ∈ Icc c d) :=
    path_law (Λ := Λ) (n := n) (w := w) hμ3 hxI ht
  have hready : Ready f Λ B K (ρ+Λ) (target C₁ M ρ) n T c d x w :=
    { cont := hf, dens := hd, posΛ := hΛ, posB := hB', pose := by positivity
      oneT := hT1, size := hn, unit := hTdef, lo := hc, hi := hd1
      left := by linarith, right := by linarith, lip := target_lip hC hM hρ
      guard := hG
      close := fun σ z hz1 hz2 => by
        by_cases hzx : z = x
        · rw [hzx, height, sub_self, mul_zero, target_zero hM hρ, sub_zero]
          have h6 : Λ/T ≤ Λ := div_le_self hΛ.le hT1
          have h7 : 0 < Λ/T := by positivity
          split_ifs
          · rw [pathU_zero h3, abs_of_pos h7]; linarith
          · rw [pathL_zero, abs_zero]; positivity
        · have h6 : T*(z-x) ≠ 0 := mul_ne_zero hT.ne' (sub_ne_zero.mpr hzx)
          have h7 : x + T*(z-x)/T = z := by rw [mul_div_cancel_left₀ _ hT.ne']; ring
          obtain ⟨h8, h9⟩ := h5 _ h6 (by rw [h7]; exact hz1)
          rw [h7] at h8 h9
          have hzd : z ≤ d := hz2.elim le_of_lt fun h => h.1.le
          obtain ⟨p1, p2⟩ := hpath (t := T*(z-x)) (by rw [h7]; exact ⟨hz1, hzd⟩)
          have h10 : target C₁ M ρ (T*(z-x)) ≤ height (lawTime (densLaw f)) Λ n T w x σ z ∧
              height (lawTime (densLaw f)) Λ n T w x σ z ≤ target C₁ M ρ (T*(z-x)) + ρ := by
            unfold height
            rw [p1, p2]
            split_ifs with hσ
            · exact h9 (hz2.resolve_right fun h => by simp [hσ] at h)
            · exact h8 hzd
          exact abs_le.mpr ⟨by linarith [h10.1], by linarith [h10.2]⟩ }
  have hk : 2 ≤ Λ*|κ| := by
    have : Λ*k₀ = 2 := div_mul_cancel₀ _ hk₀.ne'
    rw [← this]; exact mul_le_mul_of_nonneg_left hκ0 hΛ.le
  have hwide : Wide Λ κ (rough Λ B K (ρ+Λ)) m h η T :=
    { one := hm, posh := hh
      eta := by have : η ≤ k₀/16 := min_le_left _ _; linarith
      big := by
        change 8*C < Λ*|κ| *m
        have := mul_le_mul_of_nonneg_right hk (show 0 ≤ m by linarith)
        simp only [m] at this ⊢; linarith
      size := by
        rw [div_le_iff₀ hh] at hT2; linarith
      top := by
        change 65536*C^2 < (Λ*κ)^2*h^3*T
        rw [div_lt_iff₀ (by positivity)] at hT5
        have : (Λ*k₀)^2 ≤ (Λ*κ)^2 := by
          rw [mul_pow, mul_pow, ← sq_abs κ]; gcongr
        have : (Λ*k₀)^2*h^3*T ≤ (Λ*κ)^2*h^3*T := by gcongr
        linarith }
  have hshape := h4 (2+2*m) (by linarith) (by unfold b; linarith)
  have hin {t : ℝ} (ht : |t| ≤ 2+2*m) : x + t/T ∈ Icc c d := by
    have e : |t/T| ≤ (2+2*m)/T := by
      rw [abs_div, abs_of_pos hT]; exact div_le_div_of_nonneg_right ht hT.le
    have := abs_le.mp e
    exact ⟨by linarith, by linarith⟩
  have hsh : CountClt.Shape (pathL (lawTime (densLaw f)) Λ n T w x)
      (pathU (lawTime (densLaw f)) Λ n T w x) (61*Λ'^2) (5*Λ'^2) (2+2*m) ρ ρ := by
    refine ⟨pathL_zero, by rw [pathU_zero h3]; positivity, fun t t0 t1 z hz => ?_,
      fun t t0 t1 z hz => ?_, fun t t0 t1 z hz => ?_⟩
    · rw [(hpath (hin (by linarith))).1, (hpath (hin (by linarith))).2] at hz
      exact hshape.near t t0 t1 z hz
    · rw [(hpath (hin (by linarith))).1, (hpath (hin (by linarith))).2] at hz
      exact hshape.ring t t0 t1 z hz
    · rw [(hpath (hin t1)).1, (hpath (hin t1)).2] at hz
      exact hshape.far t t0 t1 z hz
  refine Ready.splits_near hready hN hη.le hη1 hwide (by
      rw [div_le_iff₀ hh] at hT2; rw [div_le_iff₀ hT]; linarith) hk
    (by simp only [Λ']; gcongr) h3 hρ.le hρ (le_of_eq ?_) hsh (by linarith) (by linarith)
  change 1/(22000*D) + 1/(22000*D) = 1/(11000*D)
  have := (one_pos.trans_le hD).ne'
  field_simp
  norm_num

end OracleCount.VarRough

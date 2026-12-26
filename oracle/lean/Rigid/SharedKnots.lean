module

public import Rigid.BridgeOptimal
public import Rigid.SharedInput
public import Rigid.SharedSmall
public import CountClt.PiecesLocal
public import CountClt.OuterCuts
public import FreeCuts.WiggleLaw
import Mathlib.Tactic

/-!
# Shared knots at constant distances

If `f` is strictly monotone, then all best histograms share knots at constant distances, up to a
probability of C exp(-c n^(1/6)). Cut [0,1] into finitely many equal intervals. The middle third of
each has a part where `f` is steep, and a row of about n^(1/3) blocks in this part has a cut
(`small_noCut`). These cuts are shared (`mem_of_splits`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts
open OracleCount (densLaw iidLaw draw poissonSample Batch H1Density)
open OracleCount.CLT (IsBlock CutIn Splits KinkedAt Bounds exists_row row_length row_mono
  exists_local_cuts exists_bounds lipOn_of h1_of_lip)

variable {n M : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {δ u v : ℝ}

/-! ### From cuts to shared knots -/

/-- The places of the shared knots: 0, one cut in each interval, and 1. -/
def knotPlace (M : ℕ) (τ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ M then τ (i-1) else 1

/-- **One shared knot in the middle third of each of M equal intervals.** -/
theorem shared_of_cuts (hX' : ∀ i, X i ∈ Ioo (0 : ℝ) 1) (hM : 0 < M) (hδ : 2 / M ≤ δ)
    (hcut : ∀ i < M, ∃ τ : ℝ, (i + 1/3) / M ≤ τ ∧ τ ≤ (i + 2/3) / M ∧
      ∀ s, IsOptimal f X s → (τ, below X τ) ∈ s) : ∃ K, Shared f X (1 / (3 * M)) δ K := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  choose! τ low high mem using hcut
  let z := knotPlace M τ
  have z0 : z 0 = 0 := rfl
  have zM : z (M + 1) = 1 := by simp [z, knotPlace]
  have zi {i : ℕ} (hi : i < M) : z (i + 1) = τ i := by simp [z, knotPlace, Nat.succ_le_of_lt hi]
  set q := 1 / (3 * (M : ℝ)) with hq
  have e1 : 1 / (M : ℝ) = 3 * q := by rw [hq]; field_simp
  have hq0 : 0 < q := by positivity
  have hδ' : 6 * q ≤ δ := by
    have : 2 / (M : ℝ) = 6 * q := by rw [hq]; field_simp; norm_num
    linarith
  have hMq : (M : ℝ) * (3 * q) = 1 := by rw [← e1]; field_simp
  have low' {i : ℕ} (hi : i < M) : (i : ℝ) * (3 * q) + q ≤ τ i := by
    refine le_trans (le_of_eq ?_) (low i hi)
    rw [div_eq_mul_one_div, e1]; ring
  have high' {i : ℕ} (hi : i < M) : τ i ≤ (i : ℝ) * (3 * q) + 2 * q := by
    refine (high i hi).trans (le_of_eq ?_)
    rw [div_eq_mul_one_div, e1]; ring
  have step (i : ℕ) (hi : i ≤ M) : z i + q ≤ z (i + 1) ∧ z (i + 1) ≤ z i + δ := by
    rcases i with _ | i
    · have h1 := low' hM
      have h2 := high' hM
      rw [Nat.cast_zero, zero_mul] at h1 h2
      rw [z0, zi hM]
      constructor <;> linarith
    · have h1 := low' (i := i) (by omega)
      have h2 := high' (i := i) (by omega)
      rw [zi (i := i) (by omega)]
      rcases hi.eq_or_lt with e | h
      · have h3 : ((i : ℝ) + 1) * (3 * q) = 1 := by
          have := hMq; rw [← e] at this; push_cast at this; linarith
        rw [e, zM]
        constructor <;> linarith
      · have h3 := low' h
        have h4 := high' h
        push_cast at h3 h4
        rw [zi h]
        constructor <;> linarith
  refine ⟨(List.range (M + 2)).map fun i => (z i, below X (z i)), ?_, ?_, ?_, ?_⟩
  · simp [List.head?_range, z0, below_zero hX']
  · simp [List.getLast?_range, zM, below_one hX']
  · rw [List.isChain_map, List.isChain_range]
    exact fun i hi => step i (by omega)
  · intro s hs k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
    rw [List.mem_range] at hi
    rcases i with _ | i
    · simp only [z0, below_zero hX']; exact (ends_mem hs.1).1
    · rcases Nat.lt_or_ge i M with h | h
      · simp only [zi h]; exact mem i h s hs
      · have e : i = M := by omega
        subst e
        simp only [zM, below_one hX']; exact (ends_mem hs.1).2

/-! ### A cut in a steep interval -/

/-- There is no cut in [u,v]. -/
def NoCut (g : ℝ → ℝ) (n : ℕ) (u v : ℝ) (w : Batch) : Prop :=
  ¬ ∃ c d τ, u ≤ c ∧ d ≤ v ∧ Splits g n w c d τ

/-- **A steep interval has a cut**, up to a probability of C exp(-c n^(1/6)). -/
theorem small_noCut {lo hi S κ Λ : ℝ} (hg : Continuous g) (hd : H1Density g)
    (hB : Bounds g lo hi S) (hκ : 0 < κ) (hΛ : 1 ≤ Λ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hK : KinkedAt g κ Λ (Icc u v)) :
    Small fun n => (iidLaw (densLaw g) n).real {X | NoCut g n u v (draw n X)} := by
  have := hd.prob
  have hhi : 0 < hi := hB.lo_pos.trans_le ((hB.low 0 (by simp)).trans (hB.high 0 (by simp)))
  obtain ⟨b, C, c, hb, hC, hc, hcut⟩ := exists_local_cuts (S := S) hB.lo_pos hhi hκ hΛ
  obtain ⟨A, hA, htr⟩ := outer_transfer (densLaw g)
  have hL : 0 < v - u := sub_pos.2 huv
  set ρ := √((v - u) / (2 * b)) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨q, hq, hq'⟩ := small_sqrt (A * C) (mul_pos hc hρ0)
  refine hq.of_eventually (fun n => measureReal_le_one) ?_
  have hT := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (b / (v - u))
  filter_upwards [hcut, hq', hT, eventually_gt_atTop 0] with n hcut h1 h2 hn
  simp only [Function.comp] at h2
  rw [div_le_iff₀ hL] at h2
  obtain ⟨N, y, y0, y1, hy⟩ := exists_row (n := n) hb hn hu hv (.inr h2)
  have hlen := (row_length hy (Nat.zero_le N) le_rfl).2
  rw [y0, y1, Nat.cast_zero, sub_zero] at hlen
  -- the number of blocks
  have hN : ρ * (n : ℝ) ^ (1/6 : ℝ) ≤ √(N : ℝ) := by
    have e : (n : ℝ) ^ (1/6 : ℝ) = √((n : ℝ) ^ (1/3 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul n.cast_nonneg]; norm_num
    rw [e, hρ, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hin {i : ℕ} (hi : i ≤ N) : u ≤ y i ∧ y i ≤ v :=
    ⟨y0 ▸ row_mono hy hb (Nat.zero_le i) hi, y1 ▸ row_mono hy hb hi le_rfl⟩
  have hp := hcut g (Icc u v) hB hg hd hK N y hy fun j hj =>
    Icc_subset_Icc (hin hj.le).1 (hin hj).2
  have hsub : {w | NoCut g n u v w} ⊆ {w | ∀ j < N, ∀ τ, ¬ CutIn g n (y j) (y (j+1)) τ w} :=
    fun w hw j hj τ hτ => hw ⟨_, _, τ, (hin hj.le).1, (hin hj).2, hτ.1⟩
  calc _ ≤ A * √n * (poissonSample (densLaw g) n).real {w | NoCut g n u v w} := htr n hn _
    _ ≤ A * √n * (C * Real.exp (-(c * √N))) := by
        gcongr; exact (measureReal_mono hsub).trans hp
    _ ≤ A * √n * (C * Real.exp (-(c * ρ * (n : ℝ) ^ (1/6 : ℝ)))) := by
        rw [mul_assoc c]; gcongr
    _ = A * C * √n * Real.exp (-(c * ρ * (n : ℝ) ^ (1/6 : ℝ))) := by ring
    _ ≤ _ := h1

/-! ### All intervals -/

theorem sampleLaw_prob (hf : IsDensity f) (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := by
  have := hf.isProbabilityMeasure
  change IsProbabilityMeasure (Measure.pi fun _ : Fin n => obsLaw f)
  infer_instance

/-- **A shared knot in each of finitely many steep intervals**, up to a probability of
C exp(-c n^(1/6)). Here `f` need not be monotone. -/
theorem shared_in_windows {f' f'' : ℝ → ℝ} (hf : Smooth2 f f' f'') (M : ℕ) {u v κ Λ : ℕ → ℝ}
    (hw : ∀ i < M, 0 ≤ u i ∧ u i < v i ∧ v i ≤ 1 ∧ 0 < κ i ∧ 1 ≤ Λ i ∧
      KinkedAt f (κ i) (Λ i) (Icc (u i) (v i))) :
    Small fun n => (sampleLaw f n).real {X | ¬ ((∀ i, X i ∈ Ioo (0 : ℝ) 1) ∧
      ∀ i < M, ∃ τ ∈ Icc (u i) (v i), ∀ s, IsOptimal f X s → (τ, below X τ) ∈ s)} := by
  -- a continuous target with the same law
  obtain ⟨K, hK⟩ := lipOn_of hf.lip
  obtain ⟨g, hg', he⟩ := hK.extend_real
  have hg := hg'.continuous
  have hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x := fun x hx => (he hx).symm
  have hl : densLaw g = densLaw f := OracleCount.densLaw_congr hgf
  have hd : H1Density g := by
    refine h1_of_lip (fun x hx => by rw [hgf x hx]; exact hf.pos x hx)
      (hg'.lipschitzOnWith (s := Icc 0 1)) (Eq.trans ?_ hf.density.total)
    refine intervalIntegral.integral_congr fun x hx => hgf x ?_
    rwa [uIcc_of_le zero_le_one] at hx
  have := hd.prob
  obtain ⟨S, -, hlip⟩ := hf.lip
  obtain ⟨lo, hi, Λ', hB⟩ := exists_bounds hg (fun x hx => by rw [hgf x hx]; exact hf.pos x hx)
    ⟨S, fun x y hx hxy hy => by
      rw [hgf x ⟨hx, hxy.trans hy⟩, hgf y ⟨hx.trans hxy, hy⟩]; exact hlip x y hx hxy hy⟩
  have hsm (i) (hi : i ∈ Finset.range M) :
      Small fun n => (iidLaw (densLaw g) n).real {X | NoCut g n (u i) (v i) (draw n X)} := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hw i (Finset.mem_range.1 hi)
    exact small_noCut hg hd hB a4 a5 a1 a2 a3 (a6.congr hgf)
  refine (Small.sum (Finset.range M) hsm).of_le fun n => ?_
  refine le_trans ?_ (measureReal_biUnion_finset_le (μ := iidLaw (densLaw g) n) (Finset.range M)
    fun i => {X | NoCut g n (u i) (v i) (draw n X)})
  have h1 := ae_injective f n
  have h2 := hf.density.sample_ae n
  rw [sampleLaw_eq hf.density, ← hl] at h1 h2 ⊢
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h1, h2] with X hX hX' (hbad : ¬ _)
  by_contra hgood
  refine hbad ⟨hX'.1, fun i hi => ?_⟩
  have h3 : ¬ NoCut g n (u i) (v i) (draw n X) := fun h3 =>
    hgood (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) h3)
  obtain ⟨c', d', τ, b1, b2, b3⟩ := not_not.1 h3
  obtain ⟨a1, -, a3, -⟩ := hw i hi
  exact ⟨τ, ⟨b1.trans b3.1.1.le, b3.1.2.le.trans b2⟩,
    fun s hs => mem_of_splits hg hgf hX hX'.1 hs (a1.trans b1) (b2.trans a3) b3⟩

/-- **Part C.** -/
theorem shared_knots : SharedKnots := by
  intro f f' f'' hf hm δ hδ
  obtain ⟨M, hM1⟩ := exists_nat_gt (2 / δ)
  have hM' : (0 : ℝ) < M := (by positivity : 0 < 2 / δ).trans hM1
  have hM : 0 < M := by exact_mod_cast hM'
  have hMδ : 2 / (M : ℝ) ≤ δ := by
    rw [div_lt_iff₀ hδ] at hM1; rw [div_le_iff₀ hM']; linarith
  have hunit (i : ℕ) (hi : i < M) : 0 ≤ ((i : ℝ) + 1/3) / M ∧ ((i : ℝ) + 2/3) / M ≤ 1 := by
    have : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
    exact ⟨by positivity, by rw [div_le_one hM']; linarith⟩
  have hU (i : ℕ) (hi : i < M) := exists_steep hf hm (hunit i hi).1
    (by gcongr; norm_num : ((i : ℝ) + 1/3) / M < ((i : ℝ) + 2/3) / M) (hunit i hi).2
  choose! u v κ Λ a1 a2 a3 a4 a5 a6 using hU
  obtain ⟨C, c, hc, h⟩ := shared_in_windows hf M fun i hi => ⟨(hunit i hi).1.trans (a1 i hi),
    a2 i hi, (a3 i hi).trans (hunit i hi).2, a4 i hi, a5 i hi, a6 i hi⟩
  have hP (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := sampleLaw_prob hf.density n
  refine ⟨1 / (3 * M), C, c, by positivity, hc, fun n => le_trans (measureReal_mono ?_) (h n)⟩
  intro X hbad hgood
  refine hbad (shared_of_cuts hgood.1 hM hMδ fun i hi => ?_)
  obtain ⟨τ, hτ, h1⟩ := hgood.2 i hi
  exact ⟨τ, (a1 i hi).trans hτ.1, hτ.2.trans (a3 i hi), h1⟩

end Rigid

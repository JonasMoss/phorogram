module

public import CantorBins.StairFlat
public import TameBins.GapPlain
import Mathlib.Tactic

/-!
# The count of a full best core

`full_count`: for a density of the class without critical ends, a full best core has at least
`greatest - ε√n` bins, with high probability. On the flat intervals it has nearly the greatest
number of bins (`flat_full`), and there the knots can be left out (`few_flat`), so elsewhere it has
at least as many bins as the least count needs. The gap law gives the rest.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace CantorBins.Stair
open TameBins
open TameBins.FlatPiece
open TameBins.Rest (three_parts core_steps inside_congr)
open FreeCuts.Notch (Rel)
open FreeCuts (Knot below upto)
open TameBins.Gap (IsBest knots cells)
open OracleCount.CLT (winHi)
open OracleCount (draw)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {a b : ℝ}

/-- At most two bins of a closed interval meet its ends. -/
theorem inside_open (h : s.Pairwise Rel) :
    Rest.inside (Icc a b) s ≤ Rest.inside (Ioo a b) s + 2 := by
  classical
  have h1 := (inside_card (I := Icc a b) ordConnected_Icc h).2
  have h2 := (inside_card (I := Ioo a b) ordConnected_Ioo h).1
  have one (c : ℝ) : ((s.toFinset.filter fun z => z.1 = c).image Prod.snd).card ≤ 1 := by
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hx hy
    obtain ⟨p, ⟨hp, p1⟩, rfl⟩ := hx
    obtain ⟨q, ⟨hq, q1⟩, rfl⟩ := hy
    by_contra hne
    have : Std.Symm fun p q : Knot => p.1 ≠ q.1 := ⟨fun _ _ h => h.symm⟩
    exact List.Pairwise.forall (h.imp fun h => h.1.ne) hp hq
      (fun e => hne (by rw [e])) (p1.trans q1.symm)
  have h3 : counts (Icc a b) s ⊆ counts (Ioo a b) s ∪
      ((s.toFinset.filter fun z => z.1 = a).image Prod.snd ∪
        (s.toFinset.filter fun z => z.1 = b).image Prod.snd) := by
    intro k hk
    obtain ⟨z, hz, h4, rfl⟩ := mem_counts.1 hk
    simp only [Finset.mem_union, mem_counts, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    rcases h4.1.eq_or_lt with e | l1
    · exact .inr (.inl ⟨z, ⟨hz, e.symm⟩, rfl⟩)
    rcases h4.2.eq_or_lt with e | l2
    · exact .inr (.inr ⟨z, ⟨hz, e⟩, rfl⟩)
    · exact .inl ⟨z, hz, ⟨l1, l2⟩, rfl⟩
  have h4 := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have := one a
  have := one b
  omega

/-- **Leave out the knots in all flat intervals.** The bins there come on top of the least count. -/
theorem least_add (hf : Density f) (hn : 0 < n) {K : ℕ} {J : Fin K → Set ℝ} (hJ : Flats f J)
    {c : Fin K → ℝ} (hS : ∀ k, Setup f n D X (sInf (J k)) (sSup (J k)) (c k))
    (h : IsBest f D X s) :
    least f D X + ∑ k, Rest.inside (Icc (sInf (J k)) (sSup (J k))) s ≤
      (cells n s).length + 9*K := by
  classical
  have key : ∀ T : Finset (Fin K), ∃ s', IsBest f D X s' ∧
      (∀ z : Knot, (∀ k ∈ T, z.1 ∉ Icc (sInf (J k)) (sSup (J k))) → (z ∈ s' ↔ z ∈ s)) ∧
      (cells n s').length + ∑ k ∈ T, Rest.inside (Icc (sInf (J k)) (sSup (J k))) s ≤
        (cells n s).length + 9*T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨s, h, by simp, by simp⟩
    | insert k T hk ih =>
      obtain ⟨s₁, h1, h2, h3⟩ := ih
      obtain ⟨-, -, hab, eJ, -⟩ := (hJ.flat k).shape hf
      obtain ⟨s₂, h4, h5, h6⟩ := few_flat hn (hS k) h1
      refine ⟨s₂, h4, fun z hz => (h5 z (hz k (by simp))).trans
        (h2 z fun j hj => hz j (by simp [hj])), ?_⟩
      have k1 := three_parts (n := n) (core_steps h1.1) hab
      have k2 := three_parts (n := n) (core_steps h4.1) hab
      have k3 := inside_congr ordConnected_Iio (core_steps h4.1) (core_steps h1.1)
        (I := Iio (sInf (J k))) fun z hz => h5 z fun h => not_lt.2 h.1 hz
      have k4 := inside_congr ordConnected_Ioi (core_steps h4.1) (core_steps h1.1)
        (I := Ioi (sSup (J k))) fun z hz => h5 z fun h => not_lt.2 h.2 hz
      have k5 := inside_congr ordConnected_Ioo (core_steps h1.1) (core_steps h.1)
        (I := Ioo (sInf (J k)) (sSup (J k))) fun z hz => h2 z fun j hj hz' => by
          obtain ⟨-, -, hab', eJ', -⟩ := (hJ.flat j).shape hf
          have hd := flats_disjoint hJ (i := k) (j := j) fun e => hk (e ▸ hj)
          have d1 : Disjoint (Ioo (sInf (J k)) (sSup (J k))) (Ioo (sInf (J j)) (sSup (J j))) := by
            rw [← eJ, ← eJ']; exact hd
          have d2 := d1.closure_right isOpen_Ioo
          rw [closure_Ioo hab'.ne] at d2
          exact d2.le_bot ⟨hz, hz'⟩
      have k6 := inside_open (a := sInf (J k)) (b := sSup (J k)) (core_iff.1 h.1).2.1
      have k7 := Rest.inside_mono (I := Ioo (sInf (J k)) (sSup (J k)))
        (I' := Icc (sInf (J k)) (sSup (J k))) Ioo_subset_Icc_self s₁
      rw [Finset.sum_insert hk, Finset.card_insert_of_notMem hk]
      omega
  obtain ⟨s', h1, -, h2⟩ := key Finset.univ
  have h3 := least_le (h1.mem_best hf)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- **A full best core has nearly the greatest number of bins**, with high probability. -/
theorem full_count (hf : Shape f) (hD : IsDomain f D) (hc : NoCritical f) {K : ℕ}
    {J : Fin K → Set ℝ} (hJ : Flats f J) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧ (samples f n).real S ≤ ε ∧ ∀ X ∉ S,
        (∀ i, X i ∈ D) ∧ ∀ s, IsBest f D X s → Full X s →
          (greatest f D X : ℝ) - ε * √n ≤ (cells n s).length := by
  have hd := hf.density
  let δ : ℝ := ε / (4 * (K + 1))
  have hδ : 0 < δ := by positivity
  have hKδ : K * δ ≤ ε / 4 := by
    simp only [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsq : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := eventually_all.2 fun k => flat_full hf hD hJ k hδ
  have h2 := (Agree.gapRest_plain hf hD hc hJ (δ := ε / 4) (by positivity)).eventually_le_const
    (show (0 : ℝ) < ε / 4 by positivity)
  filter_upwards [h1, h2, eventually_gt_atTop 0, hsq.eventually_ge_atTop (36 * K / ε)] with
    n h1 h2 hn e1
  have := hd.prob_samples n
  choose I m1 h3 using h1
  choose c hS using fun k => ae_setup hd hD (hJ.flat k) n
  set μ := samples f n
  set G := {X | ε / 4 < |((greatest f D X : ℝ) - least f D X - Gap.flatSum f J n (draw n X)) / √n|}
  have h4 : ∀ᵐ X ∂μ, (∀ i, X i ∈ D) ∧ ∀ k, Setup f n D X (sInf (J k)) (sSup (J k)) (c k) ∧
      (I k X < 1 → ∀ s, IsBest f D X s → Full X s → onFlat winHi f (J k) n (draw n X) ≤
          Rest.inside (Icc (sInf (J k)) (sSup (J k))) s + δ * √n) := by
    filter_upwards [ae_mem hd hD n, ae_all_iff.2 h3, ae_all_iff.2 hS] with X x1 x2 x3
    exact ⟨x1, fun k => ⟨x3 k, x2 k⟩⟩
  set N := {X | ¬ ((∀ i, X i ∈ D) ∧ ∀ k, Setup f n D X (sInf (J k)) (sSup (J k)) (c k) ∧
      (I k X < 1 → ∀ s, IsBest f D X s → Full X s → onFlat winHi f (J k) n (draw n X) ≤
          Rest.inside (Icc (sInf (J k)) (sSup (J k))) s + δ * √n))}
  have h5 : μ.real N = 0 := by rw [measureReal_def, ae_iff.1 h4]; rfl
  have h6 (k) : μ.real {X | 1 ≤ I k X} ≤ δ := by
    have := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (m1 k).nonneg) (m1 k).int 1
    rw [one_mul] at this; exact this.trans (m1 k).le
  let S₀ := (⋃ k, {X | 1 ≤ I k X}) ∪ G ∪ N
  have h7 : μ.real S₀ ≤ ε := by
    have a1 := measureReal_union_le (μ := μ) ((⋃ k, {X | 1 ≤ I k X}) ∪ G) N
    have a2 := measureReal_union_le (μ := μ) (⋃ k, {X | 1 ≤ I k X}) G
    have a3 := measureReal_iUnion_fintype_le (μ := μ) fun k => {X | 1 ≤ I k X}
    have a4 : ∑ k, μ.real {X | 1 ≤ I k X} ≤ K * δ :=
      (Finset.sum_le_sum fun k _ => h6 k).trans (by simp)
    linarith
  refine ⟨toMeasurable μ S₀, measurableSet_toMeasurable _ _, ?_, fun X hX => ?_⟩
  · rw [measureReal_def, measure_toMeasurable]; exact h7
  have hX : ¬ X ∈ S₀ := fun h => hX (subset_toMeasurable μ S₀ h)
  simp only [S₀, mem_union, mem_iUnion, not_or, not_exists] at hX
  obtain ⟨⟨x1, x2⟩, x3⟩ := hX
  obtain ⟨y1, y2⟩ := not_not.1 x3
  refine ⟨y1, fun s hs hF => ?_⟩
  have hs0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have z1 := (le_abs_self (((greatest f D X : ℝ) - least f D X -
    Gap.flatSum f J n (draw n X)) / √n)).trans (not_lt.1 x2)
  rw [div_le_iff₀ hs0] at z1
  have z2 : Gap.flatSum f J n (draw n X) ≤
      ∑ k, (Rest.inside (Icc (sInf (J k)) (sSup (J k))) s : ℝ) + K * δ * √n := by
    refine (Finset.sum_le_sum fun k _ => (y2 k).2 (not_le.1 (x1 k)) s hs hF).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]; simp [mul_assoc]
  have z3 := least_add hd hn hJ (fun k => (y2 k).1) hs
  have z3 : (least f D X : ℝ) + ∑ k, (Rest.inside (Icc (sInf (J k)) (sSup (J k))) s : ℝ) ≤
      (cells n s).length + 9 * K := by exact_mod_cast z3
  have z4 := mul_le_mul_of_nonneg_right hKδ hs0.le
  rw [div_le_iff₀ hε] at e1
  linarith

end CantorBins.Stair

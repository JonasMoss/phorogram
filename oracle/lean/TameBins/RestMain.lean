module

public import TameBins.RestCuts
public import TameBins.RestFixed
public import TameBins.RestFlat

/-!
# `RestSmall` from its parts

`restSmall_of_parts`: arms with a small variance (`ArmSmall`), the comparison with the problem on a
window (`WindowClose`) and on a flat interval (`FlatClose`) give `RestSmall`. The special points, and
so the number of pieces, do not depend on `ε`. So the errors of the pieces can be added without
independence. `normalLimit_of_arms` is the normal limit from the same statements.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Rest
open OracleCount (Batch draw measurable_draw)
open OracleCount.CLT
open Exhaust (seg seg_nonempty)
open _root_.TameBins.Normal

variable {f : ℝ → ℝ} {D : Set ℝ} {K : ℕ} {J : Fin K → Set ℝ}

/-- The arms at the two ends of a gap. -/
theorem cl_lo {a : EReal} (h : a < ⊤) (c : ℝ) : cl a c = (loEnd a).arm c := by
  ext x
  rw [mem_loArm h]
  exact and_congr_right fun _ => EReal.coe_le_coe_iff

theorem cl_hi {b : EReal} (h : ⊥ < b) (c : ℝ) : cl c b = (hiEnd b).arm c := by
  ext x
  rw [mem_hiArm h]
  exact and_congr_left fun _ => EReal.coe_le_coe_iff

theorem cl_coe (a b : ℝ) : cl a b = Icc a b := by
  ext x; exact and_congr EReal.coe_le_coe_iff EReal.coe_le_coe_iff

/-- The statistic of each piece: the count of a window or of a flat interval, a number for an arm. -/
def stat (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) {Z : Finset ℝ} (J : Fin K → Set ℝ)
    (c d : EReal × EReal → ℝ) (n : ℕ) (m : ℝ) : Ix f Z K → (Fin n → ℝ) → ℝ
  | .inl (_, 0) => fun _ => m
  | .inl (g, 1) => fun X => win f n (c g) (d g) (draw n X)
  | .inl (_, 2) => fun _ => m
  | .inr k => fun X => onFlat win f (J k) n (draw n X)

theorem sum_stat {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {Z : Finset ℝ} {c d : EReal × EReal → ℝ}
    {n : ℕ} (m : Ix f Z K → ℝ) (X : Fin n → ℝ) : ∑ i, stat win f J c d n (m i) i X =
      ∑ g : curvedGaps f Z, (m (.inl (g, 0)) + m (.inl (g, 2))) +
        ∑ g : curvedGaps f Z, win f n (c g) (d g) (draw n X) +
        ∑ k, onFlat win f (J k) n (draw n X) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fin.sum_univ_three]
  simp only [stat]
  ring

/-- One of the two counts, from the parts for this count. -/
theorem restFor (hf : Shape f) (hJ : Flats f J) {count : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} (hwin : IsWin win)
    (hc : ∀ n, 0 < n → ∀ᵐ X ∂samples f n, ∃ s, Gap.IsBest f D X s ∧
      (Gap.cells n s).length = count n X)
    (hm : ∀ n, AEMeasurable (fun X => (count n X : ℝ)) (samples f n))
    (hA : ∀ e, CurvedEnd f e → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ c in e.filter, SmallArm f D count (e.arm c) δ)
    (hW : ∀ a b u w, Curved f a b → a < u → u < w → w < b → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      Close f D count (Icc u w) δ n fun X => win f n u w (draw n X))
    (hF : ∀ k, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      Close f D count (Icc (sInf (J k)) (sSup (J k))) δ n
        fun X => onFlat win f (J k) n (draw n X)) :
    RestSmallFor count win f J := by
  classical
  intro ε hε
  have hd := hf.density
  obtain ⟨Z₀, hZ₀⟩ := hf.pieces
  set Z : Finset ℝ := Z₀ ∪ (Finset.univ.image (fun k => sInf (J k)) ∪
    Finset.univ.image fun k => sSup (J k)) with hZ
  have kind : ∀ g ∈ gaps Z, (∀ x ∈ seg g.1 g.2, f x = 0) ∨
      (∃ c, 0 < c ∧ ∀ x ∈ seg g.1 g.2, f x = c) ∨ CurvedOn f g.1 g.2 := fun g hg =>
    gap_kind hZ₀ fun z hz => (mem_gaps.1 hg).2.2 z (Finset.mem_union_left _ hz)
  obtain ⟨C, hC, hfix⟩ := close_of_arm
  -- the number of pieces, and the errors that we can afford
  set H : ℝ := (Fintype.card (Ix f Z K) : ℝ) + 1 with hH
  have H1 : 1 ≤ H := by have : (0:ℝ) ≤ Fintype.card (Ix f Z K) := Nat.cast_nonneg _; linarith
  set δ := ε / (2 * H ^ 2) with hδ
  have δ0 : 0 < δ := by positivity
  set N : ℝ := ((curvedGaps f Z).card : ℝ) + 1 with hN
  have N1 : 1 ≤ N := by have : (0:ℝ) ≤ (curvedGaps f Z).card := Nat.cast_nonneg _; linarith
  set η := ε / (2 * N) with hη
  have η0 : 0 < η := by positivity
  -- the cuts
  have cuts : ∀ g : EReal × EReal, ∃ c d : ℝ, g ∈ curvedGaps f Z → c ∈ seg g.1 g.2 ∧
      d ∈ seg g.1 g.2 ∧ c < d ∧ (law f).real (cl g.1 c) ≤ η ∧ (law f).real (cl d g.2) ≤ η ∧
      SmallArm f D count (cl g.1 c) (δ / C) ∧ SmallArm f D count (cl d g.2) (δ / C) := by
    intro g
    by_cases hg : g ∈ curvedGaps f Z
    swap
    · exact ⟨0, 0, fun h => (hg h).elim⟩
    obtain ⟨h1, h2⟩ := mem_curved.1 hg
    have h3 := (mem_gaps.1 h1).2.1
    obtain ⟨m, hm⟩ := seg_nonempty h3
    obtain ⟨c, h4, h5, h6⟩ := ((hA _ (h2.lo h3) _ (div_pos δ0 hC)).and_eventually
      ((lo_near hm.1).and (arm_small hd (loEnd g.1) η0))).exists
    obtain ⟨d, h7, h8, h9⟩ := ((hA _ (h2.hi h3) _ (div_pos δ0 hC)).and_eventually
      ((hi_near hm.2).and (arm_small hd (hiEnd g.2) η0))).exists
    rw [← cl_lo (h3.trans_le le_top)] at h4 h6
    rw [← cl_hi (bot_le.trans_lt h3)] at h7 h9
    exact ⟨c, d, fun _ => ⟨⟨h5.1, (EReal.coe_lt_coe_iff.2 h5.2).trans hm.2⟩,
      ⟨hm.1.trans (EReal.coe_lt_coe_iff.2 h8.1), h8.2⟩, h5.2.trans h8.1, h6, h9, h4, h7⟩⟩
  choose c d hcd using cuts
  have h : Cuts f J Z c d := ⟨hd, hJ, kind, fun k =>
    ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))),
      Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩,
    fun g hg => ⟨(hcd g hg).1, (hcd g hg).2.1, (hcd g hg).2.2.1⟩⟩
  -- the windows
  let e := (curvedGaps f Z).equivFin
  refine ⟨_, fun i => c (e.symm i), fun i => d (e.symm i), fun i => h.window (e.symm i).2,
    fun i j hij => h.disjoint (e.symm i).2 (e.symm j).2 fun k =>
      hij (e.symm.injective (Subtype.ext k)), ?_, ?_⟩
  · have h1 := h.mass fun g hg => ⟨(hcd g hg).2.2.2.1, (hcd g hg).2.2.2.2.1⟩
    rw [e.symm.sum_comp fun g => (law f).real (Ico (c g) (d g)),
      Finset.sum_coe_sort _ fun g => (law f).real (Ico (c g) (d g))]
    have h2 : (curvedGaps f Z).card * (2 * η) ≤ ε := by
      have : N * (2 * η) = ε := by rw [hη]; field_simp
      nlinarith
    linarith
  -- the pieces for samples of size n
  have ev : ∀ i : Ix f Z K, ∀ᶠ n : ℕ in atTop, ∃ m : ℝ,
      Close f D count (cl (lo J c d i) (hi J c d i)) δ n (stat win f J c d n m i) := by
    have eC : C * (δ / C) = δ := by field_simp
    rintro (⟨g, j⟩ | k)
    · have hg := hcd g.1 g.2
      fin_cases j
      · have := hfix f D count _ _ hd hg.2.2.2.2.2.1
        rw [eC] at this
        exact this
      · obtain ⟨p, q, hp, hq, hpq⟩ := (mem_curved.1 g.2).2.around (h.cut g g.2).1 (h.cut g g.2).2.1
        refine (hW p q _ _ hpq hp (h.cut g g.2).2.2 hq δ δ0).mono fun n hn => ⟨0, ?_⟩
        rw [← cl_coe] at hn
        exact hn
      · have := hfix f D count _ _ hd hg.2.2.2.2.2.2
        rw [eC] at this
        exact this
    · refine (hF k δ δ0).mono fun n hn => ⟨0, ?_⟩
      rw [← cl_coe] at hn
      exact hn
  set B : ℝ := (allCuts f Z c d).card + 2 with hB
  filter_upwards [eventually_all.2 ev, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * H * B ^ 2 / ε)] with n ev hn hn'
  choose m hcl using ev
  have := hd.prob
  have hR : AEStronglyMeasurable (fun X => (count n X : ℝ) -
      ∑ i, win f n (c (e.symm i)) (d (e.symm i)) (draw n X) -
      ∑ k, onFlat win f (J k) n (draw n X)) (samples f n) := by
    refine (((hm n).sub (Finset.aemeasurable_fun_sum _ fun i _ => ?_)).sub
      (Finset.aemeasurable_fun_sum _ fun k _ => ?_)).aestronglyMeasurable
    · exact (((h.window (e.symm i).2).facts hwin).meas_draw hn).aemeasurable
    · exact (((hJ.flat k).facts hd hwin).meas_draw hn).aemeasurable
  refine (var_of_close hd hR hcl (B := B) (b := -(∑ g : curvedGaps f Z,
    (m (.inl (g, 0)) + m (.inl (g, 2))))) ?_).trans ?_
  · have hX := ae_samples hd n (P := fun x => f x ≠ 0 ∧ x ∉ Z) (by
      filter_upwards [compl_mem_ae_iff.2 (Z.finite_toSet.measure_zero volume)] with x hx h0
      exact ⟨h0, by simpa using hx⟩)
    filter_upwards [hc n hn, hX] with X ⟨s, hs, hs'⟩ hX
    refine ⟨s, hs, hs', ?_⟩
    have h1 := h.count hX hs.1
    rw [hs'] at h1
    refine (le_of_eq (congrArg _ ?_)).trans h1
    rw [Finset.sum_sub_distrib, sum_stat, e.symm.sum_comp fun g => win f n (c g) (d g) (draw n X)]
    ring
  · have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have k1 : H * B ^ 2 ≤ ε / 2 * n := by
      rw [div_le_iff₀ hε] at hn'
      linarith
    have k2 : H * (H * (δ * n)) = ε / 2 * n := by rw [hδ]; field_simp
    have k3 : H * ((Fintype.card (Ix f Z K) : ℝ) * (δ * n)) ≤ H * (H * (δ * n)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by linarith)
      linarith
    rw [← hH, mul_add]
    linarith

/-- A best core with the least count, and one with the greatest count. -/
theorem exists_cores (hf : Density f) (hD : IsDomain f D) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ X ∂samples f n, (∃ s, Gap.IsBest f D X s ∧ (Gap.cells n s).length = least f D X) ∧
      ∃ s, Gap.IsBest f D X s ∧ (Gap.cells n s).length = greatest f D X := by
  filter_upwards [ae_best_nonempty hf hD n] with X ⟨_, _, ⟨a, ha, h1⟩, ⟨b, hb, h2⟩, _⟩
  obtain ⟨s, hs, rfl⟩ := Gap.exists_core hf hD.closed hn ha
  obtain ⟨t, ht, rfl⟩ := Gap.exists_core hf hD.closed hn hb
  exact ⟨⟨s, hs, h1⟩, t, ht, h2⟩

/-- **`RestSmall` from its parts.** -/
theorem restSmall_of_parts (hA : ArmSmall) (hW : WindowClose) (hF : FlatClose) : RestSmall := by
  intro f D hf hD K J hJ
  have hd := hf.density
  constructor
  · exact restFor hf hJ (Or.inl rfl) (fun n hn => (exists_cores hd hD hn).mono fun X h => h.1)
      (fun n => measurable_from_nat.comp_aemeasurable (aemeasurable_least hd hD n))
      (fun e he δ hδ => (hA f D hf hD e he δ hδ).1)
      (fun a b u w h1 h2 h3 h4 δ hδ => (hW f D hd hD a b u w h1 h2 h3 h4 δ hδ).mono fun n h => h.1)
      fun k δ hδ => (hF f D hf hD K J hJ k δ hδ).mono fun n h => h.1
  · exact restFor hf hJ (Or.inr rfl) (fun n hn => (exists_cores hd hD hn).mono fun X h => h.2)
      (fun n => measurable_from_nat.comp_aemeasurable (aemeasurable_greatest hd hD n))
      (fun e he δ hδ => (hA f D hf hD e he δ hδ).2)
      (fun a b u w h1 h2 h3 h4 δ hδ => (hW f D hd hD a b u w h1 h2 h3 h4 δ hδ).mono fun n h => h.2)
      fun k δ hδ => (hF f D hf hD K J hJ k δ hδ).mono fun n h => h.2

/-- **The normal limit** from the arms, the windows and the flat intervals. -/
theorem normalLimit_of_arms (hA : ArmSmall) (hW : WindowClose) (hF : FlatCompare) : NormalLimit :=
  normalLimit_of_rest (restSmall_of_parts hA hW (flatClose_of_compare hF))

end TameBins.Rest

module

public import TameBins.GapLastTipPole
public import TameBins.GapLastTipCells
public import TameBins.GapLastTipPlace
public import TameBins.EdgeErrorList
public import TameBins.GapShell
import Mathlib.Tactic

/-!
# Two common knots near the tip

`tipKnot : TipKnot`. Take an interval `[c,d]` near the end where `λ ≤ 1`, with a large but fixed
expected number of observations in `[c,d]` and beyond it (`pole_place`, `tail_place`). With a
probability near 1 two observations in `[c,d]` are knots of all best lists over `[c,d]`
(`pinned_event`). A best histogram has a knot on the side of the base, by `Gap.shared_likely`, and
at a pole also one between the pole and `c`, by `Guard.knot`. So its part between them is such a
list.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Last.Tip
open FreeCuts (Knot below upto)
open Edge (mass Slow Opt lam mass_mono)
open Gap (IsBest)
open Zone.Parts (obs)
open OracleCount (Batch draw)
open OracleCount.CLT (countField)
open OracleCount.LineCount (LWHP LMostly)

variable {f : ℝ → ℝ} {D I S : Set ℝ} {R b c d x δ η : ℝ} {n : ℕ} {X : Fin n → ℝ} {k : Edge.Kind}
  {s : List Knot} {z w : Knot}

/-! ### Events -/

theorem law_lt (hf : Density f) (hN : Near k f R) {u v : ℝ} (hu : u ∈ zone R k) (hv : v ∈ zone R k)
    (h : u < v) (hS : ∀ x ∈ Ico u v, x ∉ S) : (law f).real S < 1 := by
  have := hf.prob
  have h1 : (law f).real (Ico u v) = prim f v - prim f u := by
    have h2 : (law f).real (Ico u v) = ∫ t in Ico u v, f t := hf.real_eq measurableSet_Ico
    rw [h2, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le, prim, prim,
      intervalIntegral.integral_interval_sub_left hf.integrable.intervalIntegrable
        hf.integrable.intervalIntegrable]
  have h3 := prim_strict hf hN hu hv h
  have h4 : (law f).real S + (law f).real (Ico u v) ≤ 1 := by
    rw [← measureReal_union (disjoint_left.2 fun x hx hx' => hS x hx' hx) measurableSet_Ico]
    exact measureReal_le_one
  linarith

/-- **Two pinned observations** for `n` observations. -/
theorem pinned_event (hf : Density f) (hI : Slow f I) (hm : MeasurableSet I)
    (h1 : (law f).real I < 1) (hη : 0 < η) : ∃ W : ℝ, 0 < W ∧ ∀ᶠ n : ℕ in atTop, ∀ c d : ℝ,
      c ∈ I → d ∈ I → 0 < c → c ≤ d → (∀ x ∈ Icc c d, lam f n x ≤ 1) →
        mass f n d - mass f n c = W → samples f n {X | ¬ ∃ x ∈ Icc c d,
          Pinned (mass f n) I X c x ∧ Pinned (mass f n) I X x d} ≤ ENNReal.ofReal η := by
  have := hf.prob
  obtain ⟨C, hC, T⟩ := Zone.Cut.transfer_event (sub_pos.2 h1)
  obtain ⟨M, hM, H⟩ := two_pinned
  obtain ⟨N, hN, H⟩ := H (η / (C + 1)) (by positivity)
  refine ⟨2 * N * M, by positivity, ?_⟩
  filter_upwards [T] with n T c d hc hd h0 hcd hlam hW
  have hP := hf.prob_samples n
  obtain ⟨S, h2, h3, h4⟩ := H f I n c d hf hI hc hd h0 hcd hlam hW
  have h5 := T (law f) I hm le_rfl _ (@MeasurableSet.compl _ _ (countField I) h2)
  have key : samples f n {X | ¬ ∃ x ∈ Icc c d, Pinned (mass f n) I X c x ∧
      Pinned (mass f n) I X x d} ≤ samples f n {X | draw n X ∈ Sᶜ} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_injective f n] with X hX hG hno
    exact hG (h4 n X hX hno)
  refine key.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).2 ?_)
  refine h5.trans ((mul_le_mul_of_nonneg_left h3 hC).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **Few observations** where a bounded number is expected. -/
theorem few_event (hf : Density f) (m : ℝ) (hδ : 0 < δ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    ∀ S : Set ℝ, MeasurableSet S → n * (law f).real S ≤ m →
      samples f n {X | ¬ (obs X S : ℝ) ≤ δ * √n} ≤ ENNReal.ofReal η := by
  have lim : Tendsto (fun n : ℕ => δ * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  filter_upwards [lim.eventually_ge_atTop (m / η), eventually_gt_atTop 0] with n hn hn0 S hS hm
  have hP := hf.prob_samples n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h0 : 0 < δ * √n := by positivity
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := samples f n)
    (.of_forall fun X : Fin n → ℝ => (Nat.cast_nonneg (obs X S) : (0 : ℝ) ≤ obs X S))
    ((Zone.Parts.obs_memLp hf hS).integrable (by norm_num)) (δ * √n)
  rw [(Zone.Parts.obs_moments hf hS).1] at h1
  refine (measure_mono (t := {X : Fin n → ℝ | δ * √n ≤ obs X S})
    fun X hX => (not_le.1 hX).le).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).2 ?_)
  have h2 : m ≤ δ * √n * η := (div_le_iff₀ hη).1 hn
  refine le_of_mul_le_mul_left ((h1.trans hm).trans h2) h0

/-! ### Parts of best histograms -/

theorem part_some (hf : Density f) (hn : 0 < n) (hs : IsBest f D X s) (hz : z ∈ s) (hw : w ∈ s)
    (hzw : z.1 < w.1) (hI : Icc z.1 w.1 ⊆ I) (hD : Icc z.1 w.1 ⊆ D) :
    ∃ t, Opt (mass f n) I X z (some w) t ∧ ∀ y ∈ t, y ∈ s := by
  obtain ⟨p, e, h, -, -⟩ := Edge.Err.core_opt hf hn hs
  obtain ⟨u, k, v, rfl⟩ := Gap.exists_split h.1.chain hz hw hzw
  have h2 := h.split.2
  rw [← List.cons_append] at h2
  refine ⟨_, (Edge.Out.opt_congr fun x hx => ?_).2 h2.split.1, fun y hy => ?_⟩
  · have hx : x ∈ Icc z.1 w.1 := ⟨hx.1, hx.2 w rfl⟩
    exact iff_of_true (hI hx) (hD hx)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto

theorem part_none (hf : Density f) (hn : 0 < n) (hs : IsBest f D X s) (hz : z ∈ s)
    (hb : ¬ BddAbove D) (hI : Ici z.1 ⊆ I) (hD : Ici z.1 ⊆ D) :
    ∃ t, Opt (mass f n) I X z none t ∧ ∀ y ∈ t, y ∈ s := by
  obtain ⟨p, e, h, he, -⟩ := Edge.Err.core_opt hf hn hs
  obtain rfl := he hb
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hz
  refine ⟨_, (Edge.Out.opt_congr fun x hx => ?_).2 h.split.2, fun y hy => ?_⟩
  · exact iff_of_true (hI hx.1) (hD hx.1)
  · exact List.mem_append_right _ hy

/-! ### The arm -/

theorem slow_sub (hN : Near k f R) (h0 : ∀ x ∈ I, 0 ≤ x) (hI : I.OrdConnected)
    (h : ∀ x ∈ I, 0 < x → x ∈ zone R k) : Slow f I :=
  ⟨h0, hI, fun x hx hp => hN.slow.pos x (h x hx hp) hp,
    fun x hx y hy hp hxy => hN.slow.fall x (h x hx hp) y (h y hy (hp.trans_le hxy)) hp hxy,
    fun x hx y hy hp hxy => hN.slow.rise x (h x hx hp) y (h y hy (hp.trans_le hxy)) hp hxy⟩

theorem zone_sub_domain (hN : Near k f R) (hD : IsDomain f D) : zone R k ⊆ D := fun x hx => by
  by_contra h
  exact (hN.slow.pos x hx (hN.pos_of_mem hx)).ne' (hD.support x h)

theorem obs_le {S T : Set ℝ} (h : S ⊆ T) : obs X S ≤ obs X T := by
  classical
  unfold Zone.Parts.obs
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h hi

theorem union_le {A B C E : Set (Fin n → ℝ)} (hδ : 0 < δ)
    (hA : samples f n A ≤ ENNReal.ofReal (δ / 4)) (hB : samples f n B ≤ ENNReal.ofReal (δ / 4))
    (hC : samples f n C ≤ ENNReal.ofReal (δ / 4)) (hE : samples f n E ≤ ENNReal.ofReal (δ / 4)) :
    samples f n (A ∪ B ∪ (C ∪ E)) ≤ ENNReal.ofReal δ := by
  have h0 : 0 ≤ δ / 4 := by positivity
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add hA hB))
    ((measure_union_le _ _).trans (add_le_add hC hE))).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem tip_pole (hN : Near .pole f R) (hf : Density f) (hD : IsDomain f D) (hδ : 0 < δ) :
    LMostly f δ fun n X => ∃ i j, X i ∈ zone R .pole ∧ X j ∈ zone R .pole ∧ X j ≠ X i ∧
      X j ∈ beyond (X i) .pole ∧ (obs X (beyond (X i) .pole) : ℝ) ≤ δ * √n ∧
      ∀ s, IsBest f D X s → (X i, upto X (X i)) ∈ s ∧ (X j, upto X (X j)) ∈ s := by
  have hR := hN.R_pos
  have hδ' : 0 < δ / 4 := by positivity
  set I := Icc 0 (R / 2)
  have hI : Slow f I := slow_sub hN (fun x hx => hx.1) ordConnected_Icc
    fun x hx h0 => ⟨h0, by linarith [hx.2]⟩
  have hID : I ⊆ D := by
    rw [show I = closure (Ioc 0 (R / 2)) from (closure_Ioc (by linarith)).symm]
    exact hD.closed.closure_subset_iff.2 fun x hx =>
      zone_sub_domain hN hD ⟨hx.1, by linarith [hx.2]⟩
  have z1 : R / 2 ∈ zone R .pole := ⟨by linarith, by linarith⟩
  have z2 : 3 / 4 * R ∈ zone R .pole := ⟨by linarith, by linarith⟩
  have hl1 : (law f).real I < 1 := law_lt hf hN (u := 5 / 8 * R) (v := 3 / 4 * R)
    ⟨by linarith, by linarith⟩ z2 (by linarith) fun x hx h => by linarith [hx.1, h.2]
  have hl2 : (law f).real (Iio 0) < 1 := law_lt hf hN z1 z2 (by linarith) fun x hx h => by
    have : x < 0 := h
    linarith [hx.1]
  obtain ⟨B, hB, hG⟩ := guard_event hf z1.1.le hl2 hl1 hδ'
  obtain ⟨W, hW, hP⟩ := pinned_event hf hI measurableSet_Icc hl1 hδ'
  have hK := (Gap.shared_likely hf hD (hN.curved (a := 0) (b := R) subset_rfl) (u := R / 4)
    (w := R / 2) (by linarith) (by linarith) (by linarith)).mostly hδ'
  have hpl := pole_place hf hN (b := R / 4) ⟨by linarith, by linarith⟩
    (V := 64 * B + 1) (by positivity) hW
  filter_upwards [hG, hP, hK, hpl, few_event hf (2 * (64 * B + 1) + W) hδ hδ',
    eventually_gt_atTop 0] with n hG hP hK ⟨c, d, h0, hcd, hd, hV, hm, hlam, hmd⟩ hF hn
  have hcI : c ∈ I := ⟨h0.le, by linarith⟩
  have hdI : d ∈ I := ⟨by linarith, by linarith⟩
  have hF := hF (Icc 0 d) measurableSet_Icc (by
    rw [Edge.Sparse.mass_Icc hf n (h0.le.trans hcd), show mass f n 0 = 0 by simp [mass], sub_zero]
    exact hmd)
  refine (measure_mono fun X hX => ?_).trans
    (union_le hδ hG (hP c d hcI hdI h0 hcd hlam hm) hK hF)
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
  obtain ⟨⟨g1, x, hx, ⟨i, hi, pi⟩, ⟨j, hj, pj⟩⟩, ⟨τ, hτ, g3⟩, g4⟩ := hno
  refine hX ⟨j, i, ⟨by linarith [hx.1, hj.1], by linarith [hj.2]⟩, ⟨by linarith [hi.1],
    by linarith [hx.2, hi.2]⟩, (hi.2.trans hj.1).ne, ⟨by linarith [hi.1], (hi.2.trans hj.1).le⟩,
    ?_, fun s hs => ?_⟩
  · refine le_trans ?_ g4
    exact_mod_cast obs_le (Icc_subset_Icc_right hj.2.le)
  · have hτs := g3 s hs
    obtain ⟨y, hy, hy0, hyc⟩ := g1.knot hf hI hD hn h0 hB (by linarith) hs
      ⟨_, hτs, by dsimp only; linarith [hτ.1], hτ.2.le⟩
    have hsub : Icc y.1 τ ⊆ I := Icc_subset_Icc hy0 hτ.2.le
    obtain ⟨t, ht, hts⟩ := part_some hf hn hs hy hτs (by dsimp only; linarith [hτ.1]) hsub
      (hsub.trans hID)
    exact ⟨hts _ (pj _ _ _ ht (hyc.trans hx.1) (fun q hq => by
        cases hq; dsimp only; linarith [hτ.1]) (by simp)),
      hts _ (pi _ _ _ ht hyc (fun q hq => by
        cases hq; dsimp only; linarith [hτ.1, hx.2]) (by simp))⟩

theorem tip_tail (hN : Near .tail f R) (hf : Density f) (hD : IsDomain f D) (hδ : 0 < δ) :
    LMostly f δ fun n X => ∃ i j, X i ∈ zone R .tail ∧ X j ∈ zone R .tail ∧ X j ≠ X i ∧
      X j ∈ beyond (X i) .tail ∧ (obs X (beyond (X i) .tail) : ℝ) ≤ δ * √n ∧
      ∀ s, IsBest f D X s → (X i, upto X (X i)) ∈ s ∧ (X j, upto X (X j)) ∈ s := by
  have hR := hN.R_pos
  have hδ' : 0 < δ / 4 := by positivity
  set I := Ici (R + 2)
  have hz {x : ℝ} (hx : R < x) : x ∈ zone R .tail := hx
  have hIz : ∀ x ∈ I, x ∈ zone R .tail := fun x hx => hz (by have : R + 2 ≤ x := hx; linarith)
  have hI : Slow f I := slow_sub hN (fun x hx => (hN.pos_of_mem (hIz x hx)).le) ordConnected_Ici
    fun x hx _ => hIz x hx
  have hID : I ⊆ D := fun x hx => zone_sub_domain hN hD (hIz x hx)
  have hbI : ¬ BddAbove I := not_bddAbove_Ici _
  have hl1 : (law f).real I < 1 := law_lt hf hN (hz (by linarith : R < R + 1))
    (hz (by linarith : R < R + 2)) (by linarith) fun x hx h => by
      have : R + 2 ≤ x := h
      linarith [hx.2]
  obtain ⟨W, hW, hP⟩ := pinned_event hf hI measurableSet_Ici hl1 hδ'
  have hK := (Gap.shared_likely hf hD (hN.curved (a := R + 1) (b := R + 5)
    fun x hx => hz (by linarith [hx.1])) (u := R + 2)
    (w := R + 3) (by linarith) (by linarith) (by linarith)).mostly hδ'
  have hpl := tail_place hf hN (b := R + 4) (hz (by linarith)) hW
  filter_upwards [hP, hK, hpl, few_event hf (W + 1) hδ hδ', eventually_gt_atTop 0]
    with n hP hK ⟨c, d, hc, hcd, hm, hlam, hmd⟩ hF hn
  have h0 : 0 < c := by linarith
  have hcI : c ∈ I := by change R + 2 ≤ c; linarith
  have hdI : d ∈ I := by change R + 2 ≤ d; linarith
  have hF := hF (Ici c) measurableSet_Ici (by
    have h2 : (law f).real (Ici c) = ∫ t in Ici c, f t := hf.real_eq measurableSet_Ici
    have h3 : whole f - prim f c = ∫ t in Ici c, f t := by
      rw [integral_Ici_eq_integral_Ioi, whole, prim, sub_eq_iff_eq_add',
        intervalIntegral.integral_interval_add_Ioi hf.integrable.integrableOn
          hf.integrable.integrableOn]
    rw [h2, ← h3]; exact hmd)
  refine (measure_mono fun X hX => ?_).trans
    (union_le hδ (measure_empty.trans_le zero_le) (hP c d hcI hdI h0 hcd hlam hm) hK hF)
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
  obtain ⟨⟨-, x, hx, ⟨i, hi, pi⟩, ⟨j, hj, pj⟩⟩, ⟨τ, hτ, g3⟩, g4⟩ := hno
  refine hX ⟨i, j, hz (by linarith [hi.1]), hz (by linarith [hj.1, hx.1]), (hi.2.trans hj.1).ne',
    (hi.2.trans hj.1).le, ?_, fun s hs => ?_⟩
  · refine le_trans ?_ g4
    exact_mod_cast obs_le (Ici_subset_Ici.2 hi.1.le)
  · have hsub : Ici τ ⊆ I := Ici_subset_Ici.2 hτ.1.le
    obtain ⟨t, ht, hts⟩ := part_none hf hn hs (g3 s hs) (fun h => hbI (h.mono hID)) hsub
      (hsub.trans hID)
    exact ⟨hts _ (pi _ _ _ ht (by dsimp only; linarith [hτ.2]) (by simp) fun _ => hbI),
      hts _ (pj _ _ _ ht (by dsimp only; linarith [hτ.2, hx.1]) (by simp) fun _ => hbI)⟩

/-- **Two common knots at observations near the tip.** -/
theorem _root_.TameBins.Last.tipKnot : TipKnot := by
  intro k f R D hN hf hD δ hδ
  cases k
  exacts [tip_pole hN hf hD hδ, tip_tail hN hf hD hδ]

end TameBins.Last.Tip

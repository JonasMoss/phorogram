module

public import TameBins.EdgeEnvelopePad
import Mathlib.Tactic

/-!
# The envelope in the Poisson model for best lists

`poissonEnvelope`: the envelope of `Envelope.zonePoisson` is a bound for all best lists, for a sample
of any size. The step from near-best partitions to best lists is `Envelope.envelops_of` for the padded
sample.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge
open OracleCount (Batch draw poissonSample countIn)
open OracleCount.CLT (countField countField_mono Moments no_point)
open FreeCuts (Knot)
open Rest (inside)

variable {f : ℝ → ℝ} {V : ℝ → ℝ} {I : Set ℝ} {n m : ℕ} {X : Fin m → ℝ} {p q x y : Knot}
  {e : Option Knot} {s u v w l : List Knot} {a b ε r : ℝ}

/-! ### Parts of best lists -/

theorem total_split (V : ℝ → ℝ) (p : Knot) (v : List Knot) : ∀ u : List Knot,
    total V (u ++ p :: v) = total V (u ++ [p]) + total V (p :: v)
  | [] => by simp [total]
  | [q] => by simp [total]
  | q :: r :: u => by
    have := total_split V p v (r :: u)
    simp only [List.cons_append, total] at this ⊢
    rw [this, add_assoc]

theorem total_middle (V : ℝ → ℝ) (x y : Knot) (u l v : List Knot) :
    total V (u ++ x :: (l ++ y :: v)) =
      total V (u ++ [x]) + (total V (x :: (l ++ [y])) + total V (y :: v)) := by
  rw [total_split V x _ u, ← List.cons_append, total_split V y v (x :: l), List.cons_append]

/-- A part of a list can be replaced. -/
theorem IsPart.replace (h : IsPart I X p e (u ++ x :: (l ++ y :: v)))
    (h' : IsPart I X x (some y) (x :: (w ++ [y]))) : IsPart I X p e (u ++ x :: (w ++ y :: v)) := by
  have h1 := List.isChain_split.1 h.chain
  have h2 := h1.2
  rw [← List.cons_append] at h2
  refine ⟨List.isChain_split.2 ⟨h1.1, ?_⟩, ?_, fun q hq => ?_, fun z hz => ?_⟩
  · rw [← List.cons_append]
    exact List.isChain_split.2 ⟨h'.chain, (List.isChain_split.1 h2).2⟩
  · have := h.first; cases u <;> simpa using this
  · have := h.last q hq
    rw [List.getLast?_append_of_ne_nil _ (by simp), ← List.cons_append,
      List.getLast?_append_of_ne_nil _ (by simp)] at this ⊢
    exact this
  · by_cases hw : z ∈ w
    · exact h'.mem z (by simp [hw])
    · refine h.mem z ?_
      simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto

theorem IsPart.middle (h : IsPart I X p e (u ++ x :: (l ++ y :: v))) :
    IsPart I X x (some y) (x :: (l ++ [y])) :=
  ⟨Gap.middle_steps h.chain, rfl, fun q hq => by
    cases hq; rw [← List.cons_append]; exact List.getLast?_concat .., fun z hz => h.mem z (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto)⟩

/-- **A part of a best list is best.** -/
theorem Opt.middle (h : Opt V I X p e (u ++ x :: (l ++ y :: v))) :
    Opt V I X x (some y) (x :: (l ++ [y])) := by
  refine ⟨h.1.middle, fun s' hs' => ?_⟩
  have hxy := (Gap.places h.1.chain).1
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hs'.first
  obtain ⟨w, rfl⟩ : ∃ w, t = w ++ [y] := by
    have h1 := hs'.last y rfl
    rcases List.eq_nil_or_concat t with rfl | ⟨w, z, rfl⟩
    · simp only [List.getLast?_singleton, Option.some_inj] at h1
      subst h1; exact absurd hxy (lt_irrefl _)
    · rw [List.concat_eq_append, ← List.cons_append, List.getLast?_concat, Option.some_inj] at h1
      exact ⟨w, by rw [List.concat_eq_append, h1]⟩
  have h2 := h.2 _ (h.1.replace hs')
  rw [total_middle, total_middle] at h2
  linarith

/-! ### The envelope -/

/-- **From near-best partitions to best lists**, for a sample of any size. -/
theorem inside_le (hf : Density f) (hn : 0 < n) (hX : Function.Injective X) (hab : a < b)
    (ha : ∀ i, X i ≠ a) (hb : ∀ i, X i ≠ b) (hc : ContinuousOn f (Icc a b)) (hε : 0 < ε)
    (hr : 0 ≤ r) (H : ∀ a' ∈ Envelope.ends a b, ∀ c' ∈ Envelope.ends a b, a ≤ a' → a' < c' → c' ≤ b →
      ∀ P, Envelope.NearBest f n (draw m X) a' c' ε P →
        ((OracleCount.AlmostSure.occ (draw m X) P).card : ℝ) ≤ r)
    (hI : Icc a b ⊆ I) (hs : Opt (mass f n) I X p e s) : (inside (Icc a b) s : ℝ) ≤ r := by
  obtain ⟨g, Y, h⟩ := exists_pad hf hn hX b
  have miss {t : ℝ} (ht : t ≤ b) (h0 : ∀ i, X i ≠ t) (i) : Y i ≠ t := by
    intro hi
    have h1 := h.count {t} (by simpa using ht)
    have h2 : countIn {t} (draw m X) = 0 := by
      by_contra h2
      obtain ⟨j, hj⟩ := OracleCount.AlmostSure.countIn_pos.1 (Nat.pos_of_ne_zero h2)
      exact h0 j hj
    exact (OracleCount.AlmostSure.countIn_pos.2 ⟨i, hi⟩).ne' (h1.trans h2)
  obtain ⟨F, hF, hgF⟩ := Envelope.exists_ext hab (h.contOn hc)
  have hE := Envelope.envelops_of h.dens' h.size' h.inj (miss hab.le ha) (miss le_rfl hb) hF hgF
    (show 0 < (n : ℝ) / (m + n : ℕ) * ε from mul_pos (div_pos (by exact_mod_cast hn)
      (by exact_mod_cast h.size')) hε) hr fun a' ha' c' hc' j1 j2 j3 P hP => by
        have h1 := (h.nearBest j3).1 (hP.eqOn hgF j1 j3)
        rw [h.occ_eq h1.part j3]
        exact H a' ha' c' hc' j1 j2 j3 P h1
  rcases Envelope.inside_eq (a := a) (b := b) hs.1.chain with h0 | ⟨u, x, l, y, v, rfl, h1, h2, h3⟩
  · rw [h0]; simpa using hr
  · rw [h3]
    exact hE.part I hI x y _ h1 h2 ((h.opt_iff h2).1 hs.middle)

/-- Powers and `L^k`. -/
theorem memLp_of_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {A : ℕ → ℝ}
    (h : Moments P Z A) (k : ℕ) (hk : k ≠ 0) : MemLp Z k P := by
  refine (integrable_norm_rpow_iff h.meas.aestronglyMeasurable (by exact_mod_cast hk)
    (by simp)).1 ((h.int k).congr (.of_forall fun X => ?_))
  simp only [Real.norm_of_nonneg (h.nonneg _), ENNReal.toReal_natCast, Real.rpow_natCast]

/-- **The envelope in the Poisson model.** -/
theorem poissonEnvelope : PoissonEnvelope := by
  obtain ⟨M, hM, h⟩ := Envelope.zonePoisson
  have m2 := hM 2
  have m6 := hM 6
  set C := 1 + 2 * (M 2 + M 6) with hC
  have C1 : 1 ≤ C := by rw [hC]; linarith
  refine ⟨C, by linarith, fun f n φ S a b hf hn hab hφ hS hL hb hs => ?_⟩
  have := hf.prob
  have : NullSingletonClass (law f) := by unfold law; infer_instance
  have hab' := sub_pos.2 hab
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Z, h1, h2, h3⟩ := h f φ S a b n _ (Envelope.ends_countable a b) hn hf hab hφ hS hL hb hs
  have k0 : 0 < Zone.units n φ S a b := div_pos hab' (Zone.unit_pos hn hφ hS)
  set ν := n * φ * (b - a) with hν
  have v0 : 0 < ν := by positivity
  rw [mul_assoc C]
  set B := (1 + Zone.units n φ S a b) * ν with hB
  have B0 : 0 < B := by positivity
  have sq := Real.sq_sqrt B0.le
  refine ⟨Z, h1.mono (countField_mono Ico_subset_Icc_self) le_rfl, h2.nonneg,
    memLp_of_moments h2 6 (by norm_num), (h2.le 2).trans ?_, fun h4 => (h2.le 6).trans ?_, ?_⟩
  · rw [sq, hC]; nlinarith [mul_nonneg m6 B0.le]
  · have hB1 : 1 ≤ B := by rw [hB]; nlinarith [mul_pos k0 v0]
    have h5 : √B ^ 6 = B ^ 3 := by rw [← sq]; ring_nf; rw [Real.sqrt_sq (Real.sqrt_nonneg B)]
    have h6 : B ≤ B ^ 3 := le_self_pow₀ hB1 (by norm_num)
    have h7 : C ≤ C ^ 3 := le_self_pow₀ C1 (by norm_num)
    rw [h5, mul_pow C B]
    calc _ ≤ M 6 * (B ^ 3 + B ^ 3) := by gcongr
      _ = 2 * M 6 * B ^ 3 := by ring
      _ ≤ C * B ^ 3 := by gcongr; rw [hC]; linarith
      _ ≤ _ := by gcongr
  · have hc : ContinuousOn f (Icc a b) := (LipschitzOnWith.of_dist_le_mul (K := ⟨S, hS.le⟩)
      fun x hx y hy => by rw [Real.dist_eq, Real.dist_eq]; exact hs x hx y hy).continuousOn
    filter_upwards [OracleCount.poissonSample_injective (μ := law f) n,
      no_point (law f) n a, no_point (law f) n b] with w hw hwa hwb I hI p e s hs
    exact inside_le hf hn hw hab hwa hwb hc hφ (h2.nonneg w) (h3 w) hI hs

end TameBins.Edge

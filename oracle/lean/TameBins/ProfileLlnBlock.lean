module

public import TameBins.ProfileLlnSite
import Mathlib.Tactic

/-!
# The law of large numbers: a site has positive probability

See `ProfileLlnSite`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open Greedy (gapLaw points time)
open TameBins.Sparse (num)

/-- A block at the integer `b`, with guards up to the distance `l` on the left and `r` on the
right. -/
structure Site (G l r : ℕ) (Ξ : Set ℝ) (b : ℕ) : Prop where
  before : num Ξ (Ioc b (b + G)) = 0
  one : num Ξ (Ioc (b + G) (b + G + 1)) = 1
  after : num Ξ (Ioc (b + G + 1) (b + 2 * G + 1)) = 0
  left : ∀ m < l, (num Ξ (Ioc (b - m - 1) b) : ℝ) ≤ 3 / 2 * m + 20
  right : ∀ m < r, (num Ξ (Ioc (b + 2 * G + 1) (b + 2 * G + 1 + m + 1)) : ℝ) ≤ 20 + 2 * m

theorem num_mono {Ξ I J : Set ℝ} (h : (Ξ ∩ J).Finite) (hIJ : I ⊆ J) : num Ξ I ≤ num Ξ J :=
  ncard_le_ncard (inter_subset_inter_right _ hIJ) h

/-- Split an interval into cells. -/
theorem num_cells {Ξ : Set ℝ} (h : Ξ.Finite) {a a' : ℕ} (ha : a ≤ a') :
    num Ξ (Ioc a a') = ∑ j ∈ Finset.Ico a a', num Ξ (Ioc j (j + 1)) := by
  induction a', ha using Nat.le_induction with
  | base => simp [num]
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ← ih, num, num, num, ← ncard_union_eq _
      (h.subset inter_subset_left) (h.subset inter_subset_left), ← inter_union_distrib_left]
    · push_cast
      rw [Ioc_union_Ioc_eq_Ioc (by exact_mod_cast hk) (by linarith)]
    · exact Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2.1))

theorem finite_window {w : ℕ → ℝ} (hw : Greedy.Good w) (L : ℝ) : (points w ∩ Ioc 0 L).Finite := by
  obtain ⟨n, hn⟩ := Gaps.exists_chain hw L
  refine ((finite_Iio n).image fun i => time w (i + 1)).subset ?_
  rintro _ ⟨⟨i, rfl⟩, h1, h2⟩
  have h3 := hn.2
  rw [zero_add] at h3
  have := (Greedy.time_strictMono hw.1).lt_iff_lt.1 (h2.trans_lt h3)
  exact ⟨i, by simpa using this, rfl⟩

theorem sum_val {W a a' : ℕ} (h : a' ≤ W) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin W => (j : ℕ) ∈ Finset.Ico a a'), g j =
      ∑ j ∈ Finset.Ico a a', g j := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j ∈ Finset.Ico a a' then g j else 0)
    W, ← Finset.sum_filter]
  congr 1; ext j; simp; omega

theorem card_val {W a a' : ℕ} (h : a' ≤ W) :
    (Finset.univ.filter (fun j : Fin W => (j : ℕ) ∈ Finset.Ico a a')).card = a' - a := by
  have := sum_val (a := a) h fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at this
  exact_mod_cast this

/-- The counts of a site. -/
def Counts (G H : ℕ) (c : Fin (2 * H + 2 * G + 1) → ℕ) : Prop :=
  ((∀ j ∈ (Finset.univ.filter fun j : Fin (2 * H + 2 * G + 1) => (j : ℕ) ∈ Finset.Ico H (H + G)) ∪
      Finset.univ.filter fun j : Fin (2 * H + 2 * G + 1) =>
        (j : ℕ) ∈ Finset.Ico (H + G + 1) (H + 2 * G + 1), c j = 0) ∧ c ⟨H + G, by omega⟩ = 1) ∧
  (∀ m < H, ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * H + 2 * G + 1) =>
      (j : ℕ) ∈ Finset.Ico (H - m - 1) H), (c j : ℝ) ≤ 3 / 2 * m + 20) ∧
  ∀ m < H, ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * H + 2 * G + 1) =>
    (j : ℕ) ∈ Finset.Ico (H + 2 * G + 1) (H + 2 * G + 1 + m + 1)), (c j : ℝ) ≤ 20 + 2 * m

theorem geom_sum_le (H : ℕ) (h : ℝ) (h0 : 0 ≤ h) :
    ∑ m ∈ Finset.range H, h * (1 / 1000 * (9 / 10 : ℝ) ^ m) ≤ h / 100 := by
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have := Sparse.Prob.geom_le (r := 9 / 10) (by norm_num) (by norm_num) H
  norm_num at this
  nlinarith

theorem counts_fail (G H : ℕ) : (cells (2 * H + 2 * G + 1)).real {c | ¬Counts G H c} ≤
    1 - Real.exp (-1) ^ (2 * G + 1) / 2 := by
  set W := 2 * H + 2 * G + 1
  set V : Finset (Fin W) := (Finset.univ.filter fun j : Fin W => (j : ℕ) ∈ Finset.Ico H (H + G)) ∪
      Finset.univ.filter fun j : Fin W => (j : ℕ) ∈ Finset.Ico (H + G + 1) (H + 2 * G + 1) with hV
  set j₁ : Fin W := ⟨H + G, by omega⟩
  have hj : j₁ ∉ V := by simp [hV, j₁]
  have hc : V.card ≤ 2 * G := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [card_val (by omega), card_val (by omega)]; omega
  set h := Real.exp (-1) ^ (V.card + 1) with hh
  have hh0 : 0 < h := by positivity
  have hh1 : Real.exp (-1) ^ (2 * G + 1) ≤ h :=
    pow_le_pow_of_le_one (by positivity) (Real.exp_le_one_iff.2 (by norm_num)) (by omega)
  have a0 : (cells W).real {c | (∀ j ∈ V, c j = 0) ∧ c j₁ = 1}ᶜ = 1 - h := by
    rw [measureReal_compl (cells_meas _), site_only hj, probReal_univ]
  let FL (m : ℕ) : Set (Fin W → ℕ) := {c | ((∀ j ∈ V, c j = 0) ∧ c j₁ = 1) ∧
    3 / 2 * (m : ℝ) + 20 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin W =>
      (j : ℕ) ∈ Finset.Ico (H - m - 1) H), (c j : ℝ)}
  let FR (m : ℕ) : Set (Fin W → ℕ) := {c | ((∀ j ∈ V, c j = 0) ∧ c j₁ = 1) ∧
    20 + 2 * (m : ℝ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin W =>
      (j : ℕ) ∈ Finset.Ico (H + 2 * G + 1) (H + 2 * G + 1 + m + 1)), (c j : ℝ)}
  have a1 : ∀ m ∈ Finset.range H, (cells W).real (FL m) ≤ h * (1 / 1000 * (9 / 10) ^ m) := by
    intro m hm
    have hm := Finset.mem_range.1 hm
    refine (site_joint (θ := 3 / 2) (by norm_num) hj (by simp [j₁]) ?_ _).trans ?_
    · rw [Finset.disjoint_left]
      intro j; simp [hV]; omega
    · refine mul_le_mul_of_nonneg_left ?_ hh0.le
      rw [card_val (by omega), show H - (H - m - 1) = m + 1 by omega]
      push_cast; exact bound_left m
  have a2 : ∀ m ∈ Finset.range H, (cells W).real (FR m) ≤ h * (1 / 1000 * (9 / 10) ^ m) := by
    intro m hm
    have hm := Finset.mem_range.1 hm
    refine (site_joint (θ := 2) (by norm_num) hj (by simp [j₁]; omega) ?_ _).trans ?_
    · rw [Finset.disjoint_left]
      intro j; simp [hV]; omega
    · refine mul_le_mul_of_nonneg_left ?_ hh0.le
      rw [card_val (by omega), show H + 2 * G + 1 + m + 1 - (H + 2 * G + 1) = m + 1 by omega]
      push_cast; exact bound_right m
  have hs : {c | ¬Counts G H c} ⊆ {c | (∀ j ∈ V, c j = 0) ∧ c j₁ = 1}ᶜ ∪
      ((⋃ m ∈ Finset.range H, FL m) ∪ ⋃ m ∈ Finset.range H, FR m) := by
    intro c hc
    by_contra H'
    simp only [mem_union, not_or, mem_compl_iff, not_not, mem_iUnion, not_exists] at H'
    obtain ⟨b0, b1, b2⟩ := H'
    refine hc ⟨b0, fun m hm => ?_, fun m hm => ?_⟩
    · by_contra h1
      exact b1 m (Finset.mem_range.2 hm) ⟨b0, (not_le.1 h1).le⟩
    · by_contra h1
      exact b2 m (Finset.mem_range.2 hm) ⟨b0, (not_le.1 h1).le⟩
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  have a3 := (measureReal_biUnion_finset_le (μ := cells W) (Finset.range H) FL).trans
    ((Finset.sum_le_sum a1).trans (geom_sum_le H h hh0.le))
  have a4 := (measureReal_biUnion_finset_le (μ := cells W) (Finset.range H) FR).trans
    ((Finset.sum_le_sum a2).trans (geom_sum_le H h hh0.le))
  have a5 := measureReal_union_le (μ := cells W) (⋃ m ∈ Finset.range H, FL m)
    (⋃ m ∈ Finset.range H, FR m)
  rw [a0]
  linarith

/-- **A site has positive probability**, whatever the length `H` of the guards. -/
theorem site_fail (G H : ℕ) :
    gapLaw {w | ¬Site G H H (points w ∩ Ioc 0 ((2 * H + 2 * G + 1 : ℕ) : ℝ)) H} ≤
      ENNReal.ofReal (1 - Real.exp (-1) ^ (2 * G + 1) / 2) := by
  set W := 2 * H + 2 * G + 1 with hW
  let q (Ξ : Fin W → Set ℝ) : Prop := ¬Counts G H fun i => (Ξ i).ncard
  have h1 : gapLaw {w | ¬Site G H H (points w ∩ Ioc 0 (W : ℝ)) H} ≤
      gapLaw {w | q fun i => (· - (i : ℝ) * 1) '' (points w ∩ Ioc (i * 1) ((i + 1) * 1))} := by
    refine measure_mono_ae ?_
    filter_upwards [Greedy.ae_good] with w hw hS hC
    refine hS ?_
    have hf := finite_window hw W
    set Ξ := points w ∩ Ioc 0 (W : ℝ)
    let c (j : ℕ) : ℕ := num Ξ (Ioc j (j + 1))
    have e : (fun i : Fin W => ((· - (i : ℝ) * 1) '' (points w ∩ Ioc (i * 1) ((i + 1) * 1))).ncard) =
        fun i : Fin W => c i := by
      funext i
      rw [ncard_image_of_injective _ sub_left_injective]
      simp only [c, num, Ξ, mul_one]
      congr 1; ext x
      have : ((i : ℕ) : ℝ) + 1 ≤ W := by exact_mod_cast i.2
      have := i.1.cast_nonneg (α := ℝ)
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith, by linarith⟩, h2, h3⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    rw [e] at hC
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hC
    have zero : ∀ a a' : ℕ, a ≤ a' → (∀ j ∈ Finset.Ico a a', c j = 0) → num Ξ (Ioc a a') = 0 :=
      fun a a' ha h => by rw [num_cells hf ha]; exact Finset.sum_eq_zero h
    have some : ∀ a a' : ℕ, a ≤ a' → a' ≤ W → (num Ξ (Ioc a a') : ℝ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin W => (j : ℕ) ∈ Finset.Ico a a'), (c j : ℝ) :=
      fun a a' ha hW => by
        rw [num_cells hf ha, sum_val hW fun j => (c j : ℝ)]; push_cast; rfl
    refine ⟨?_, ?_, ?_, fun m hm => ?_, fun m hm => ?_⟩
    · have := zero H (H + G) (by omega) fun j hj => h1 ⟨j, by
        have := Finset.mem_Ico.1 hj; omega⟩ (by simp at hj ⊢; omega)
      simpa using this
    · simpa [c] using h2
    · have := zero (H + G + 1) (H + 2 * G + 1) (by omega) fun j hj => h1 ⟨j, by
        have := Finset.mem_Ico.1 hj; omega⟩ (by simp at hj ⊢; omega)
      simpa using this
    · have := (some (H - m - 1) H (by omega) (by omega)).trans_le (h3 m hm)
      rwa [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, ← sub_sub] at this
    · have := (some (H + 2 * G + 1) (H + 2 * G + 1 + m + 1) (by omega) (by omega)).trans_le (h4 m hm)
      simpa using this
  refine h1.trans ((stretch_goal 1 one_pos W q).trans ?_)
  have hm : ∀ _ : Fin W, AEMeasurable (cnt 1) gapLaw := fun _ => aemeasurable_cnt zero_le_one
  have h2 : (Measure.pi fun _ : Fin W => gapLaw).map (fun v i => cnt 1 (v i)) = cells W := by
    have : ∀ _ : Fin W, SigmaFinite (gapLaw.map (cnt 1)) := fun _ => by
      rw [map_cnt zero_le_one]; infer_instance
    rw [Measure.pi_map_pi hm, map_cnt zero_le_one, Real.toNNReal_one]; rfl
  have h3 : AEMeasurable (fun (v : Fin W → ℕ → ℝ) i => cnt 1 (v i))
      (Measure.pi fun _ : Fin W => gapLaw) := AEMeasurable.of_eval fun i =>
    (hm i).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  refine (Measure.le_map_apply h3 {c | ¬Counts G H c}).trans ?_
  rw [h2]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by
    have : Real.exp (-1) ^ (2 * G + 1) ≤ 1 :=
      pow_le_one₀ (by positivity) (Real.exp_le_one_iff.2 (by norm_num))
    linarith)).2 (counts_fail G H)

end TameBins.Profile.Lln

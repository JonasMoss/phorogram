module

public import TameBins.SparseEndsThin
public import TameBins.SparseEndsCover
import Mathlib.Tactic

/-!
# The ends of a density with index one

`ends_goal`: the far regions `n ψ < δ` at the ends of index one are far frames, they carry
`n * farMass` up to a factor that tends to one, and all other places meet few bins.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse
open TameBins.Exhaust (seg)

namespace Ends

variable {f : ℝ → ℝ} {e : End} {D : Set ℝ} {δ v a : ℝ} {n : ℕ}

/-! ## The far region as a frame -/

def left (e : End) (v : ℝ) : ℝ := if e.ρ = 1 then Real.exp v else e.σ * e.z

def right (e : End) (v : ℝ) : EReal :=
  if e.ρ = 1 then ⊤ else ((e.σ * e.z + Real.exp (-v) : ℝ) : EReal)

theorem mem_seg (e : End) (v x : ℝ) : x ∈ seg (left e v) (right e v) ↔ e.σ * x ∈ e.arm v := by
  have h0 : e.σ * (e.σ * x) = x := by rw [← mul_assoc, e.sq_dir, one_mul]
  rcases e.rho with h | h
  · rw [e.mem_arm_top h, h0, seg, left, right, ite_eq_left h, ite_eq_left h]
    simp [EReal.coe_lt_top]
  · have h1 : e.ρ ≠ 1 := by rw [h]; norm_num
    rw [e.mem_arm_zero h, mul_sub, h0, seg, left, right, ite_eq_right h1, ite_eq_right h1]
    simp only [mem_ofPred_eq, EReal.coe_lt_coe_iff]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

theorem side_eq (e : End) (v : ℝ) : side e.σ (left e v) (right e v) = e.arm v := by
  ext x
  rw [side, mem_ofPred_eq, mem_seg, ← mul_assoc, e.sq_dir, one_mul]

theorem measurePreserving_dir (e : End) :
    MeasurePreserving (fun x : ℝ => e.σ * x) volume volume := by
  rcases e.dir with h | h
  · simp only [h, one_mul]; exact MeasurePreserving.id volume
  · simpa [h] using Measure.measurePreserving_neg (volume : Measure ℝ)

theorem density_dir (hf : Density f) (e : End) : Density fun x => f (e.σ * x) := by
  have hm := measurePreserving_dir e
  have he : MeasurableEmbedding fun x : ℝ => e.σ * x := measurableEmbedding_mulLeft₀ e.dir_ne
  refine ⟨hf.meas.comp (measurable_const_mul _), fun x => hf.nonneg _,
    (hm.integrable_comp_emb he).2 hf.integrable, ?_⟩
  rw [hm.integral_comp he f, hf.total]

theorem isDomain_dir (hD : IsDomain f D) (e : End) :
    IsDomain (fun x => f (e.σ * x)) {x | e.σ * x ∈ D} := by
  refine ⟨hD.closed.preimage (continuous_const_mul e.σ), ⟨fun x hx y hy w hw => ?_⟩,
    fun x hx => hD.support _ hx⟩
  rcases e.dir with h | h
  · simp only [h, one_mul, mem_ofPred_eq] at hx hy ⊢
    exact hD.interval.out hx hy hw
  · simp only [h, neg_one_mul, mem_ofPred_eq] at hx hy ⊢
    exact hD.interval.out hy hx ⟨neg_le_neg hw.2, neg_le_neg hw.1⟩

theorem frame (hf : Density f) (hD : IsDomain f D) (h : Arm f e a) (hv : a ≤ v)
    (h1 : n * e.psi f v ≤ δ) (hn : 1 ≤ n) :
    Frame (fun x => f (e.σ * x)) {x | e.σ * x ∈ D} n δ (e.σ * e.z) (left e v) (right e v)
      (n * ∫ u in Ioi v, e.psi f u) := by
  have hs : ∀ x ∈ seg (left e v) (right e v), ∃ u, v < u ∧ e.pt u = e.σ * x := fun x hx =>
    (mem_seg e v x).1 hx
  refine ⟨density_dir hf e, isDomain_dir hD e, hn, ?_, ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · unfold left
    split_ifs with h2
    · have hz : e.z = 0 := by
        rcases e.kind with h3 | h3
        · exact h3.2
        · rw [h2] at h3; norm_num at h3
      rw [hz, mul_zero]; exact (Real.exp_pos v).le
    · exact le_rfl
  · unfold left right
    split_ifs
    · exact EReal.coe_lt_top _
    · exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ (Real.exp_pos _))
  · obtain ⟨u, hu, h2⟩ := hs x hx
    simp only [← h2]
    exact h.pos u (hv.trans hu.le)
  · obtain ⟨u, hu, h2⟩ := hs x hx
    have h3 := (h.smooth u (hv.trans hu.le)).continuousAt
    rw [h2] at h3
    exact (h3.comp (f := fun x => e.σ * x)
      (continuous_const_mul e.σ).continuousAt).continuousWithinAt
  · obtain ⟨u, hu, h2⟩ := hs x hx
    have h3 : x - e.σ * e.z = Real.exp (e.ρ * u) := by
      rw [← e.mul_pt, h2, mul_sub, ← mul_assoc, e.sq_dir, one_mul]
    simp only [← h2, h3]
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_left (h.antitone hv (hv.trans hu.le) hu.le) (Nat.cast_nonneg n)
  · have he : MeasurableEmbedding fun x : ℝ => e.σ * x := measurableEmbedding_mulLeft₀ e.dir_ne
    have h2 := (measurePreserving_dir e).setIntegral_preimage_emb he f (e.arm v)
    have h3 : (fun x => e.σ * x) ⁻¹' e.arm v = seg (left e v) (right e v) := by
      ext x; exact (mem_seg e v x).symm
    rw [h3] at h2
    rw [h2, End.arm, e.setIntegral_slice measurableSet_Ioi]

/-- The far region is a part of the set of `farMass`. -/
theorem arm_far (hf : Density f) (h : Arm f e a) (hv : a ≤ v) (h1 : n * e.psi f v ≤ δ)
    (hδ : δ ≤ 1) : e.arm v ⊆ Far f n := by
  rintro _ ⟨u, hu, rfl⟩
  have hu' : a ≤ u := hv.trans (le_of_lt hu)
  have h2 := mul_le_mul_of_nonneg_right (h.upper u hu') (hf.nonneg (e.pt u))
  have h3 := h.antitone hv hu' (le_of_lt hu)
  exact ((mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg n)).trans h1).trans hδ

end Ends

open Ends

/-- **The ends.** -/
theorem ends_goal : EndsGoal := by
  intro f D hf hl hD hind
  have hd := hf.density
  have := isProb hd
  obtain ⟨H, E, a, Q, R, hH, hE, hdis, hQ, hmild, hR, hcov⟩ := exists_cover hf hl hD
  have hne : H.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    obtain ⟨C, -, hC, -⟩ := hmild
    refine index_ne_one hf E hE hQ hC hR (fun x => ?_) hind
    simpa [h0] using hcov x
  let g : Fin H.card ≃ H := H.equivFin.symm
  have hg : ∀ i, Arm f (g i).1 a ∧ Slow ((g i).1.psi f) a := fun i => hH _ (g i).2
  refine ⟨H.card, fun i => (g i).1.σ, fun i => (g i).1.σ * (g i).1.z, hne.card_pos,
    fun i => (g i).1.dir, fun δ hδ hδ2 => ?_⟩
  choose v hv using fun i => (hg i).2.exists_level hδ
  set Y : Fin H.card → ℕ → ℝ := fun i => beyond ((g i).1.psi f) (v i) with hY
  have hv' : ∀ᶠ n : ℕ in atTop, ∀ i, a ≤ v i n ∧ n * (g i).1.psi f (v i n) = δ :=
    eventually_all.2 hv
  have hY0 : ∀ i n, 0 ≤ Y i n := fun i n => mul_nonneg (Nat.cast_nonneg n)
    (setIntegral_nonneg measurableSet_Ioi fun u _ => psi_nonneg hd _ u)
  have hYle : ∀ i n, Y i n ≤ ∑ i, Y i n := fun i n =>
    Finset.single_le_sum (f := fun i => Y i n) (fun i _ => hY0 i n) (Finset.mem_univ i)
  have hBig : Big fun n => ∑ i, Y i n := fun β hβ => by
    let i₀ : Fin H.card := ⟨0, hne.card_pos⟩
    filter_upwards [(hg i₀).2.beyond_pow (hv i₀) hδ hβ] with n hn using hn.trans (hYle i₀ n)
  set A : ℕ → Set ℝ := fun n => ⋃ i, side (g i).1.σ (left (g i).1 (v i n)) (right (g i).1 (v i n))
    with hA
  have hAeq : ∀ n, A n = ⋃ i, (g i).1.arm (v i n) := fun n => iUnion_congr fun i => side_eq _ _
  -- the complement of the far regions is thin
  have hthin : Thin D f (fun n => ∑ i, Y i n) fun n => (A n)ᶜ := by
    have h1 := rest_thin hf hQ hmild hR hBig
    have h2 := Thin.biUnion hd E (S := fun e _ => e.arm a) fun e he =>
      light_thin hd hD (hE e he).1 (hE e he).2 hBig
    have h3 := Thin.biUnion hd Finset.univ (S := fun i n => (g i).1.pt '' Ioc a (v i n))
      fun i _ => middle_thin hd hD (hg i).1 (hg i).2 hδ (hv i) (.of_forall fun n => hYle i n)
    refine ((h1.union hd h2).union hd h3).mono hd (.of_forall fun n x hx => ?_)
    rcases hcov x with h4 | ⟨e, he, u, hu, rfl⟩ | ⟨e, he, h4⟩
    · exact .inl (.inl h4)
    · refine .inr (mem_iUnion₂.2 ⟨g.symm ⟨e, he⟩, Finset.mem_univ _, ?_⟩)
      have h5 : (g (g.symm ⟨e, he⟩)).1 = e := by simp
      rw [h5]
      refine mem_image_of_mem _ ⟨hu, not_lt.1 fun h6 => hx ?_⟩
      rw [hAeq]
      refine mem_iUnion.2 ⟨g.symm ⟨e, he⟩, ?_⟩
      rw [h5]
      exact mem_image_of_mem _ h6
    · exact .inl (.inr (mem_iUnion₂.2 ⟨e, he, h4⟩))
  obtain ⟨κ, hκ, hκ0⟩ := hthin
  have hdisj : ∀ᶠ n in atTop, Pairwise fun i j =>
      Disjoint ((g i).1.arm (v i n)) ((g j).1.arm (v j n)) := by
    filter_upwards [hv'] with n hn i j hij
    refine (hdis _ (g i).2 _ (g j).2 fun h => hij (g.injective (Subtype.ext h))).mono
      ((g i).1.arm_mono (hn i).1) ((g j).1.arm_mono (hn j).1)
  refine ⟨fun i n => left (g i).1 (v i n), fun i n => right (g i).1 (v i n), Y, κ, fun i => ?_, ?_,
    fun i => (hg i).2.beyond_div (hv i), fun i => (hg i).2.beyond_pow (hv i) hδ (by norm_num), ?_,
    hκ.mono fun n hn => hn.1, hκ0⟩
  · filter_upwards [hv i, eventually_ge_atTop 1] with n hn h1
    exact frame hd hD (hg i).1 hn.1 hn.2.le h1
  · filter_upwards [hdisj] with n hn i j hij
    simp only [side_eq]
    exact hn hij
  -- the ratio with `farMass`
  have hratio : ∀ᶠ n : ℕ in atTop, 0 < ∑ i, Y i n ∧ ∑ i, Y i n ≤ n * farMass f n ∧
      n * farMass f n ≤ ∑ i, Y i n + κ n := by
    filter_upwards [hv', hdisj, hκ, hBig 0 one_pos] with n h1 h2 h3 h4
    rw [Real.rpow_zero] at h4
    have hm : MeasurableSet (A n) := by
      rw [hAeq]; exact MeasurableSet.iUnion fun i => ((g i).1.isOpen_arm _).measurableSet
    have hsub : A n ⊆ Far f n := by
      rw [hAeq]
      exact iUnion_subset fun i => arm_far hd (hg i).1 (h1 i).1 (h1 i).2.le (by linarith)
    have h5 : n * (law f).real (A n) = ∑ i, Y i n := by
      rw [hAeq, measureReal_iUnion_fintype (fun i j hij => h2 hij)
        fun i => ((g i).1.isOpen_arm _).measurableSet, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [End.arm, law_slice hd _ measurableSet_Ioi]; rfl
    have h6 : (law f).real (Far f n ∩ A n) + (law f).real (Far f n \ A n) = farMass f n :=
      measureReal_inter_add_sdiff hm
    rw [inter_eq_self_of_subset_right hsub] at h6
    have h7 : Far f n \ A n = (A n)ᶜ ∩ Far f n := by rw [sdiff_eq, inter_comm]
    have h8 := h3.2
    rw [← h7] at h8
    rw [← h6, mul_add, h5]
    have h9 : 0 ≤ n * (law f).real (Far f n \ A n) :=
      mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg
    exact ⟨one_pos.trans_le h4, by linarith, by linarith⟩
  have hlim : Tendsto (fun n => 1 + κ n / ∑ i, Y i n) atTop (𝓝 1) := by
    simpa using hκ0.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hratio] with n hn
    rw [le_div_iff₀ hn.1, one_mul]; exact hn.2.1
  · filter_upwards [hratio] with n hn
    rw [div_le_iff₀ hn.1, add_mul, one_mul, div_mul_cancel₀ _ hn.1.ne']; exact hn.2.2

end TameBins.Sparse

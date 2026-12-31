module
public import WidthPower.Crude
public import Penalised.BoundaryFamily
import Mathlib.Tactic

/-! The score without its price, under refinement and under a local repair. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised
open Penalised.Extreme.Fast Penalised.Extreme.Fast.Bias

variable {n : ℕ} {X : Fin n → ℝ} {B C D : Bins} {a p w M K z v L : ℝ}

/-- The likelihood part of the criterion, per observation. -/
def raw (a : ℝ) (X : Fin n → ℝ) (B : Bins) := ∑ e ∈ B, (e.2-e.1)*phi a (sampleHeight X e.1 e.2)

theorem criterion_raw : criterion a p X B = n*raw a X B - p*penalty a X B := rfl

/-- Refinement raises the raw score by the integrated divergence. -/
theorem raw_refine (hB : FreePartition B) (hC : FreePartition C) (hr : Refines C B) :
    raw a X C - raw a X B =
      ∫ x in Ico (0:ℝ) 1, dev a (histogram X C x) (histogram X B x) := by
  classical
  have h := (step_zone (q := fun _ => True) hB hC hr
    (G := fun x => dev a (histogram X C x) (histogram X B x))
    (c := fun e => dev a (histogram X C e.1) (histogram X B e.1)) (fun e he x hx => by
      obtain ⟨b,-,-,hv⟩ := child_values hB hC hr X he
      have hl := (hC.proper e he).2.1
      simp only [(hv x hx).1,(hv x hx).2,(hv e.1 ⟨le_rfl,hl⟩).1,(hv e.1 ⟨le_rfl,hl⟩).2])).2
  rw [zone_true hB] at h
  rw [h,Finset.filter_true]
  have h2 (b) (hb : b ∈ B) : ∑ e ∈ children C b, (e.2-e.1)*dev a (histogram X C e.1)
      (histogram X B e.1) = (∑ e ∈ children C b, (e.2-e.1)*phi a (sampleHeight X e.1 e.2)) -
        (b.2-b.1)*phi a (sampleHeight X b.1 b.2) := by
    rw [← child_dev hr hB hC hb X a]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hec,h1,h2⟩ := Finset.mem_filter.mp he
    have hl := (hC.proper e hec).2.1
    rw [hC.histogram_eq X hec ⟨le_rfl,hl⟩,hB.histogram_eq X hb ⟨h1,hl.trans_le h2⟩]
  rw [Finset.sum_congr rfl h2,Finset.sum_sub_distrib,hr.sum_children hB hC]
  rfl

theorem raw_center (hC : FreePartition C) (v : ℝ) :
    IntegrableOn (fun x => dev a (histogram X C x) v) (Ico 0 1) ∧
    raw a X C = (∫ x in Ico (0:ℝ) 1, dev a (histogram X C x) v) + phi a v +
      psi a v*(sampleMass X 0 1 - v) := by
  classical
  have hu : FreePartition ({(0,1)} : Bins) := (unit_partition (G := 1) (by decide)).free
  have hr := refines_unit hC
  have hs := step_zone (q := fun _ => True) hu hC hr
    (G := fun x => dev a (histogram X C x) v) (c := fun e => dev a (sampleHeight X e.1 e.2) v)
    (fun e he x hx => by rw [hC.histogram_eq X he hx])
  rw [zone_true hu,Finset.filter_true,Finset.sum_singleton,children_unit hC] at hs
  refine ⟨hs.1,?_⟩
  rw [hs.2]
  have h1 := hr.sum_width hu hC (b := (0,1)) (by simp)
  have h2 := hr.sum_sampleMass hu hC (b := (0,1)) (by simp) X
  rw [children_unit hC] at h1 h2
  have he (e) (he : e ∈ C) : (e.2-e.1)*dev a (sampleHeight X e.1 e.2) v =
      (e.2-e.1)*phi a (sampleHeight X e.1 e.2) - (e.2-e.1)*(phi a v-psi a v*v) -
      psi a v*sampleMass X e.1 e.2 := by
    rw [← height_mass X (hC.proper e he).2.1]
    unfold dev Bias.residual; ring
  rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,h1,h2]
  unfold raw
  ring

/-- Two partitions that differ only near z have histograms that differ only near z. -/
theorem repair_point (hc : Valid w C) (hd : Valid w D)
    (hC : ∀ e ∈ C, e ∉ D → z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w)
    (hD : ∀ e ∈ D, e ∉ C → z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w)
    (hl : LocalHeights X w z v L) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    histogram X C t = histogram X D t ∨ t ∈ Ico (z-3*w) (z+3*w) ∧
      |histogram X C t-v| ≤ L ∧ |histogram X D t-v| ≤ L := by
  obtain ⟨e,he,h₁⟩ := hc.1.covers _ ht
  obtain ⟨b,hb,h₂⟩ := hd.1.covers _ ht
  by_cases hed : e ∈ D
  · exact .inl ((hc.1.histogram_eq X he h₁).trans (hd.1.histogram_eq X hed h₁).symm)
  by_cases hbc : b ∈ C
  · exact .inl ((hc.1.histogram_eq X hbc h₂).trans (hd.1.histogram_eq X hb h₂).symm)
  obtain ⟨el,er⟩ := hC _ he hed
  obtain ⟨bl,br⟩ := hD _ hb hbc
  refine .inr ⟨Ico_subset_Ico el er h₁,?_,?_⟩
  · rw [hc.1.histogram_eq X he h₁]
    exact hl _ _ (hc.1.proper _ he).1 (hc.1.proper _ he).2.2 el er (hc.2 _ he)
  · rw [hd.1.histogram_eq X hb h₂]
    exact hl _ _ (hd.1.proper _ hb).1 (hd.1.proper _ hb).2.2 bl br (hd.2 _ hb)

theorem window_integral {g : ℝ → ℝ} (hw : 0 < w) (hi : IntegrableOn g (Ico 0 1)) (hm : 0 ≤ M)
    (hg : ∀ t ∈ Ico (0:ℝ) 1, g t = 0 ∨ t ∈ Ico (z-3*w) (z+3*w) ∧ g t ≤ M) :
    (∫ t in Ico (0:ℝ) 1, g t) ≤ 6*w*M := by
  let u := (Ico (z-3*w) (z+3*w)).indicator (fun _ => M)
  have hu : Integrable u volume := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (by simp))
  have hn (t : ℝ) : 0 ≤ u t := indicator_nonneg (fun _ _ => hm) _
  refine (setIntegral_mono_on hi hu.integrableOn measurableSet_Ico fun t ht => ?_).trans
    ((setIntegral_le_integral hu (Eventually.of_forall hn)).trans_eq ?_)
  · rcases hg t ht with h|⟨h,h'⟩
    · exact h.trans_le (hn t)
    · exact h'.trans_eq (indicator_of_mem h (fun _ => M)).symm
  · unfold u
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
      max_eq_left (by linarith), smul_eq_mul]
    ring

/-- A repair near z costs little, if the divergence is at most quadratic there. -/
theorem raw_repair (hw : 0 < w) (hc : Valid w C) (hd : Valid w D)
    (hC : ∀ e ∈ C, e ∉ D → z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w)
    (hD : ∀ e ∈ D, e ∉ C → z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w)
    (hl : LocalHeights X w z v L) (hK : 0 ≤ K)
    (hq : ∀ l r, 0 ≤ l → r ≤ 1 → z-3*w ≤ l → r ≤ z+3*w → w ≤ r-l →
      0 ≤ dev a (sampleHeight X l r) v ∧ dev a (sampleHeight X l r) v ≤ K*(sampleHeight X l r-v)^2) :
    raw a X C - raw a X D ≤ 6*w*(K*L^2) ∧
      (∫ t in Ico (0:ℝ) 1, (histogram X D t - histogram X C t)^2) ≤ 6*w*(4*L^2) := by
  constructor
  · obtain ⟨i1,h1⟩ := raw_center (a := a) (X := X) hc.1 v
    obtain ⟨i2,h2⟩ := raw_center (a := a) (X := X) hd.1 v
    have h := window_integral (z := z) (M := K*L^2) hw (i1.sub i2) (by positivity) (by
      intro t ht
      simp only [Pi.sub_apply]
      rcases repair_point hc hd hC hD hl ht with h|⟨hm,h,-⟩
      · left; rw [h,sub_self]
      by_cases heq : histogram X C t = histogram X D t
      · left; rw [heq,sub_self]
      obtain ⟨e,he,h₁⟩ := hc.1.covers _ ht
      obtain ⟨b,hb,h₂⟩ := hd.1.covers _ ht
      have hed : e ∉ D := fun hed =>
        heq ((hc.1.histogram_eq X he h₁).trans (hd.1.histogram_eq X hed h₁).symm)
      have hbc : b ∉ C := fun hbc =>
        heq ((hc.1.histogram_eq X hbc h₂).trans (hd.1.histogram_eq X hb h₂).symm)
      obtain ⟨el,er⟩ := hC _ he hed
      obtain ⟨bl,br⟩ := hD _ hb hbc
      have q1 := hq _ _ (hc.1.proper _ he).1 (hc.1.proper _ he).2.2 el er (hc.2 _ he)
      have q2 := hq _ _ (hd.1.proper _ hb).1 (hd.1.proper _ hb).2.2 bl br (hd.2 _ hb)
      rw [← hc.1.histogram_eq X he h₁] at q1
      rw [← hd.1.histogram_eq X hb h₂] at q2
      refine .inr ⟨hm,(sub_le_self _ q2.1).trans (q1.2.trans ?_)⟩
      rw [← sq_abs (histogram X C t-v)]
      gcongr)
    rw [integral_sub' i1 i2] at h
    linarith
  · refine window_integral (z := z) hw ((intervalIntegrable_iff_integrableOn_Ico_of_le
      zero_le_one).mp (boundary_dist_int hd.1 hc.1 X)) (by positivity) fun t ht => ?_
    rcases repair_point hc hd hC hD hl ht with h|⟨hm,h,h'⟩
    · left; simp [h]
    · refine .inr ⟨hm,?_⟩
      have h1 := abs_le.mp h
      have h2 := abs_le.mp h'
      have h3 : |histogram X D t - histogram X C t| ≤ 2*L := abs_le.mpr ⟨by linarith,by linarith⟩
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h4
      linarith

/-! ### Changes of the price -/

theorem fee_change {F : ℝ × ℝ → ℝ} (hB : ∀ e ∈ B, 0 ≤ F e) (hC : ∀ e ∈ C, F e ≤ M) :
    ∑ e ∈ C, F e ≤ (∑ e ∈ B, F e) + (C \ B).card*M := by
  classical
  have h1 : ∑ e ∈ C ∩ B, F e ≤ ∑ e ∈ B, F e :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ he _ => hB _ he
  have h2 : ∑ e ∈ C \ B, F e ≤ (C \ B).card*M := by
    simpa using (Finset.sum_le_sum (s := C \ B) (f := F) (g := fun _ => M)
      fun _ he => hC _ (Finset.mem_sdiff.mp he).1)
  rw [← Finset.sum_inter_add_sum_sdiff C B F]
  exact add_le_add h1 h2

/-- A refinement with k more bins has at most 2k new ones. -/
theorem refine_card (hB : FreePartition B) (hC : FreePartition C) (hr : Refines C B) :
    ((C \ B).card:ℝ) ≤ 2*((C.card:ℝ)-B.card) := by
  classical
  have hparent (b) (hb : b ∈ B) : ∑ e ∈ children C b, (if e ∈ B then (0:ℝ) else 1) ≤
      2*((children C b).card-1) := by
    have hl := hr.sum_width hB hC hb
    have hle : ∑ e ∈ children C b, (if e ∈ B then (0:ℝ) else 1) ≤ (children C b).card := by
      rw [Finset.card_eq_sum_ones,Nat.cast_sum]
      exact Finset.sum_le_sum fun e _ => by split_ifs <;> norm_num
    by_cases hk : (children C b).card = 0
    · rw [Finset.card_eq_zero.mp hk,Finset.sum_empty] at hl
      linarith [(hB.proper _ hb).2.1]
    by_cases hk' : (children C b).card = 1
    · obtain ⟨e,he⟩ := Finset.card_eq_one.mp hk'
      obtain ⟨_,hl',hr'⟩ := Finset.mem_filter.mp (show e ∈ children C b by simp [he])
      rw [he,Finset.sum_singleton] at hl ⊢
      have heq : e = b := Prod.ext (by linarith) (by linarith)
      simp [heq,hb]
    have hd : (2:ℝ) ≤ (children C b).card := by
      exact_mod_cast (show 2 ≤ (children C b).card by omega)
    linarith
  have hs := Finset.sum_le_sum hparent
  rw [hr.sum_children hB hC,← Finset.mul_sum,Finset.sum_sub_distrib] at hs
  have h1 : (∑ b ∈ B, ((children C b).card:ℝ)) = C.card := by
    have := hr.sum_children hB hC (fun _ => (1:ℝ))
    simpa using this
  have h2 : ∑ e ∈ C, (if e ∈ B then (0:ℝ) else 1) = (C \ B).card := by
    rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sdiff_eq_filter,Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp_all
  rw [h1,h2] at hs
  simpa using hs

end OracleCount.WidthPower

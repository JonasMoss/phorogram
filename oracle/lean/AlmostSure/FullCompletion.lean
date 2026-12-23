module

public import AlmostSure.FullUps
public import SharpCount.BorelCompleted
import Mathlib.Tactic

/-! # The completion of a partition, for a sample without ties

The completion of `SharpCount` has only full bins and the same histogram, so the same up-crossings.
It keeps the full bins. Disjoint occupied bins have different up-crossings. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins}

theorem mass_pos_iff (hn : 0 < n) (X : Fin n → ℝ) (l r : ℝ) :
    0 < sampleMass X l r ↔ 0 < cnt (draw n X) l r := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Nat.cast_pos (α := ℝ), cnt_draw]
  exact ⟨fun h => by positivity, fun h => pos_of_mul_pos_right h hn'.le⟩

/-- Without contacts all bins are full. -/
theorem noContact_full (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (h0 : contacts X B = ∅) :
    ∀ e ∈ B, Full (draw n X) e.1 e.2 := by
  intro e he k h1 h2 h3
  have hlr := (hB.proper e he).2.1
  have hw := sub_pos.mpr hlr
  set N := cnt (draw n X) e.1 e.2 with hN
  have hk : (0:ℝ) < k := by exact_mod_cast h1
  have hkN : (k:ℝ) < N := by exact_mod_cast h2
  have hN0 : (0:ℝ) < N := hk.trans hkN
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := cnt_le (draw 0 X) e.1 e.2
      simp only [draw, Nat.le_zero] at this
      rw [hN] at h2
      simp only [draw] at h2
      omega
    · exact hn
  set y := e.1 + k * ((e.2-e.1)/N) with hy
  have e1 : y - e.1 = k*((e.2-e.1)/N) := by rw [hy]; ring
  have e2 : e.2 - y = (N-k)*((e.2-e.1)/N) := by rw [hy]; field_simp; ring
  have hy1 : e.1 < y := by rw [← sub_pos, e1]; positivity
  have hy2 : y < e.2 := by rw [← sub_pos, e2]; exact mul_pos (sub_pos.mpr hkN) (by positivity)
  have ho : 0 < sampleMass X e.1 e.2 := (mass_pos_iff hn X _ _).mpr (by omega)
  have h4 : gap X B y = 0 := by
    have h5 : (cnt (draw n X) e.1 y : ℝ) = k := by rw [h3]
    rw [cnt_draw, mul_sampleMass X hy1.le] at h5
    have h6 : (n:ℝ) * sampleHeight X e.1 e.2 = N/(e.2-e.1) := by
      rw [sampleHeight, ← mul_div_assoc, ← cnt_draw]
    rw [gap_bin hB hX he ⟨hy1.le, hy2.le⟩, binCount, h6, e1]
    field_simp
    linarith
  exact (h0 ▸ (⟨e, he, ho, ⟨hy1, hy2⟩, h4⟩ : y ∈ contacts X B) : y ∈ (∅ : Set ℝ))

/-- **Completion**, with all properties needed for the comparison of counts. -/
theorem exists_full (hn : 0 < n) (hB : FreePartition B) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    ∃ C, FreePartition C ∧ (∀ e ∈ C, Full (draw n X) e.1 e.2) ∧
      (∀ e ∈ C, ∃ d ∈ B, d.1 ≤ e.1 ∧ e.2 ≤ d.2) ∧
      (∀ e ∈ B, Full (draw n X) e.1 e.2 → 0 < cnt (draw n X) e.1 e.2 → e ∈ C) ∧
      (∀ f, histLoss f X C = histLoss f X B) ∧ ∀ I, ups X C I = ups X B I := by
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  obtain ⟨C, h1, h2, h3, -, -, h4⟩ := exists_noContact hB hX0
  refine ⟨C, h1, noContact_full h1 hX0 h3, h4, fun e he hF ho => ?_,
    fun f => histLoss_congr h2, ups_eq_of_histogram hX h2⟩
  have hp := hB.proper e he
  have he0 : e.1 ∈ Ico (0:ℝ) 1 := ⟨hp.1, hp.2.1.trans_le hp.2.2⟩
  obtain ⟨c, hc, hc1, hc2⟩ := h1.covers e.1 he0
  obtain ⟨d, hd, d1, d2⟩ := h4 c hc
  have hde : d = e := by
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hd he hne) (⟨d1.trans hc1, hc2.trans_le d2⟩ :
      e.1 ∈ Ico d.1 d.2) ⟨le_rfl, hp.2.1⟩
  subst hde
  have hc3 : c.1 = d.1 := le_antisymm hc1 d1
  have hc4 : c.2 = d.2 := by
    by_contra hne
    have hlt := lt_of_le_of_ne d2 hne
    have h5 := (gap_knot h1 hX0 hc).2
    rw [gap_congr h2 ⟨(h1.proper c hc).1.trans (h1.proper c hc).2.1.le, (h1.proper c hc).2.2⟩] at h5
    exact full_gap_ne hB hX0 hd hF ((mass_pos_iff hn X _ _).mpr ho) ⟨hc2, hlt⟩ h5
  rwa [show c = d from Prod.ext hc3 hc4] at hc

/-- Occupied bins inside I have different up-crossings in I. -/
theorem card_le_ups (hn : 0 < n) (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i)
    (hi : Function.Injective X) {S : Bins} {I : Set ℝ} (hS : S ⊆ occ (draw n X) B)
    (hI : ∀ e ∈ S, Ico e.1 e.2 ⊆ I) : S.card ≤ ups X B I := by
  classical
  have h1 (e : ℝ × ℝ) (he : e ∈ S) : ∃ i, X i ∈ Ico e.1 e.2 ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0 := by
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp (hS he)
    exact bin_exists_up hB hX hi h2 ((mass_pos_iff hn X _ _).mpr h3)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose! i h2 h3 using h1
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn i (fun e he => ⟨hI e he (h2 e he), h3 e he⟩)
    (fun e he d hd hed => ?_) (Set.toFinite _)
  by_contra hne
  exact Set.disjoint_left.mp (hB.disjoint (Finset.mem_filter.mp (hS he)).1
    (Finset.mem_filter.mp (hS hd)).1 hne) (h2 e he) (hed ▸ h2 d hd)

end OracleCount.AlmostSure

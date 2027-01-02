module

public import SlopeNeeded.Path
public import H1Counts.Scale
import Mathlib.Tactic

/-! # Many windows with a given path

`window_law`: with high probability the number of disjoint windows in which the counts follow their
curves is at least proportional to n^{1/3}. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded

variable {f g : ℝ → ℝ} {lo hi A A' d κ Λ H q N : ℝ}

/-- The length of a cell of the packing. -/
def packW (d : ℝ) : ℝ := 2*(8*1+2*(8*1+2*d))

/-- What a good sample provides. -/
structure Sampled {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (T A A' d κ H c : ℝ) (z : ℝ → ℝ → ℝ)
    (I : Finset ℝ) : Prop where
  reg : Reg f X
  osc : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
    |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ T
  many : c*T ≤ I.card
  dis : (I : Set ℝ).PairwiseDisjoint fun p => Ioc p (p+d)
  good : ∀ p ∈ I, T*prim f (A+(A'-A)/4) ≤ p ∧ p+d ≤ T*prim f (A'-(A'-A)/4) ∧
    Track (batchZ n T (times f X)) (z p) p d κ H 0 T

theorem window_law (hD : Dens f g) (sp : Spot f lo hi A A') (hd : 0 < d) (hq : 0 < q) (hq1 : q ≤ 1)
    (hH : 0 ≤ H)
    (law : ∀ (n : ℕ) (T R p : ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 → 0 < R →
      0 ≤ p-R → p+d+R ≤ T → ∀ z : ℝ → ℝ, (∀ s t, |z s - z t| ≤ Λ*|s-t|) → z p = 0 →
      ZoneSuccess n T (p-R) (p+d+R) q fun w => Track (batchZ n T w) z p d κ H (p-R) (p+d+R))
    (z : ℝ → ℝ → ℝ → ℝ)
    (hz : ∀ T > 0, ∀ p, T*prim f (A+(A'-A)/4) ≤ p → p+d ≤ T*prim f (A'-(A'-A)/4) →
      (∀ s t, |z T p s - z T p t| ≤ Λ*|s-t|) ∧ z T p p = 0) {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ ν ∧ ∀ X ∈ E, ∃ I, Sampled f X ((n:ℝ)^(1/3:ℝ)) A A' d κ H
        (q*lo*(A'-A)/(256*packW d)) (z ((n:ℝ)^(1/3:ℝ))) I := by
  have hlo := sp.pos
  have hAB := sp.lt
  have hW : 0 < packW d := by unfold packW; positivity
  set σ := prim f (A'-(A'-A)/4) - prim f (A+(A'-A)/4) with hσd
  have hσ1 : lo*(A'-A)/2 ≤ σ := by
    have h1 := (sp.time hD.cont zero_le_one (show A ≤ A+(A'-A)/4 by linarith)
      (show A+(A'-A)/4 ≤ A'-(A'-A)/4 by linarith) (by linarith)).1
    rw [one_mul, one_mul, one_mul, ← hσd] at h1
    linarith
  have hσ : 0 < σ := lt_of_lt_of_le (by have := sub_pos.mpr hAB; positivity) hσ1
  obtain ⟨C, hC, hfail⟩ := failure_transfer
  have hC0 : 0 < C := by linarith
  have := hD.prob
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pack_scale_sub hW hq hC0 hν hσ, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop N, eventually_gt_atTop 0] with n hs hT1 hTN hn0
  obtain ⟨m, hm, h1, h2, h3, h4⟩ := hs
  obtain ⟨-, hn, he⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  let R := packW d*(m:ℝ)^3/4
  have hR : 0 < R := by positivity
  let u := T*prim f (A+(A'-A)/4)
  have hu0 : 0 ≤ u := mul_nonneg hT.le (by
    have := hD.mono (show 0 ≤ A+(A'-A)/4 by linarith [sp.left]); rwa [prim_zero] at this)
  have huS : u + σ*T = T*prim f (A'-(A'-A)/4) := by rw [hσd]; unfold u; ring
  have huT : u + σ*T ≤ T := by
    rw [huS]
    have := hD.mono (show A'-(A'-A)/4 ≤ 1 by linarith [sp.right])
    rw [hD.prim_one] at this
    nlinarith
  obtain ⟨E₁, hE₁, hp₁, hE₁'⟩ := pack_in (n := n) (u := u) (S := σ*T) (T := T) (L := 1)
    (K := fun _ => True)
    (P := fun p w => Track (batchZ n T w) (z T p) p d κ H (p-R) (p+d+R) ∧ 0 ≤ p ∧ p+d ≤ T)
    one_pos hd rfl hm h1 hT hq hq1
    (fun p hp hp' _ => by
      change u ≤ p-4*1-R at hp
      change p+2*d+4*1+R ≤ _ at hp'
      obtain ⟨z1, z2⟩ := hz T hT p (by change u ≤ p; linarith) (by rw [← huS]; linarith)
      refine zone_mono (law n T R p hT1 hTN hn hR (by linarith) (by linarith) _ z1 z2) hT ?_ ?_
        fun w hw => ⟨hw, by linarith, by linarith⟩
      · change p-4*1-R ≤ _; linarith
      · change _ ≤ p+2*d+4*1+R; linarith)
    (fun I hI _ => by
      have : I = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => (hI p hp).2.2 trivial
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity)
  obtain ⟨E₂, hE₂, hp₂, hE₂'⟩ := zone_max hT hn le_rfl hT le_rfl (by positivity : (0:ℝ) < m)
  have hE₂m : MeasurableSet E₂ := region_le measurableSet_Ioc _ hE₂
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hD.reg n))
  refine ⟨times f ⁻¹' (E₂ ∩ E₁) ∩ Zᶜ, (hD.measurable_times n (hE₂m.inter hE₁)).inter hZm.compl,
    ?_, ?_⟩
  · rw [compl_inter, compl_compl, ← preimage_compl]
    refine (measureReal_union_le _ _).trans ?_
    have hz : (iidLaw (densLaw f) n).real Z = 0 := by rw [measureReal_def, hZ0]; rfl
    rw [hz, add_zero]
    refine (hfail hD n hn0 _ (hE₂m.inter hE₁).compl).trans (le_trans ?_ h4)
    rw [compl_inter]
    exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hp₂ hp₁))
      (by positivity)
  · rintro X ⟨⟨hX₂, hX₁⟩, hXZ⟩
    have hosc := hE₂' _ hX₂
    rw [sub_zero] at hosc
    have hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
        |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ R := by
      intro s hs t ht'
      refine (abs_sub_le _ (batchZ n T (times f X) 0) _).trans ?_
      rw [abs_sub_comm (batchZ n T (times f X) 0)]
      exact (add_le_add (hosc s hs) (hosc t ht')).trans (by rw [← two_mul]; exact h3)
    obtain ⟨I, hcard, hI, hdis⟩ := hE₁' _ hX₁
    have hRT : R ≤ T := by
      have h5 : packW d*(m:ℝ)^3 ≤ packW d*(m:ℝ)^4 := by gcongr; norm_num
      have h7 : 0 ≤ packW d*(m:ℝ)^3 := by positivity
      unfold R; linarith
    refine ⟨I, ⟨?_, fun s hs t ht => (hg s hs t ht).trans hRT, ?_, hdis, fun p hp => ?_⟩⟩
    · by_contra hno; exact hXZ (hZ hno)
    · refine le_trans ?_ hcard
      have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ1 hT.le |>.trans h2)
        (by positivity : 0 ≤ q/(128*packW d))
      refine (le_of_eq_of_le ?_ k1).trans_eq ?_
      · field_simp; ring
      · field_simp; norm_num
    · obtain ⟨g1, g2, -, g3, g4, g5⟩ := hI p hp
      exact ⟨by change u ≤ p; linarith, by rw [← huS]; linarith,
        g3.extend hH g4 hd.le g5 hg⟩

end OracleCount.SlopeNeeded

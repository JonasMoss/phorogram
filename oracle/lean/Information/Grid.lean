module

public import SharpRisk.GridRisk
public import GridGeneral.Risk

@[expose] public section

/-! Finite code lengths for the critical and fine grid oracles. -/
open MeasureTheory Filter
open scoped Topology
namespace OracleCount.Information
open GeneralPilot SharpRisk GridGeneral
noncomputable section

/-- Left endpoints determine the whole partition. -/
theorem subset_of_left {B C : Bins} {p : ℝ → Prop} (hb : PartitionOn p B)
    (hc : PartitionOn p C) (h : B.image Prod.fst = C.image Prod.fst) : B ⊆ C := by
  intro e he
  obtain ⟨d,hd,heq⟩ := Finset.mem_image.mp (h ▸
    (Finset.mem_image_of_mem Prod.fst he) : e.1 ∈ C.image Prod.fst)
  have aux {U V : Bins} (hu : PartitionOn p U) (hv : PartitionOn p V)
      (hh : U.image Prod.fst = V.image Prod.fst)
      {a b : ℝ × ℝ} (ha : a ∈ U) (hb' : b ∈ V) (he' : b.1 = a.1) : a.2 ≤ b.2 := by
    by_contra! hlt
    obtain ⟨ha0,ha1,ha2⟩ := hu.proper a ha
    obtain ⟨hb0,hb1,hb2⟩ := hv.proper b hb'
    obtain ⟨c, hc', hl, hr⟩ := hv.covers b.2 ⟨by linarith, by linarith⟩
    have hc1 : c.1 = b.2 := by
      rcases hv.sep b hb' c hc' with rfl | h1 | h2 <;> linarith
    obtain ⟨z,hz,hz1⟩ := Finset.mem_image.mp
      (show c.1 ∈ U.image Prod.fst by rw [hh]; exact Finset.mem_image_of_mem _ hc')
    have hz2 := (hu.proper z hz).2.1
    rcases hu.sep a ha z hz with rfl | h1 | h2 <;> linarith
  have ed : e = d := Prod.ext heq.symm
    (le_antisymm (aux hb hc h he hd heq) (aux hc hb h.symm hd he heq.symm))
  exact ed.symm ▸ hd

theorem grid_code (G : ℕ) : (gridPartitions G).card ≤ 2^(G+1) := by
  let pts := (Finset.range (G+1)).image fun j : ℕ => (j:ℝ)/G
  have h : (gridPartitions G).card ≤ pts.powerset.card := by
    apply Finset.card_le_card_of_injOn (fun B => B.image Prod.fst)
    · intro B hb
      apply Finset.mem_powerset.mpr
      intro x hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,hx⟩ := ((mem_gridPartitions.mp hb).knots e he).1
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),hx.symm⟩
    · intro B hb C hc he
      exact Finset.Subset.antisymm
        (subset_of_left (mem_gridPartitions.mp hb) (mem_gridPartitions.mp hc) he)
        (subset_of_left (mem_gridPartitions.mp hc) (mem_gridPartitions.mp hb) he.symm)
  rw [Finset.card_powerset] at h
  exact h.trans (Nat.pow_le_pow_right (by decide)
    (Finset.card_image_le.trans_eq (Finset.card_range _)))

theorem grid_log (G : ℕ) (hg : 0 < G) :
    Real.log (gridPartitions G).card ≤ ((G:ℝ)+1) * Real.log 2 := by
  have hp : 0 < (gridPartitions G).card := Finset.card_pos.mpr
    ⟨_,mem_gridPartitions.mpr (unit_partition hg)⟩
  have h := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < (gridPartitions G).card)
    (show ((gridPartitions G).card:ℝ) ≤ (2:ℝ)^(G+1) by exact_mod_cast grid_code G)
  simpa [Real.log_pow] using h

theorem large_budget {f : ℝ → ℝ} (hf : H1Density f) {w : ℕ → ℝ}
    (hw : Tendsto w atTop atTop) :
    ∃ G : ℕ → ℕ, (∀ n, 0 < G n) ∧
      (∀ᶠ n in atTop, Real.log (gridPartitions (G n)).card ≤ (n:ℝ)^(1/3:ℝ) * w n) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n)
        atTop (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  let m := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let G := fun n => ⌈m n * (w n / 2)⌉₊ + 1
  have hm : Tendsto m atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  refine ⟨G, fun n => Nat.succ_pos _, ?_, grid_sharp_risk hf ?_⟩
  · filter_upwards [hm.eventually_ge_atTop 1,hw.eventually_ge_atTop 6] with n hn h
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ m n * (w n / 2) by positivity)
    have h2 : (G n:ℝ) + 1 ≤ m n * w n := by
      simp only [G,Nat.cast_add,Nat.cast_one]
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ m n by linarith)]
    refine (grid_log _ (Nat.succ_pos _)).trans ?_
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    exact (mul_le_of_le_one_right (by positivity) (show Real.log 2 ≤ 1 by linarith)).trans h2
  · apply tendsto_atTop_mono' atTop _ (hw.atTop_div_const (by norm_num : (0:ℝ)<2))
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    apply (le_div_iff₀ hn).mpr
    rw [mul_comm]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
end
end OracleCount.Information

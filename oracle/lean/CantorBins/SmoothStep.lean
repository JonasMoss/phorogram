module

public import CantorBins.SmoothGap
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic

/-!
# The next stage

In a stage we divide [0,1] into short cells, and choose `Q` disjoint candidates for a new gap in
each cell. A candidate that meets an old gap is left out (`exists_gaps`). The sum of the bumps in
the new gaps, times a small number, gives the next stage (`Fine.add`). By `keep` one of the `Q`
choices keeps the probability of a wide gap at the old sample sizes (`Fine.step`).
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace CantorBins.Bumps
open TameBins

variable {u : ℝ → ℝ} {κ κ' σ ℓ ε α : ℝ} {G H : Finset (ℝ × ℝ)} {J J' : ℝ × ℝ} {x y : ℝ}

/-- New gaps for the stage with the gaps `G`. -/
structure Fits (G H : Finset (ℝ × ℝ)) : Prop where
  inside : ∀ J ∈ H, 0 < J.1 ∧ 0 < J.2 ∧ J.1 + J.2 < 1
  apart : ∀ J ∈ H, ∀ J' ∈ H, J ≠ J' → Disjoint (gap J) (gap J')
  old : ∀ J ∈ H, ∀ J' ∈ G, Disjoint (gap J) (gap J')

/-- Each interval of length `ℓ` in [0,1] meets a gap. -/
def Dense (ℓ : ℝ) (G : Finset (ℝ × ℝ)) : Prop := ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → ℓ ≤ y - x →
  ∃ J ∈ G, (Ioo x y ∩ Ioo J.1 (J.1 + J.2)).Nonempty

/-- **Many disjoint choices of new gaps.** -/
theorem exists_gaps (hG : ∀ J ∈ G, 0 < J.2) (hℓ : 0 < ℓ) (hσ : 0 < σ) (Q : ℕ) :
    ∃ H : Fin Q → Finset (ℝ × ℝ), (∀ q, Fits G (H q) ∧ ∑ J ∈ H q, J.2 ≤ σ ∧ Dense ℓ (G ∪ H q)) ∧
      ∀ q q', q ≠ q' → ∀ J ∈ H q, ∀ J' ∈ H q', Disjoint (gap J) (gap J') := by
  classical
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · exact ⟨fun q => q.elim0, fun q => q.elim0, fun q => q.elim0⟩
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / ℓ)
  have hL0 : (0 : ℝ) < L := (by positivity : (0 : ℝ) < 2 / ℓ).trans hL
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hLℓ : 2 / L ≤ ℓ := by
    rw [div_lt_iff₀ hℓ] at hL
    rw [div_le_iff₀ hL0]; linarith
  set P : ℝ := L * Q with hP
  have hP0 : 0 < P := by positivity
  set w := min (1 / (2 * P)) (σ / L) with hw
  have hw0 : 0 < w := by positivity
  have hwP : w ≤ 1 / (2 * P) := min_le_left _ _
  let c : ℕ → ℝ × ℝ := fun s => ((s + 1 / 4) / P, w)
  have lo (s : ℕ) : (s : ℝ) / P < (c s).1 := by
    change (s : ℝ) / P < (s + 1 / 4) / P
    gcongr; linarith
  have hi (s : ℕ) : (c s).1 + (c s).2 < ((s : ℝ) + 1) / P := by
    change (s + 1 / 4) / P + w < _
    have : ((s : ℝ) + 1) / P = (s + 1 / 4) / P + 3 / 2 * (1 / (2 * P)) := by field_simp; ring
    have : 0 < 1 / (2 * P) := by positivity
    linarith
  have sep {s s' : ℕ} (h : s ≠ s') : Disjoint (gap (c s)) (gap (c s')) := by
    have key {s s' : ℕ} (h : s < s') : Disjoint (gap (c s)) (gap (c s')) := by
      refine disjoint_left.2 fun x hx hx' => ?_
      have h1 : ((s : ℝ) + 1) / P ≤ s' / P := by
        gcongr; exact_mod_cast h
      linarith [hx.2, hx'.1, lo s', hi s]
    rcases h.lt_or_gt with h | h
    exacts [key h, (key h).symm]
  have slot {i : ℕ} (q : Fin Q) (hi : i < L) : ((i * Q + q : ℕ) : ℝ) + 1 ≤ P ∧
      (i : ℝ) / L ≤ ((i * Q + q : ℕ) : ℝ) / P ∧
      (((i * Q + q : ℕ) : ℝ) + 1) / P ≤ ((i : ℝ) + 1) / L := by
    have hq : (q : ℝ) + 1 ≤ Q := by exact_mod_cast q.2
    have hq0 : (0 : ℝ) ≤ (q : ℕ) := Nat.cast_nonneg _
    have hi' : (i : ℝ) + 1 ≤ L := by exact_mod_cast hi
    push_cast
    refine ⟨by rw [hP]; nlinarith, ?_, ?_⟩ <;>
      rw [div_le_div_iff₀ (by positivity) (by positivity), hP]
      <;> nlinarith [mul_nonneg hq0 hL0.le, mul_le_mul_of_nonneg_right hq hL0.le]
  have inj {i i' : ℕ} {q q' : Fin Q} (h : i * Q + q = i' * Q + q') : i = i' ∧ q = q' := by
    have h1 : (i * Q + q) % Q = (i' * Q + q') % Q := by rw [h]
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.2,
      Nat.mod_eq_of_lt q'.2] at h1
    exact ⟨Nat.eq_of_mul_eq_mul_right hQ (by omega), Fin.ext h1⟩
  let H : Fin Q → Finset (ℝ × ℝ) := fun q => ((Finset.range L).image fun i => c (i * Q + q)).filter
    fun J => ∀ J' ∈ G, Disjoint (gap J) (gap J')
  have mem {q : Fin Q} {J : ℝ × ℝ} (h : J ∈ H q) : (∃ i < L, J = c (i * Q + q)) ∧
      ∀ J' ∈ G, Disjoint (gap J) (gap J') := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨⟨i, Finset.mem_range.1 hi, rfl⟩, h2⟩
  refine ⟨H, fun q => ⟨⟨fun J hJ => ?_, fun J hJ J' hJ' hne => ?_, fun J hJ => (mem hJ).2⟩, ?_, ?_⟩,
    fun q q' hq J hJ J' hJ' => ?_⟩
  · obtain ⟨⟨i, hi', rfl⟩, -⟩ := mem hJ
    refine ⟨div_pos (by positivity) hP0, hw0, (hi _).trans_le ?_⟩
    rw [div_le_one hP0]; exact (slot q hi').1
  · obtain ⟨⟨i, -, rfl⟩, -⟩ := mem hJ
    obtain ⟨⟨i', -, rfl⟩, -⟩ := mem hJ'
    exact sep fun h => hne (by rw [h])
  · have k (J) (hJ : J ∈ H q) : J.2 ≤ σ / L := by
      obtain ⟨⟨i, -, rfl⟩, -⟩ := mem hJ
      exact min_le_right _ _
    refine (Finset.sum_le_card_nsmul _ _ _ k).trans ?_
    have k2 : (H q).card ≤ L := (Finset.card_filter_le _ _).trans
      (Finset.card_image_le.trans_eq (Finset.card_range L))
    rw [nsmul_eq_mul]
    calc ((H q).card : ℝ) * (σ / L) ≤ L * (σ / L) := by gcongr
      _ = σ := by field_simp
  · intro x y hx hy hxy
    set i := ⌈x * L⌉₊ with hi'
    have h1 : x * L ≤ i := Nat.le_ceil _
    have h2 : (i : ℝ) < x * L + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : x * L + 2 ≤ y * L := by
      have := hLℓ.trans hxy
      rw [div_le_iff₀ hL0] at this; linarith
    have h4 : i < L := by
      have : (i : ℝ) < L := by nlinarith
      exact_mod_cast this
    obtain ⟨-, s1, s2⟩ := slot q h4
    have a1 : x ≤ i / L := (le_div_iff₀ hL0).2 h1
    have a2 : ((i : ℝ) + 1) / L < y := (div_lt_iff₀ hL0).2 (by linarith)
    have b1 := lo (i * Q + q)
    have b2 := hi (i * Q + q)
    have b3 : 0 < (c (i * Q + q)).2 := hw0
    by_cases hc : ∀ J' ∈ G, Disjoint (gap (c (i * Q + q))) (gap J')
    · refine ⟨c (i * Q + q), Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2
        ⟨i, Finset.mem_range.2 h4, rfl⟩, hc⟩), ?_⟩
      rw [Ioo_inter_Ioo, nonempty_Ioo]
      exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    · push Not at hc
      obtain ⟨J', hJ', hd⟩ := hc
      obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
      refine ⟨J', Finset.mem_union_left _ hJ', ?_⟩
      rw [Ioo_inter_Ioo, nonempty_Ioo]
      have := hG J' hJ'
      exact max_lt (lt_min (by linarith) (by linarith [hz.1, hz'.2]))
        (lt_min (by linarith [hz.2, hz'.1]) (by linarith))
  · obtain ⟨⟨i, -, rfl⟩, -⟩ := mem hJ
    obtain ⟨⟨i', -, rfl⟩, -⟩ := mem hJ'
    exact sep fun h => hq (inj h).2

/-! ### The sum of the bumps -/

/-- The sum of the bumps in the gaps `H`. -/
def bumps (H : Finset (ℝ × ℝ)) (x : ℝ) : ℝ := ∑ J ∈ H, bumpAt J x

theorem bumpAt_zero (hJ : 0 < J.2) (hx : x ∉ gap J) : bumpAt J x = 0 := bump_zero fun h => hx
  ⟨by have := (div_pos_iff_of_pos_right hJ).1 h.1; linarith,
    by have := (div_lt_one hJ).1 h.2; linarith⟩

theorem bumpAt_smooth (J : ℝ × ℝ) : ContDiff ℝ ∞ (bumpAt J) :=
  bump_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem bumps_smooth (H : Finset (ℝ × ℝ)) : ContDiff ℝ ∞ (bumps H) :=
  ContDiff.sum fun J _ => bumpAt_smooth J

theorem Fits.off (h : Fits G H) (hx : ∀ J ∈ H, x ∉ gap J) : bumps H x = 0 :=
  Finset.sum_eq_zero fun J hJ => bumpAt_zero (h.inside J hJ).2.1 (hx J hJ)

theorem Fits.on (h : Fits G H) (hJ : J ∈ H) (hx : x ∈ gap J) : bumps H x = bumpAt J x :=
  Finset.sum_eq_single_of_mem J hJ fun J' hJ' hne => bumpAt_zero (h.inside J' hJ').2.1
    fun hx' => disjoint_left.1 (h.apart J' hJ' J hJ hne) hx' hx

theorem Fits.level (h : Fits G H) (hx : ∀ J ∈ H, x ∉ gap J) : ∫ t in (0 : ℝ)..x, bumps H t = 0 := by
  simp only [bumps]
  rw [intervalIntegral.integral_finsetSum fun J _ =>
    (bumpAt_smooth J).continuous.intervalIntegrable _ _]
  refine Finset.sum_eq_zero fun J hJ => ?_
  obtain ⟨h1, h2, h3⟩ := h.inside J hJ
  simp only [bumpAt]
  have e := intervalIntegral.integral_comp_div (a := 0 - J.1) (b := x - J.1) bump h2.ne'
  rw [← intervalIntegral.integral_comp_sub_right (fun t => bump (t / J.2))] at e
  rw [e, bump_prim (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le), smul_zero]
  intro hI
  refine hx J hJ ⟨?_, ?_⟩
  · have := (le_div_iff₀ h2).1 hI.1; linarith
  · have := (div_le_one h2).1 hI.2; linarith

/-- All derivatives of the sum are bounded. -/
theorem Fits.bounded (h : Fits G H) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m ≤ k, ∀ x,
    ‖iteratedFDeriv ℝ m (bumps H) x‖ ≤ C := by
  have hs : HasCompactSupport (bumps H) := HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) fun x hx => h.off fun J hJ hxJ => hx
      ⟨(h.inside J hJ).1.le.trans hxJ.1, hxJ.2.trans (h.inside J hJ).2.2.le⟩
  have one (m : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m (bumps H) x‖ ≤ C :=
    ((bumps_smooth H).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support (hs.iteratedFDeriv m)
  choose C hC using one
  refine ⟨∑ m ∈ Finset.range (k + 1), |C m| + 1, by positivity, fun m hm x => ?_⟩
  have := Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  linarith [hC m x, le_abs_self (C m)]

/-- **The next stage.** -/
theorem Fine.add (h : Fine κ G u) (hH : Fits G H) (hα : α ≠ 0) (hw : ∑ J ∈ H, J.2 ≤ κ' - κ)
    (h1 : ∀ x, |α * bumps H x| ≤ κ' - κ) (h2 : ∀ x, |deriv (fun x => α * bumps H x) x| ≤ κ' - κ) :
    Fine κ' (G ∪ H) (fun x => u x + α * bumps H x) ∧
      Same (dens fun x => u x + α * bumps H x) (dens u) (⋃ J ∈ H, gap J) := by
  have hs : ContDiff ℝ ∞ fun x => α * bumps H x := contDiff_const.mul (bumps_smooth H)
  have split {x : ℝ} (hx : ∀ J ∈ G ∪ H, x ∉ gap J) : (∀ J ∈ G, x ∉ gap J) ∧ ∀ J ∈ H, x ∉ gap J :=
    ⟨fun J hJ => hx J (Finset.mem_union_left _ hJ), fun J hJ => hx J (Finset.mem_union_right _ hJ)⟩
  have int (x : ℝ) : ∫ t in (0 : ℝ)..x, (u t + α * bumps H t) =
      (∫ t in (0 : ℝ)..x, u t) + α * ∫ t in (0 : ℝ)..x, bumps H t := by
    rw [intervalIntegral.integral_add (h.smooth.continuous.intervalIntegrable _ _)
      (hs.continuous.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  refine ⟨⟨fun J hJ => ?_, fun J hJ J' hJ' hne => ?_, h.smooth.add hs, fun x hx => ?_,
    fun J hJ => ?_, fun x hx hxG => ?_, fun x => ?_, fun x => ?_, ?_⟩, fun x hx hxH => ?_⟩
  · rcases Finset.mem_union.1 hJ with hJ | hJ
    exacts [h.inside J hJ, hH.inside J hJ]
  · rcases Finset.mem_union.1 hJ with hJ | hJ <;> rcases Finset.mem_union.1 hJ' with hJ' | hJ'
    exacts [h.apart J hJ J' hJ' hne, (hH.old J' hJ' J hJ).symm, hH.old J hJ J' hJ',
      hH.apart J hJ J' hJ' hne]
  · rw [h.off x (split hx).1, hH.off (split hx).2]; simp
  · rcases Finset.mem_union.1 hJ with hJ | hJ
    · obtain ⟨β, hβ, hu⟩ := h.on J hJ
      refine ⟨β, hβ, fun x hx => ?_⟩
      rw [hu x hx, hH.off fun J' hJ' hx' => disjoint_left.1 (hH.old J' hJ' J hJ) hx' hx]; simp
    · refine ⟨α, hα, fun x hx => ?_⟩
      rw [hH.on hJ hx, h.off x fun J' hJ' hx' =>
        disjoint_left.1 (hH.old J hJ J' hJ') hx hx', zero_add]
  · rw [int, h.level x hx (split hxG).1, hH.level (split hxG).2]; simp
  · exact (abs_add_le _ _).trans (by linarith [h.size x, h1 x])
  · rw [deriv_fun_add (h.smooth.differentiable (by simp) x) (hs.differentiable (by simp) x)]
    exact (abs_add_le _ _).trans (by linarith [h.slope x, h2 x])
  · refine (Finset.sum_union_inter (s₁ := G) (s₂ := H) (f := fun J => J.2)).le.trans' ?_ |>.trans
      (by linarith [h.width] : ∑ J ∈ G, J.2 + ∑ J ∈ H, J.2 ≤ κ')
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun J hJ =>
      (h.inside J (Finset.mem_inter.1 hJ).1).2.1.le)
  · rw [dens_integral (h.smooth.add hs).continuous hx.1 hx.2, int, hH.level (by simpa using hxH),
      dens_integral h.smooth.continuous hx.1 hx.2]
    simp

/-- **One step.** -/
theorem Fine.step (h : Fine κ G u) (hκ : κ < κ') (hκ' : κ' ≤ 1 / 100) (F : Finset ℕ)
    (hF : ∀ n ∈ F, 0 < n) (hε : 0 < ε) (hℓ : 0 < ℓ) (k : ℕ) : ∃ (G' : Finset (ℝ × ℝ)) (φ : ℝ → ℝ),
      Fine κ' G' (fun x => u x + φ x) ∧ G ⊆ G' ∧ Dense ℓ G' ∧ ContDiff ℝ ∞ φ ∧
      (∀ J ∈ G, ∀ x ∈ gap J, φ x = 0) ∧ (∀ m ≤ k, ∀ x, ‖iteratedFDeriv ℝ m φ x‖ ≤ ε) ∧
      ∀ n ∈ F, ∀ t, (samples (dens u) n).real (wide (dens u) n t) ≤
        (samples (dens fun x => u x + φ x) n).real (wide (dens fun x => u x + φ x) n t) + ε := by
  classical
  obtain ⟨Q, hQ⟩ := keep (h.nice (hκ.le.trans hκ')) F hF hε
  obtain ⟨H, h1, h2⟩ := exists_gaps (fun J hJ => (h.inside J hJ).2.1) hℓ (sub_pos.2 hκ) Q
  obtain ⟨q, δ, hδ, hq⟩ := hQ (fun q => ⋃ J ∈ H q, gap J) (fun q => isClosed_gaps _)
    fun p q hpq => by
      simp only [disjoint_iUnion_left, disjoint_iUnion_right]
      exact fun J' hJ' J hJ => h2 p q hpq J hJ J' hJ'
  obtain ⟨hH, hw, hd⟩ := h1 q
  obtain ⟨C, hC, hb⟩ := hH.bounded (max k 1)
  set M := min (min ε (κ' - κ)) δ
  have hM : 0 < M := lt_min (lt_min hε (sub_pos.2 hκ)) hδ
  have hα : 0 < M / C := div_pos hM hC
  have hb' (m : ℕ) (hm : m ≤ max k 1) (x : ℝ) :
      ‖iteratedFDeriv ℝ m (fun x => M / C * bumps (H q) x) x‖ ≤ M := by
    have e : (fun x => M / C * bumps (H q) x) = (M / C) • bumps (H q) := rfl
    rw [e, iteratedFDeriv_const_smul_apply ((bumps_smooth (H q)).of_le
      (by exact_mod_cast le_top)).contDiffAt, norm_smul, Real.norm_of_nonneg hα.le]
    calc _ ≤ M / C * C := mul_le_mul_of_nonneg_left (hb m hm x) hα.le
      _ = M := div_mul_cancel₀ _ hC.ne'
  have s0 (x : ℝ) : |M / C * bumps (H q) x| ≤ M := by
    have := hb' 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have s1 (x : ℝ) : |deriv (fun x => M / C * bumps (H q) x) x| ≤ M := by
    have := hb' 1 (le_max_right _ _) x
    rwa [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv] at this
  have hMκ : M ≤ κ' - κ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨hf, hS⟩ := h.add hH hα.ne' hw (fun x => (s0 x).trans hMκ) fun x => (s1 x).trans hMκ
  refine ⟨G ∪ H q, fun x => M / C * bumps (H q) x, hf, Finset.subset_union_left, hd,
    contDiff_const.mul (bumps_smooth _), fun J hJ x hx => ?_, fun m hm x =>
      (hb' m (hm.trans (le_max_left _ _)) x).trans ((min_le_left _ _).trans (min_le_left _ _)),
    hq _ (hf.nice hκ') (fun x hx => ?_) hS⟩
  · change M / C * bumps (H q) x = 0
    rw [hH.off fun J' hJ' hx' => disjoint_left.1 (hH.old J' hJ' J hJ) hx' hx, mul_zero]
  · rw [dens_eq hx, dens_eq hx, add_sub_add_left_eq_sub, add_sub_cancel_left]
    exact (s0 x).trans (min_le_right _ _)

end CantorBins.Bumps

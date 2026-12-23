module

public import FewKnots.Basic

/-! # The squared bias of a fixed menu

`menu_bias_limit`: if K cells are placed by a density r ≥ c > 0, the squared bias with one bin per
cell is about ∫ (f'/r)²/(12 K²). The density r need not be bounded or square integrable. The cells
near almost every x have length about 1/(K r(x)). The means of f'² over the cells converge to f'²
almost everywhere and in L¹, and they dominate the bias (Pratt's lemma). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FewKnots
open GeneralPilot SharpRisk GridGeneral
variable {f g r : ℝ → ℝ} {c : ℝ}

/-- The points p of a menu of K cells placed by r. -/
def PlacedBy (r : ℝ → ℝ) (p : ℕ → ℝ) (K : ℕ) : Prop :=
  Mesh p K ∧ ∀ i ≤ K, prim r (p i) = i / K

/-- The sum over the cells of a sequence of meshes. -/
theorem seq_bias {P : ℕ → ℕ → ℝ} {G : ℕ → ℕ} {δ : ℝ → ℝ} {C l : ℝ} (h : MeshSeq P G δ C l)
    (hD : Dens f g) : Tendsto (fun n : ℕ => (n:ℝ) * cellBias f (P n) (G n) / cb n) atTop
      (𝓝 (∫ x, g x ^ 2 * δ x ^ 2 / 12 ∂unitVol)) := by
  let F (n J : ℕ) : ℝ := (n:ℝ) * SharpRisk.bias f (P n J) (P n (J+1)) /
    (cb n * (P n (J+1) - P n J))
  let H (n J : ℕ) : ℝ := C^2 * ((∫ x in P n J..P n (J+1), g x ^ 2) / (P n (J+1) - P n J))
  have hlt : ∀ᶠ n in atTop, ∀ J < G n, P n J < P n (J+1) := by
    filter_upwards [h.mesh] with n h1 J hJ using h1.lt _ _ (by omega) hJ
  have hmon : ∀ᶠ n in atTop, ∀ i j, i ≤ j → j ≤ G n → P n i ≤ P n j :=
    h.mesh.mono fun _ h1 _ _ hij hj => h1.win_all.le hij hj
  have hin : ∀ᶠ n in atTop, ∀ J ∈ Finset.range (G n),
      0 ≤ P n J ∧ P n J ≤ P n (J+1) ∧ P n (J+1) ≤ 1 := by
    filter_upwards [h.mesh, hlt] with n h1 h2 J hJ
    have hJ := Finset.mem_range.1 hJ
    exact ⟨(h1.win_all.mem hJ.le).1, (h2 J hJ).le, (h1.win_all.mem hJ).2⟩
  have hx1 : ∀ᵐ x ∂unitVol, 0 < δ x ∧ (HasDerivAt f (g x) x ∧
      HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u ^ 2) (g x ^ 2) x) ∧
      ∃ k : ℕ → ℕ, NearWin x (δ x) 1 (fun n => shiftMesh (P n) (k n)) ∧
        ∀ᶠ n in atTop, k n < G n ∧ x ∈ Ico (P n (k n)) (P n (k n + 1)) := by
    filter_upwards [h.fn.bound, ae_hasDeriv hD, h.cells 1 one_pos] with x a b ⟨k, hk⟩
    refine ⟨a.1, b.2, k, ?_, ?_⟩
    · simpa only [mul_one] using hk.win
    · simpa only [mul_one, Nat.div_one] using hk.mem
  have hmain := pratt_eventually (φ := fun n => blockFn (P n) (Finset.range (G n)) (F n))
    (H := fun n => blockFn (P n) (Finset.range (G n)) (H n))
    (φ' := fun x => g x ^ 2 * δ x ^ 2 / 12) (H' := fun x => C^2 * g x ^ 2)
    ((dens_sq_int hD).const_mul _) ?_ ?_ ?_ ?_
  · refine hmain.congr' ?_
    filter_upwards [hlt, hin, cb_eventually] with n h1 h2 hc
    rw [blockFn_integral h2, cellBias, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have := sub_pos.2 (h1 J (Finset.mem_range.1 hJ))
    simp only [F]; field_simp
  · filter_upwards [hlt, h.gap, cb_eventually] with n h1 h2 hc
    have h0 : ∀ J ∈ Finset.range (G n), 0 ≤ F n J ∧ F n J ≤ H n J := fun J hJ => by
      have hJ := Finset.mem_range.1 hJ
      have hw := sub_pos.2 (h1 J hJ)
      have h3 := SharpRisk.bias_nonneg (f := f) (h1 J hJ).le
      have h4 := bias_le_energy hD (h1 J hJ).le
      have h5 : 0 ≤ ∫ x in P n J..P n (J+1), g x ^ 2 :=
        intervalIntegral.integral_nonneg_of_forall (h1 J hJ).le fun _ => sq_nonneg _
      refine ⟨by positivity, ?_⟩
      have h6 := h2 J hJ
      set w := P n (J+1) - P n J
      calc F n J ≤ (n:ℝ) * (w^2 * ∫ x in P n J..P n (J+1), g x ^ 2) / (cb n * w) := by
            simp only [F]; gcongr
        _ = (cb n * w)^2 * ((∫ x in P n J..P n (J+1), g x ^ 2) / w) := by
            rw [← cb_cube n]; field_simp
        _ ≤ H n J := by simp only [H]; gcongr
    exact ⟨(blockFn_measurable _ _ _).aestronglyMeasurable, blockFn_integrable _ _ _, fun x =>
      ⟨blockFn_nonneg (fun J hJ => (h0 J hJ).1) x, blockFn_mono subset_rfl
        (fun J hJ => (h0 J hJ).2) (fun J hJ => (h0 J hJ).1.trans (h0 J hJ).2) x⟩⟩
  · filter_upwards [hx1] with x ⟨hd, hx, k, hk, hmem⟩
    have h1 := hk.cost_bias hD.cont hd hx.1 (i := 0) (j := 1) one_pos le_rfl
    have h2 := hk.width 1 le_rfl
    simp only [shiftMesh, add_zero, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul] at h1 h2
    have h3 := h1.div h2 hd.ne'
    have e : g x ^ 2 * δ x ^ 3 / 12 / δ x = g x ^ 2 * δ x ^ 2 / 12 := by field_simp
    rw [e] at h3
    refine h3.congr' ?_
    filter_upwards [hmem, hmon] with n h4 h5
    exact (blockFn_eq (F := F n) h5 subset_rfl (Finset.mem_range.2 h4.1) h4.2).symm
  · filter_upwards [hx1] with x ⟨hd, hx, k, hk, hmem⟩
    have h2 := hk.width 1 le_rfl
    simp only [shiftMesh, add_zero, Nat.cast_one, one_mul] at h2
    have hw0 : Tendsto (fun n => P n (k n + 1) - P n (k n)) atTop (𝓝 0) := by
      have := h2.mul (cb_atTop.const_div_atTop 1)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [cb_eventually] with n hc
      field_simp
    have hmem' : ∀ᶠ n in atTop, P n (k n) ≤ x ∧ x < P n (k n + 1) := hmem.mono fun n h => h.2
    have hl : Tendsto (fun n => P n (k n)) atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hw0.const_sub x)
        tendsto_const_nhds (hmem'.mono fun n h => ?_) (hmem'.mono fun n h => h.1)
      linarith [h.2]
    have hr : Tendsto (fun n => P n (k n + 1)) atTop (𝓝 x) := by
      have := hl.add hw0
      rw [add_zero] at this
      exact this.congr fun n => by ring
    refine ((straddle hx.2 hmem' hl hr).const_mul (C^2)).congr' ?_
    filter_upwards [hmem, hmon] with n h4 h5
    refine Eq.trans ?_ (blockFn_eq (F := H n) h5 subset_rfl (Finset.mem_range.2 h4.1) h4.2).symm
    rw [intervalIntegral.integral_interval_sub_left (hD.sq _ _) (hD.sq _ _)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.mesh, hlt, hin] with n h1 h2 h3
    rw [blockFn_integral h3]
    have e2 : ∀ J ∈ Finset.range (G n), (P n (J+1) - P n J) * H n J =
        C^2 * ∫ x in P n J..P n (J+1), g x ^ 2 := fun J hJ => by
      have := sub_pos.2 (h2 J (Finset.mem_range.1 hJ))
      simp only [H]; field_simp
    have e3 := intervalIntegral.sum_integral_adjacent_intervals (n := G n) (μ := volume)
      (a := P n) (f := fun x => g x ^ 2) fun J _ => hD.sq _ _
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, e3, h1.first, h1.last, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, unitVol]

/-- **The squared bias of a menu.** -/
theorem dens_menu_bias (hD : Dens f g) (hc : 0 < c) (hr : Placement r c) {p : ℕ → ℕ → ℝ}
    (hp : ∀ K, 0 < K → PlacedBy r (p K) K) :
    Tendsto (fun K : ℕ => (K:ℝ)^2 * cellBias f (p K) K) atTop
      (𝓝 ((∫ x, g x ^ 2 / r x ^ 2 ∂unitVol) / 12)) := by
  let G (n : ℕ) : ℕ := ⌊cb n⌋₊
  have hG : Tendsto (fun n => (G n:ℝ) / cb n) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp cb_atTop
  have hG0 : ∀ᶠ n in atTop, 0 < G n :=
    (cb_atTop.eventually_ge_atTop 1).mono fun n h => Nat.floor_pos.2 h
  have hs : PlacedSeq r (fun _ => r) G (fun n => p (G n)) c 1 :=
    ⟨hc, one_pos, hr, fun _ => hr, by simp [l1], hG, hG0.mono fun n h => (hp _ h).1,
      hG0.mono fun n h => (hp _ h).2⟩
  have h1 := seq_bias (hs.meshSeq (by simp [l1])) hD
  have hcube : Tendsto (fun K : ℕ => K^3) atTop atTop := tendsto_pow_atTop three_ne_zero
  have e1 : ∫ x, g x ^ 2 * (1 / (1 * r x)) ^ 2 / 12 ∂unitVol =
      (∫ x, g x ^ 2 / r x ^ 2 ∂unitVol) / 12 := by
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [one_mul, inv_pow, div_eq_mul_inv]
  rw [e1] at h1
  refine (h1.comp hcube).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have e2 : cb (K^3) = K := by
    rw [cb, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hK'.le]; norm_num
  have e3 : G (K^3) = K := by simp only [G, e2, Nat.floor_natCast]
  simp only [Function.comp, e2, e3]
  push_cast; field_simp

theorem menu_bias_limit (h : H1Density f) (hc : 0 < c) (hr : Placement r c) {p : ℕ → ℕ → ℝ}
    (hp : ∀ K, 0 < K → PlacedBy r (p K) K) :
    Tendsto (fun K : ℕ => (K:ℝ)^2 * cellBias f (p K) K) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, (deriv f x)^2 / (r x)^2) / 12)) := by
  have h1 := dens_menu_bias h.dens hc hr hp
  have e : ∫ x, (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2 / r x ^ 2 ∂unitVol =
      ∫ x in (0:ℝ)..1, (deriv f x)^2 / (r x)^2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((GridGeneral.ext_ae f).mono fun x hx => by simp only [hx.2])
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [cellBias_ext f (hp K hK).1]

end OracleCount.FewKnots

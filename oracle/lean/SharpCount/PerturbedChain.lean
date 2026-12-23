module

public import SharpCount.InnerStep

/-! # Block comparison with a tilted cost

The chain of `block_compare` depends on the partition only. Here the cost of a step is changed by a
small amount, and the change is bounded by increments of a potential. Inner steps have the better
potential G'. The proofs are those of `SharpRisk.Ends` and `SharpRisk.Compare`. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T k i j : ℕ}
  {z D U ε η ω R s t L W : ℝ} {c : ℕ → ℕ → ℝ} {G G' : ℕ → ℝ}

section
variable (S : Setting f g X B T k z D U ε η ω R)
include S

/-- Right end, `right_end` for a tilted cost. -/
theorem right_tilt (hs1 : z + U ≤ s) (hs2 : s ≤ z + T*U - U) (hi : i < T*k)
    (hsi : s ∈ Ico (pt z D i) (pt z D (i+1)))
    (hno : ∀ x ∈ Ioo (s+η*U) (z + T*U - U), ¬ SharpRisk.IsKnot B x)
    (hc : ∀ p q, p < q → q ≤ T*k → c p q ≤ cellCost f X z D p q + (G q - G p)) :
    opt c (T*k) ≤ opt c i + n*sqErr f X B s (z+T*U) +
      2*η*n*U*(T*U)*en g (pt z D i) (z+T*U) +
      9*n*U^2*en g (z+T*U-3*U) (z+T*U) + R/2 + (G (T*k) - G i) := by
  have hU := S.U_pos
  have hn := S.np
  have hη := S.η_pos
  have hD := S.D_le_third
  have hηU := S.ηU_pos
  have hηU' := S.ηU_le
  have hR := S.R_nonneg
  have hk := S.k_pos
  have hT := S.Tk_le
  have hsi2 := hsi.2
  rw [pt_succ] at hsi2
  have hT' : (0:ℝ) < T := by have := S.five; positivity
  have hw : 0 ≤ 2*η*n*U*(T*U) := by positivity
  have ei := S.pt_le_end hi.le
  have p1 := mul_nonneg hw (en_nonneg (g := g) ei)
  have ik : i ≤ T*k-k := by
    by_contra! h
    have := S.pt_lt h
    rw [S.pt_last] at this; linarith [hsi.1]
  rcases le_or_gt (z + T*U - 2*U) s with hcs | hcs
  · have h1 := opt_le c hi
    have g1 := hc _ _ hi le_rfl
    have h2 := S.cost_short le_rfl (by simp) (by omega : i+k ≤ T*k)
      (show z+T*U-3*U ≤ pt z D i by linarith) S.pt_end.le
      (by rw [S.pt_end]; linarith)
    have p2 := mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show s ≤ z+T*U by linarith))
    linarith
  · have hik : i + k ≤ T*k-k := by
      by_contra! h
      have h1 := S.pt_lt h
      have h2 : pt z D (i+k) = pt z D i + U := by rw [S.unit]; unfold pt; push_cast; ring
      rw [S.pt_last, h2] at h1; linarith [hsi.1]
    have h1 := opt_le c (show i < T*k-k by omega)
    have h2 := opt_le c (show T*k-k < T*k by omega)
    have g1 := hc _ _ (show i < T*k-k by omega) (by omega)
    have g2 := hc _ _ (show T*k-k < T*k by omega) le_rfl
    have h3 := S.cost_short le_rfl (by simp) (by omega : T*k-k+k ≤ T*k)
      (show z+T*U-3*U ≤ pt z D (T*k-k) by rw [S.pt_last]; linarith) S.pt_end.le
      (by rw [S.pt_end, S.pt_last]; linarith)
    have h4 := S.cost_base (by omega : T*k-k ≤ T*k) (by simp) hik
    rw [S.pt_last] at h4
    have q1 : pt z D i ≤ s+η*U := by linarith [hsi.1]
    have q2 : s+η*U ≤ z+T*U-U := by linarith
    have h5 := bias_trim S.dens (ρ := 2*(η*U)) q1 q2 (by linarith)
    change _ ≤ _ + _*en g _ _ at h5
    have r1 := S.right
    have r0 := S.left
    have h6 := bias_le_sqErr (X := X) S.dens.cont S.part (show 0 ≤ s+η*U by linarith) q2
      (by linarith) hno
    have h7 := sqErr_mono (X := X) S.dens.cont S.part (show 0 ≤ s by linarith)
      (show s ≤ s+η*U by linarith) q2 (show z+T*U-U ≤ z+T*U by linarith) r1
    have h8 : 2*(η*U)*(z+T*U-U-pt z D i)*en g (pt z D i) (z+T*U-U) ≤
        2*(η*U)*(T*U)*en g (pt z D i) (z+T*U) := by
      refine mul_le_mul ?_ (en_mono S.dens le_rfl (q1.trans q2) (by linarith))
        (en_nonneg (q1.trans q2)) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith [S.le_pt i]) (by positivity)
    have h9 := mul_le_mul_of_nonneg_left (show bias f (pt z D i) (z+T*U-U) ≤
      sqErr f X B s (z+T*U) + 2*(η*U)*(T*U)*en g (pt z D i) (z+T*U) by linarith) hn.le
    linarith

/-- Left end, `left_end` for a tilted cost. -/
theorem left_tilt (ht1 : z + U ≤ t) (ht2 : t ≤ z + T*U - U) (hj : j < T*k)
    (htj : t ∈ Ico (pt z D j) (pt z D (j+1))) (hno : ∀ x ∈ Ioo (z+U) t, ¬ SharpRisk.IsKnot B x)
    (hc : ∀ p q, p < q → q ≤ T*k → c p q ≤ cellCost f X z D p q + (G q - G p)) :
    opt c j ≤ n*sqErr f X B z t + 9*n*U^2*en g z (z+3*U) + R/2 +
      (G j - G 0) := by
  have hU := S.U_pos
  have hn := S.np
  have hR := S.R_nonneg
  have hk := S.k_pos
  have hT := S.Tk_le
  have hD := S.D_le_third
  have hηU' := S.ηU_le
  have r0 := S.left
  have r1 := S.right
  have z0 : pt z D 0 = z := by simp [pt]
  have htj2 := htj.2
  rw [pt_succ] at htj2
  have hkj : k ≤ j := by
    by_contra! h
    have := S.pt_le h
    rw [S.pt_unit, pt_succ] at this; linarith
  rcases lt_or_ge t (z+2*U) with hcs | hcs
  · have h1 := opt_le c (show 0 < j by omega)
    have g1 := hc _ _ (show 0 < j by omega) hj.le
    have h2 := S.cost_short hj.le (by simp) (by omega : 0+k ≤ j) z0.ge
      (show pt z D j ≤ z+3*U by linarith [htj.1]) (by rw [z0]; linarith [htj.1])
    have p2 := mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show z ≤ t by linarith))
    rw [opt_zero] at h1
    linarith
  · have hkj2 : k + k ≤ j := by
      by_contra! h
      have h1 := S.pt_le h
      have h2 : pt z D (k+k) = z + 2*U := by rw [S.unit]; unfold pt; push_cast; ring
      rw [h2, pt_succ] at h1; linarith
    have h1 := opt_le c hk
    have h2 := opt_le c (show k < j by omega)
    have g1 := hc _ _ hk (by omega)
    have g2 := hc _ _ (show k < j by omega) hj.le
    have h3 := S.cost_short (by omega : k ≤ T*k) (by simp) (by omega : 0+k ≤ k) z0.ge
      (show pt z D k ≤ z+3*U by rw [S.pt_unit]; linarith) (by rw [z0, S.pt_unit]; linarith)
    have h4 := S.cost_flat hj.le (by simp) hkj2
      (by rw [S.pt_unit]; exact fun x hx => hno x ⟨hx.1, hx.2.trans_le htj.1⟩)
    have h5 := sqErr_mono (X := X) S.dens.cont S.part r0 (S.le_pt k)
      (S.pt_le hkj) htj.1 (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hn.le
    rw [opt_zero] at h1
    linarith

/-- From a knot s, rounded down to the mesh, to the end of the block. Inner steps use the potential
G'. The last steps use G, and the difference is at most W since the last bin is short. -/
theorem from_tilt (K : Finset ℝ) (hK : ∀ x, x ∈ K ↔ SharpRisk.IsKnot B x ∧ z+U ≤ x ∧ x ≤ z+T*U-U)
    (hc : ∀ p q, p < q → q ≤ T*k → c p q ≤ cellCost f X z D p q + (G q - G p))
    (hin : ∀ s t i j, SharpRisk.IsKnot B s → SharpRisk.IsKnot B t → s+η*U ≤ t → z ≤ s → t ≤ z+T*U →
      (∀ x ∈ Ioo (s+η*U) t, ¬ SharpRisk.IsKnot B x) → i < j → j < T*k →
      s ∈ Ico (pt z D i) (pt z D (i+1)) → t ∈ Ico (pt z D j) (pt z D (j+1)) →
      cellCost f X z D i j ≤ (1+3*ε)*(n*sqErr f X B s t) + 8*ω/(ε*η^2)*((t-s)/U) +
        2*η*n*U*(T*U)*en g (pt z D i) (pt z D j) →
      c i j ≤ cellCost f X z D i j + (G' j - G' i))
    (hlong : ∀ p q, z ≤ p → p ≤ q → q ≤ z+T*U → (∀ x ∈ Ioo p q, ¬ SharpRisk.IsKnot B x) → q-p ≤ L)
    (hL : 0 ≤ L) (hW : ∀ i ≤ T*k, z+T*U-pt z D i ≤ L+3*U →
      G (T*k) - G i ≤ G' (T*k) - G' i + W)
    (N : ℕ) : ∀ s i, s ∈ K → i < T*k → s ∈ Ico (pt z D i) (pt z D (i+1)) →
      (K.filter (s < ·)).card = N →
    opt c (T*k) ≤ opt c i +
      (1+3*ε)*(n*sqErr f X B s (z+T*U)) + 8*ω/(ε*η^2)*((z+T*U-s)/U) +
      2*η*n*U*(T*U)*en g (pt z D i) (z+T*U) +
      9*n*U^2*en g (z+T*U-3*U) (z+T*U) + R/2 + (G' (T*k) - G' i) + W := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s i hs hi hsi hN
    obtain ⟨ks, hs1, hs2⟩ := (hK s).mp hs
    have hU := S.U_pos
    have hn := S.np
    have hηU := S.ηU_pos
    have hε := S.ε_pos
    have hη := S.η_pos
    have hω := S.ω_nonneg
    have r0 := S.left
    have r1 := S.right
    by_cases hex : (K.filter (s+η*U ≤ ·)).Nonempty
    · obtain ⟨t, htm, hmin⟩ := Finset.exists_min_image _ id hex
      obtain ⟨htK, hst⟩ := Finset.mem_filter.mp htm
      obtain ⟨kt, ht1, ht2⟩ := (hK t).mp htK
      obtain ⟨j, hj, htj⟩ := S.exists_cell (show z ≤ t by linarith) (show t < z+T*U by linarith)
      have hno : ∀ x ∈ Ioo (s+η*U) t, ¬ SharpRisk.IsKnot B x := fun x hx kx =>
        (hmin x (Finset.mem_filter.mpr ⟨(hK x).mpr ⟨kx, by linarith [hx.1], by linarith [hx.2]⟩,
          hx.1.le⟩)).not_gt hx.2
      obtain ⟨hij, h1⟩ := S.interior ks kt hst hno hi hj hsi htj
      have g1 := hin s t i j ks kt hst (by linarith) (by linarith) hno hij hj hsi htj h1
      have hcard : (K.filter (t < ·)).card < N := by
        rw [← hN]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
          ⟨t, Finset.mem_filter.mpr ⟨htK, by linarith⟩, by simp⟩)
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx1, by linarith⟩
      have h2 := ih _ hcard t j htK hj htj rfl
      have h3 := opt_le c hij
      have h4 := sqErr_add (X := X) S.dens.cont S.part (show 0 ≤ s by linarith)
        (show s ≤ t by linarith) (show t ≤ z+T*U by linarith) r1
      have h5 := en_add S.dens (pt z D i) (pt z D j) (z+T*U)
      have h6 : (z+T*U-s)/U = (t-s)/U + (z+T*U-t)/U := by ring
      rw [← h4, ← h5, h6]
      linarith
    · have hno : ∀ x ∈ Ioo (s+η*U) (z+T*U-U), ¬ SharpRisk.IsKnot B x := fun x hx kx =>
        hex ⟨x, Finset.mem_filter.mpr ⟨(hK x).mpr ⟨kx, by linarith [hx.1], hx.2.le⟩, hx.1.le⟩⟩
      have h1 := right_tilt S hs1 hs2 hi hsi hno hc
      have hD := S.D_le_third
      have hηU' := S.ηU_le
      have hsi2 := hsi.2
      rw [pt_succ] at hsi2
      have g1 : z+T*U-pt z D i ≤ L+3*U := by
        rcases le_total (s+η*U) (z+T*U-U) with h | h
        · have := hlong _ _ (by linarith) h (by linarith) hno
          linarith
        · linarith
      have g2 := hW i hi.le g1
      have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
        (show s ≤ z+T*U by linarith)))
      have p2 : 0 ≤ 8*ω/(ε*η^2)*((z+T*U-s)/U) :=
        mul_nonneg (by positivity) (div_nonneg (by linarith) hU.le)
      linarith

/-- **The block comparison for a tilted cost**, for a block without a long bin. -/
theorem compare_tilt
    (hc : ∀ p q, p < q → q ≤ T*k → c p q ≤ cellCost f X z D p q + (G q - G p))
    (hin : ∀ s t i j, SharpRisk.IsKnot B s → SharpRisk.IsKnot B t → s+η*U ≤ t → z ≤ s → t ≤ z+T*U →
      (∀ x ∈ Ioo (s+η*U) t, ¬ SharpRisk.IsKnot B x) → i < j → j < T*k →
      s ∈ Ico (pt z D i) (pt z D (i+1)) → t ∈ Ico (pt z D j) (pt z D (j+1)) →
      cellCost f X z D i j ≤ (1+3*ε)*(n*sqErr f X B s t) + 8*ω/(ε*η^2)*((t-s)/U) +
        2*η*n*U*(T*U)*en g (pt z D i) (pt z D j) →
      c i j ≤ cellCost f X z D i j + (G' j - G' i))
    (hlong : ∀ p q, z ≤ p → p ≤ q → q ≤ z+T*U → (∀ x ∈ Ioo p q, ¬ SharpRisk.IsKnot B x) → q-p ≤ L)
    (hL : 0 ≤ L) (hLT : L < T*U-2*U)
    (hW : ∀ i ≤ T*k, z+T*U-pt z D i ≤ L+3*U → G (T*k) - G i ≤ G' (T*k) - G' i + W)
    (hW0 : ∀ j ≤ T*k, pt z D j - z ≤ L+3*U → G j - G 0 ≤ G' j - G' 0 + W) :
    opt c (T*k) ≤ (1+3*ε)*(n*sqErr f X B z (z+T*U)) +
      8*T/(ε*η^2)*ω + R + 2*η*n*U*(T*U)*en g z (z+T*U) +
      9*n*U^2*(en g z (z+3*U) + en g (z+T*U-3*U) (z+T*U)) + (G' (T*k) - G' 0) + 2*W := by
  classical
  have hU := S.U_pos
  have hn := S.np
  have hε := S.ε_pos
  have hη := S.η_pos
  have hω := S.ω_nonneg
  have r0 := S.left
  have r1 := S.right
  have hT : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have hTU : 0 ≤ T*U := by positivity
  have w0 : 0 ≤ 2*η*n*U*(T*U) := by positivity
  let K := (finite_knots B).toFinset.filter fun x => z+U ≤ x ∧ x ≤ z+T*U-U
  have hK (x : ℝ) : x ∈ K ↔ SharpRisk.IsKnot B x ∧ z+U ≤ x ∧ x ≤ z+T*U-U := by simp [K]
  have hne : K.Nonempty := by
    by_contra hne
    have := hlong (z+U) (z+T*U-U) (by linarith) (by linarith) (by linarith)
      fun x hx kx => hne ⟨x, (hK x).mpr ⟨kx, hx.1.le, hx.2.le⟩⟩
    linarith
  obtain ⟨t, htK, hmin⟩ := Finset.exists_min_image K id hne
  obtain ⟨kt, ht1, ht2⟩ := (hK t).mp htK
  obtain ⟨j, hj, htj⟩ := S.exists_cell (show z ≤ t by linarith) (show t < z+T*U by linarith)
  have hno : ∀ x ∈ Ioo (z+U) t, ¬ SharpRisk.IsKnot B x := fun x hx kx =>
    (hmin x ((hK x).mpr ⟨kx, hx.1.le, by linarith [hx.2]⟩)).not_gt hx.2
  have h1 := left_tilt S ht1 ht2 hj htj hno hc
  have h2 := from_tilt S K hK hc hin hlong hL hW _ t j htK hj htj rfl
  have h3 := hW0 j hj.le (by
    have := hlong _ _ (by linarith) ht1 (by linarith) hno
    linarith [htj.1])
  have h4 := sqErr_add (X := X) S.dens.cont S.part r0 (show z ≤ t by linarith)
    (show t ≤ z+T*U by linarith) r1
  have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
    (show z ≤ t by linarith)))
  have h5 := mul_le_mul_of_nonneg_left (en_mono S.dens (S.le_pt j) (S.pt_le_end hj.le)
    (le_refl (z+T*U))) w0
  have h6 : 8*ω/(ε*η^2)*((z+T*U-t)/U) ≤ 8*T/(ε*η^2)*ω := by
    have : (z+T*U-t)/U ≤ T := by rw [div_le_iff₀ hU]; linarith
    calc _ ≤ 8*ω/(ε*η^2)*T := by gcongr
      _ = _ := by ring
  rw [← h4]
  linarith

end
end OracleCount.SharpCount

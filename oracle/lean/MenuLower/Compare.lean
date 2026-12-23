module

public import SharpRisk.Compare
public import MenuLower.Bar

/-! # The block comparison for allowed cells

The block comparison of the free lower bound (SharpRisk/Compare) moves the knots of a partition down
to the mesh. Its chain visits only the cells with a knot and four base points near the ends. So the
bound holds for the least cost over the chains through a set A of cells, if A contains the base
points and every cell with a knot. The proofs follow SharpRisk/Ends and SharpRisk/Compare. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open GeneralPilot SharpRisk

/-- A contains the base points and all cells with knots away from the ends. -/
structure Allowed (B : Bins) (z D U : ℝ) (T k : ℕ) (A : Finset ℕ) : Prop where
  first : k ∈ A
  pre : T*k-k ∈ A
  last : T*k ∈ A
  knot : ∀ x, SharpRisk.IsKnot B x → z+U ≤ x → x ≤ z+T*U-U → ∀ i,
    x ∈ Ico (pt z D i) (pt z D (i+1)) → i ∈ A

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T k i j : ℕ}
  {z D U ε η ω R s t : ℝ} {A : Finset ℕ}

section
variable (S : Setting f g X B T k z D U ε η ω R) (H : Allowed B z D U T k A)
include S H

/-- **Right end.** From the last knot s, rounded down to the mesh, to the end of the block. -/
theorem bar_right_end (hs1 : z + U ≤ s) (hs2 : s ≤ z + T*U - U) (hi : i < T*k)
    (hsi : s ∈ Ico (pt z D i) (pt z D (i+1)))
    (hno : ∀ x ∈ Ioo (s+η*U) (z + T*U - U), ¬ SharpRisk.IsKnot B x) :
    opt (barCost A (T*k) (cellCost f X z D)) (T*k) ≤
      opt (barCost A (T*k) (cellCost f X z D)) i + n*sqErr f X B s (z+T*U) +
      2*η*n*U*(T*U)*en g (pt z D i) (z+T*U) +
      9*n*U^2*en g (z+T*U-3*U) (z+T*U) + R/2 := by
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
  rcases le_or_gt (z + T*U - 2*U) s with hc | hc
  · have h1 := bar_step (m := T*k) (c := cellCost f X z D) H.last hi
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
    have h1 := bar_step (m := T*k) (c := cellCost f X z D) H.pre (show i < T*k-k by omega)
    have h2 := bar_step (m := T*k) (c := cellCost f X z D) H.last (show T*k-k < T*k by omega)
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

/-- **Left end.** From the start of the block to the first knot t, rounded down to the mesh. -/
theorem bar_left_end (ht1 : z + U ≤ t) (ht2 : t ≤ z + T*U - U) (hj : j < T*k)
    (htj : t ∈ Ico (pt z D j) (pt z D (j+1))) (hjA : j ∈ A)
    (hno : ∀ x ∈ Ioo (z+U) t, ¬ SharpRisk.IsKnot B x) :
    opt (barCost A (T*k) (cellCost f X z D)) j ≤
      n*sqErr f X B z t + 9*n*U^2*en g z (z+3*U) + R/2 := by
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
  rcases lt_or_ge t (z+2*U) with hc | hc
  · have h1 := bar_step (m := T*k) (c := cellCost f X z D) hjA (show 0 < j by omega)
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
    have h1 := bar_step (m := T*k) (c := cellCost f X z D) H.first hk
    have h2 := bar_step (m := T*k) (c := cellCost f X z D) hjA (show k < j by omega)
    have h3 := S.cost_short (by omega : k ≤ T*k) (by simp) (by omega : 0+k ≤ k) z0.ge
      (show pt z D k ≤ z+3*U by rw [S.pt_unit]; linarith) (by rw [z0, S.pt_unit]; linarith)
    have h4 := S.cost_flat hj.le (by simp) hkj2
      (by rw [S.pt_unit]; exact fun x hx => hno x ⟨hx.1, hx.2.trans_le htj.1⟩)
    have h5 := sqErr_mono (X := X) S.dens.cont S.part r0 (S.le_pt k)
      (S.pt_le hkj) htj.1 (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hn.le
    rw [opt_zero] at h1
    linarith

/-- **No knots** at distance one unit or more from the ends. -/
theorem bar_no_knots (hno : ∀ x ∈ Icc (z+U) (z+T*U-U), ¬ SharpRisk.IsKnot B x) :
    opt (barCost A (T*k) (cellCost f X z D)) (T*k) ≤
      n*sqErr f X B z (z+T*U) + 9*n*U^2*en g z (z+3*U) +
      9*n*U^2*en g (z+T*U-3*U) (z+T*U) + R := by
  have hU := S.U_pos
  have hn := S.np
  have hR := S.R_nonneg
  have hk := S.k_pos
  have hT := S.Tk_le
  have z0 : pt z D 0 = z := by simp [pt]
  have h1 := bar_step (m := T*k) (c := cellCost f X z D) H.first hk
  have h2 := bar_step (m := T*k) (c := cellCost f X z D) H.pre (show k < T*k-k by omega)
  have h3 := bar_step (m := T*k) (c := cellCost f X z D) H.last (show T*k-k < T*k by omega)
  have c1 := S.cost_short (by omega : k ≤ T*k) (by simp) (by omega : 0+k ≤ k) z0.ge
    (show pt z D k ≤ z+3*U by rw [S.pt_unit]; linarith) (by rw [z0, S.pt_unit]; linarith)
  have c2 := S.cost_flat (by omega : T*k-k ≤ T*k) (by simp) (by omega : k+k ≤ T*k-k)
    (by rw [S.pt_unit, S.pt_last]; exact fun x hx => hno x ⟨hx.1.le, hx.2.le⟩)
  have c3 := S.cost_short le_rfl (by simp) (by omega : T*k-k+k ≤ T*k)
    (show z+T*U-3*U ≤ pt z D (T*k-k) by rw [S.pt_last]; linarith) S.pt_end.le
    (by rw [S.pt_end, S.pt_last]; linarith)
  have h5 := sqErr_mono (X := X) S.dens.cont S.part S.left (S.le_pt k)
    (S.pt_le (by omega : k ≤ T*k-k)) (S.pt_le_end (by omega : T*k-k ≤ T*k)) S.right
  have h6 := mul_le_mul_of_nonneg_left h5 hn.le
  rw [opt_zero] at h1
  linarith

/-- From a knot s, rounded down to the mesh, to the end of the block. -/
theorem bar_from_knot (K : Finset ℝ)
    (hK : ∀ x, x ∈ K ↔ SharpRisk.IsKnot B x ∧ z+U ≤ x ∧ x ≤ z+T*U-U)
    (N : ℕ) : ∀ s i, s ∈ K → i < T*k → s ∈ Ico (pt z D i) (pt z D (i+1)) →
      (K.filter (s < ·)).card = N →
    opt (barCost A (T*k) (cellCost f X z D)) (T*k) ≤ opt (barCost A (T*k) (cellCost f X z D)) i +
      (1+3*ε)*(n*sqErr f X B s (z+T*U)) + 8*ω/(ε*η^2)*((z+T*U-s)/U) +
      2*η*n*U*(T*U)*en g (pt z D i) (z+T*U) +
      9*n*U^2*en g (z+T*U-3*U) (z+T*U) + R/2 := by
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
      have hcard : (K.filter (t < ·)).card < N := by
        rw [← hN]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
          ⟨t, Finset.mem_filter.mpr ⟨htK, by linarith⟩, by simp⟩)
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx1, by linarith⟩
      have h2 := ih _ hcard t j htK hj htj rfl
      have h3 := bar_step (m := T*k) (c := cellCost f X z D) (H.knot t kt ht1 ht2 j htj) hij
      have h4 := sqErr_add (X := X) S.dens.cont S.part (show 0 ≤ s by linarith)
        (show s ≤ t by linarith) (show t ≤ z+T*U by linarith) r1
      have h5 := en_add S.dens (pt z D i) (pt z D j) (z+T*U)
      have h6 : (z+T*U-s)/U = (t-s)/U + (z+T*U-t)/U := by ring
      rw [← h4, ← h5, h6]
      linarith
    · have hno : ∀ x ∈ Ioo (s+η*U) (z+T*U-U), ¬ SharpRisk.IsKnot B x := fun x hx kx =>
        hex ⟨x, Finset.mem_filter.mpr ⟨(hK x).mpr ⟨kx, by linarith [hx.1], hx.2.le⟩, hx.1.le⟩⟩
      have h1 := bar_right_end S H hs1 hs2 hi hsi hno
      have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
        (show s ≤ z+T*U by linarith)))
      have p2 : 0 ≤ 8*ω/(ε*η^2)*((z+T*U-s)/U) :=
        mul_nonneg (by positivity) (div_nonneg (by linarith) hU.le)
      linarith

/-- The block comparison in local coordinates. -/
theorem bar_compare : opt (barCost A (T*k) (cellCost f X z D)) (T*k) ≤
    (1+3*ε)*(n*sqErr f X B z (z+T*U)) +
    8*T/(ε*η^2)*ω + R + 2*η*n*U*(T*U)*en g z (z+T*U) +
    9*n*U^2*(en g z (z+3*U) + en g (z+T*U-3*U) (z+T*U)) := by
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
  by_cases hne : K.Nonempty
  · obtain ⟨t, htK, hmin⟩ := Finset.exists_min_image K id hne
    obtain ⟨kt, ht1, ht2⟩ := (hK t).mp htK
    obtain ⟨j, hj, htj⟩ := S.exists_cell (show z ≤ t by linarith) (show t < z+T*U by linarith)
    have h1 := bar_left_end S H ht1 ht2 hj htj (H.knot t kt ht1 ht2 j htj) fun x hx kx =>
      (hmin x ((hK x).mpr ⟨kx, hx.1.le, by linarith [hx.2]⟩)).not_gt hx.2
    have h2 := bar_from_knot S H K hK _ t j htK hj htj rfl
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
  · have h1 := bar_no_knots S H fun x hx kx => hne ⟨x, (hK x).mpr ⟨kx, hx.1, hx.2⟩⟩
    have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show z ≤ z+T*U by linarith)))
    have p2 := mul_nonneg w0 (en_nonneg (g := g) (show z ≤ z+T*U by linarith))
    have p3 : 0 ≤ 8*T/(ε*η^2)*ω := by positivity
    linarith

end

/-- **Block comparison.** Deterministic in the partition B. -/
theorem bar_block_compare {f g : ℝ → ℝ} (hD : Dens f g) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, 0 ≤ X i) {B : Bins} (hB : FreePartition B) {N T k J : ℕ} (hT : 5 ≤ T) (hk : 0 < k)
    (hJ : J < N) {ω R ε η : ℝ} (hb : BlockBounds f X N T k J ω R)
    {A : Finset ℕ} (h1A : k ∈ A) (h2A : T*k-k ∈ A) (h3A : T*k ∈ A)
    (hKA : ∀ x, SharpRisk.IsKnot B x → 0 < x → x < 1 → ∀ i < T*k,
      x ∈ Ico (node N (T*k) J i) (node N (T*k) J (i+1)) → i ∈ A)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) :
    barBlock f X N (T*k) J A ≤
      (1+3*ε) * (n * ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2) +
      8*T/(ε*η^2)*ω + R + 2*η*n/((N:ℝ)^2*T) * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * ((∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), g x ^ 2) +
        ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, g x ^ 2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hnode (i : ℕ) : node N (T*k) J i = pt ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) i := by
    rw [node, pt]; push_cast; ring
  have he : (J:ℝ)/N + T*(1/((N:ℝ)*T)) = ((J:ℝ)+1)/N := by field_simp
  have S : Setting f g X B T k ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) (1/((N:ℝ)*T)) ε η ω R :=
    { dens := hD, n_pos := hn, obs := hX, part := hB, k_pos := hk, five := hT
      D_pos := by positivity
      unit := by field_simp
      left := by positivity
      right := by
        rw [he, div_le_one hN]; exact_mod_cast hJ
      ε_pos := hε, ε_le := hε1, η_le := hη, fine := hkη
      cell := fun i hi y hy => by
        have h := hb.cell i hi y (by rwa [hnode, hnode])
        rw [hnode, div_le_iff₀ hn', ← le_div_iff₀ (by positivity)] at h
        exact h.trans_eq (by ring)
      base := fun i j hj hij h => by
        have hik : i ≤ T*k := by omega
        have h1 : ∃ b ∈ ({0, k, T*k-k, T*k} : Finset ℕ), i = b ∨ j = b := by
          rcases hij with h | h | h | h
          · exact ⟨_, by simp, Or.inl h⟩
          · exact ⟨k, by simp, Or.inl h⟩
          · exact ⟨T*k-k, by simp, Or.inr h⟩
          · exact ⟨T*k, by simp, Or.inr h⟩
        obtain ⟨b, hbm, h1⟩ := h1
        have h2 := hb.base b hbm i hik j hj h1 h
        have h3 : (0:ℝ) < (j:ℝ)-i := by
          rw [sub_pos]; exact_mod_cast (show i < j by omega)
        rw [hnode, hnode] at h2
        refine le_of_eq_of_le ?_ h2
        field_simp }
  have hU : 0 < 1/((N:ℝ)*T) := by positivity
  have H : Allowed B ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) (1/((N:ℝ)*T)) T k A :=
    { first := h1A, pre := h2A, last := h3A
      knot := fun x hx hx1 hx2 i hi => by
        have h0 : 0 ≤ (J:ℝ)/N := by positivity
        have h1 : ((J:ℝ)+1)/N ≤ 1 := by rw [div_le_one hN]; exact_mod_cast hJ
        rw [he] at hx2
        refine hKA x hx (by linarith) (by linarith) i (S.lt_of_pt (hi.1.trans_lt ?_))
          (by rwa [hnode, hnode])
        rw [S.pt_end, he]; linarith }
  have h := bar_compare S H
  rw [he] at h
  have h1 : barBlock f X N (T*k) J A =
      opt (barCost A (T*k) (cellCost f X ((J:ℝ)/N) (1/((N:ℝ)*(T*k))))) (T*k) := by
    rw [barBlock]; congr 2; ext i j
    rw [blockCost, hnode, hnode, cellCost]
  rw [h1]
  refine h.trans_eq ?_
  have e1 : 2*η*n*(1/((N:ℝ)*T))*(T*(1/((N:ℝ)*T))) = 2*η*n/((N:ℝ)^2*T) := by field_simp
  have e2 : 9*(n:ℝ)*(1/((N:ℝ)*T))^2 = 9*n/((N:ℝ)*T)^2 := by field_simp
  have e3 : 3*(1/((N:ℝ)*T)) = 3/((N:ℝ)*T) := by ring
  rw [e1, e2, e3]
  rfl

end OracleCount.MenuLower

module

public import SharpRisk.Ends

/-! # Comparison of an arbitrary partition with mesh partitions

`block_compare` is Lemma 7 of the note. For every sample and every partition with real knots, the
best mesh partition of a block costs at most the loss of the given partition on the block, up to
errors that do not depend on the partition. The chain is built by induction on the number of knots
that remain to the right. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

namespace Setting
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T k : ℕ} {z D U ε η ω R : ℝ}

section
variable (S : Setting f g X B T k z D U ε η ω R)
include S

/-- From a knot s, rounded down to the mesh, to the end of the block. -/
theorem from_knot (K : Finset ℝ) (hK : ∀ x, x ∈ K ↔ IsKnot B x ∧ z+U ≤ x ∧ x ≤ z+T*U-U)
    (N : ℕ) : ∀ s i, s ∈ K → i < T*k → s ∈ Ico (pt z D i) (pt z D (i+1)) →
      (K.filter (s < ·)).card = N →
    opt (cellCost f X z D) (T*k) ≤ opt (cellCost f X z D) i +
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
      have hno : ∀ x ∈ Ioo (s+η*U) t, ¬ IsKnot B x := fun x hx kx =>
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
      have h3 := opt_le (cellCost f X z D) hij
      have h4 := sqErr_add (X := X) S.dens.cont S.part (show 0 ≤ s by linarith)
        (show s ≤ t by linarith) (show t ≤ z+T*U by linarith) r1
      have h5 := en_add S.dens (pt z D i) (pt z D j) (z+T*U)
      have h6 : (z+T*U-s)/U = (t-s)/U + (z+T*U-t)/U := by ring
      rw [← h4, ← h5, h6]
      linarith
    · have hno : ∀ x ∈ Ioo (s+η*U) (z+T*U-U), ¬ IsKnot B x := fun x hx kx =>
        hex ⟨x, Finset.mem_filter.mpr ⟨(hK x).mpr ⟨kx, by linarith [hx.1], hx.2.le⟩, hx.1.le⟩⟩
      have h1 := S.right_end hs1 hs2 hi hsi hno
      have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
        (show s ≤ z+T*U by linarith)))
      have p2 : 0 ≤ 8*ω/(ε*η^2)*((z+T*U-s)/U) :=
        mul_nonneg (by positivity) (div_nonneg (by linarith) hU.le)
      linarith

/-- The block comparison in local coordinates. -/
theorem compare : opt (cellCost f X z D) (T*k) ≤ (1+3*ε)*(n*sqErr f X B z (z+T*U)) +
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
  have hK (x : ℝ) : x ∈ K ↔ IsKnot B x ∧ z+U ≤ x ∧ x ≤ z+T*U-U := by simp [K]
  by_cases hne : K.Nonempty
  · obtain ⟨t, htK, hmin⟩ := Finset.exists_min_image K id hne
    obtain ⟨kt, ht1, ht2⟩ := (hK t).mp htK
    obtain ⟨j, hj, htj⟩ := S.exists_cell (show z ≤ t by linarith) (show t < z+T*U by linarith)
    have h1 := S.left_end ht1 ht2 hj htj fun x hx kx =>
      (hmin x ((hK x).mpr ⟨kx, hx.1.le, by linarith [hx.2]⟩)).not_gt hx.2
    have h2 := S.from_knot K hK _ t j htK hj htj rfl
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
  · have h1 := S.no_knots fun x hx kx => hne ⟨x, (hK x).mpr ⟨kx, hx.1, hx.2⟩⟩
    have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show z ≤ z+T*U by linarith)))
    have p2 := mul_nonneg w0 (en_nonneg (g := g) (show z ≤ z+T*U by linarith))
    have p3 : 0 ≤ 8*T/(ε*η^2)*ω := by positivity
    linarith

end
end Setting

/-- **Block comparison.** Deterministic in the partition B. -/
theorem block_compare {f g : ℝ → ℝ} (hD : Dens f g) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, 0 ≤ X i) {B : Bins} (hB : FreePartition B) {N T k J : ℕ} (hT : 5 ≤ T) (hk : 0 < k)
    (hJ : J < N) {ω R ε η : ℝ} (hb : BlockBounds f X N T k J ω R)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) :
    blockOpt f X N (T*k) J ≤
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
  have h := S.compare
  rw [he] at h
  have h1 : blockOpt f X N (T*k) J = opt (cellCost f X ((J:ℝ)/N) (1/((N:ℝ)*(T*k)))) (T*k) := by
    rw [blockOpt]; congr 1; ext i j
    rw [blockCost, hnode, hnode, cellCost]
  rw [h1]
  refine h.trans_eq ?_
  have e1 : 2*η*n*(1/((N:ℝ)*T))*(T*(1/((N:ℝ)*T))) = 2*η*n/((N:ℝ)^2*T) := by field_simp
  have e2 : 9*(n:ℝ)*(1/((N:ℝ)*T))^2 = 9*n/((N:ℝ)*T)^2 := by field_simp
  have e3 : 3*(1/((N:ℝ)*T)) = 3/((N:ℝ)*T) := by ring
  rw [e1, e2, e3]
  rfl

end OracleCount.SharpRisk

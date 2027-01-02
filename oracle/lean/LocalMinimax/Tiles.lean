import LocalMinimax.Ramp

/-! # Equal blocks in some of M equal pieces of [0,1] -/

open Set
noncomputable section
namespace OracleCount.LocalMinimax

variable {M : ℕ} {G : Finset (Fin M)} {N : Fin M → ℕ}

/-- The length of the blocks in the piece m. -/
def tile (M : ℕ) (N : Fin M → ℕ) (m : Fin M) : ℝ := 1/((M:ℝ) * N m)

theorem tile_mul (hM : 0 < M) (hN : ∀ m, 0 < N m) (m : Fin M) : N m * tile M N m = 1/M := by
  have h1 : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have h2 : (0:ℝ) < N m := Nat.cast_pos.mpr (hN m)
  unfold tile; field_simp

theorem tile_pos (hM : 0 < M) (hN : ∀ m, 0 < N m) (m : Fin M) : 0 < tile M N m := by
  have h1 : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have h2 : (0:ℝ) < N m := Nat.cast_pos.mpr (hN m)
  unfold tile; positivity

theorem tile_in (hM : 0 < M) (hN : ∀ m, 0 < N m) (m : Fin M) (j : Fin (N m)) :
    (m:ℝ)/M ≤ m/M + j * tile M N m ∧ m/M + j * tile M N m + tile M N m ≤ ((m:ℝ)+1)/M := by
  have h1 := tile_pos hM hN m
  have h2 := tile_mul hM hN m
  have h3 : (((j:ℕ)+1 : ℕ):ℝ) ≤ N m := by exact_mod_cast j.2
  push_cast at h3
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j:ℕ)], ?_⟩
  rw [add_div]
  nlinarith [mul_le_mul_of_nonneg_right h3 h1.le]

/-- N m equal blocks in each piece [m/M, (m+1)/M] with m in G. -/
def tiles (hM : 0 < M) (hN : ∀ m, 0 < N m) (G : Finset (Fin M)) :
    Blocks (Σ m : G, Fin (N m)) where
  a z := (z.1.1:ℕ)/M + (z.2:ℕ) * tile M N z.1
  l z := tile M N z.1
  pos z := tile_pos hM hN _
  lo z := le_trans (by positivity) (tile_in hM hN z.1.1 z.2).1
  hi z := by
    refine (tile_in hM hN z.1.1 z.2).2.trans ?_
    have h1 : (0:ℝ) < M := Nat.cast_pos.mpr hM
    rw [div_le_one h1]
    exact_mod_cast z.1.1.2
  disj := by
    have key (x y : Σ m : G, Fin (N m)) (h : x.1.1 < y.1.1) :
        (x.1.1:ℕ)/M + (x.2:ℕ) * tile M N x.1 + tile M N x.1 ≤
          ((y.1.1:ℕ):ℝ)/M + (y.2:ℕ) * tile M N y.1 := by
      refine (tile_in hM hN x.1.1 x.2).2.trans (le_trans ?_ (tile_in hM hN y.1.1 y.2).1)
      have : ((x.1.1:ℕ):ℝ) + 1 ≤ (y.1.1:ℕ) := by exact_mod_cast h
      gcongr
    intro x y hxy
    rcases lt_trichotomy x.1.1 y.1.1 with h | h | h
    · exact .inl (key x y h)
    · obtain ⟨m, j⟩ := x
      obtain ⟨m', j'⟩ := y
      obtain rfl : m = m' := Subtype.ext h
      have hj : j ≠ j' := fun h => hxy (by rw [h])
      have h1 := (tile_pos hM hN m.1).le
      have step (p q : Fin (N m)) (h : p < q) : ((m.1:ℕ):ℝ)/M + (p:ℕ) * tile M N m + tile M N m ≤
          ((m.1:ℕ):ℝ)/M + (q:ℕ) * tile M N m := by
        have h3 : (((p:ℕ)+1 : ℕ):ℝ) ≤ (q:ℕ) := by exact_mod_cast h
        push_cast at h3
        nlinarith [mul_le_mul_of_nonneg_right h3 h1]
      rcases hj.lt_or_gt with h | h
      · exact .inl (step j j' h)
      · exact .inr (step j' j h)
    · exact .inr (key y x h)

theorem tiles_sum (hM : 0 < M) (hN : ∀ m, 0 < N m) (g : Fin M → ℝ) :
    ∑ z : Σ m : G, Fin (N m), g z.1 * tile M N z.1 = ∑ m ∈ G, g m / M := by
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort G]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_left_comm, tile_mul hM hN]; ring

end OracleCount.LocalMinimax

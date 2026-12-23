module

public import PhiFinite.RunTools

/-! # One point for several

Part A of stage 5 in `oracle/notes/phi-law-finite.md`, (5.2) and Lemma 1 along the chain. All of
it holds for every path.

* `bin_ge_left`, `bin_ge_right`: a bin next to a bin of bounded length is not too short.
* `exchange`: (5.2), all points between two points of the chain are replaced by one coarse point.
* `bins_slope`, `chord_slope`: the slopes in a run differ by at most three times its length. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {b : ℕ → ℝ} {g : ℕ → ℝ} {i j k m M : ℕ}

/-! ### The cost in lengths -/

/-- The cost of a bin, with its square, cube, penalty, tax and site cost. -/
theorem fin_real (hδ : 0 < δ) (he : 0 < e) (b g : ℕ → ℝ) (h : i < j) : finCost δ e b g i j =
    (√δ * (psum g j - psum g i))^2 / (δ * ((j:ℝ) - i)) + (δ * ((j:ℝ) - i))^3 / 12 +
      e * δ / (δ * ((j:ℝ) - i)) + √(e * δ) * (δ * ((j:ℝ) - i)) * (flagF g i + flagF g j) + b j := by
  have := len_pos h
  have h1 : e * δ / (δ * ((j:ℝ) - i)) = e / ((j:ℝ) - i) := by field_simp
  rw [finCost, base_real hδ g h, Real.sqrt_mul he.le, h1]
  ring

theorem fin_lower (hδ : 0 < δ) (he : 0 < e) (b g : ℕ → ℝ) (h : i < j) :
    (√δ * (psum g j - psum g i))^2 / (δ * ((j:ℝ) - i)) + (δ * ((j:ℝ) - i))^3 / 12 + b j ≤
      finCost δ e b g i j := by
  have := len_pos h
  have f1 := flagF_nonneg g i
  have f2 := flagF_nonneg g j
  have h1 : 0 ≤ e * δ / (δ * ((j:ℝ) - i)) := by positivity
  have h2 : 0 ≤ √(e * δ) * (δ * ((j:ℝ) - i)) * (flagF g i + flagF g j) := by positivity
  rw [fin_real hδ he b g h]; linarith

theorem fin_upper (hδ : 0 < δ) (he : 0 < e) (b g : ℕ → ℝ) (h : i < j) : finCost δ e b g i j ≤
    (√δ * (psum g j - psum g i))^2 / (δ * ((j:ℝ) - i)) + (δ * ((j:ℝ) - i))^3 / 12 +
      e * δ / (δ * ((j:ℝ) - i)) + 2 * √(e * δ) * (δ * ((j:ℝ) - i)) + b j := by
  have := len_pos h
  have f1 := flagF_le_one g i
  have f2 := flagF_le_one g j
  have h2 : √(e * δ) * (δ * ((j:ℝ) - i)) * (flagF g i + flagF g j) ≤
      √(e * δ) * (δ * ((j:ℝ) - i)) * 2 := by gcongr; linarith
  rw [fin_real hδ he b g h]; linarith

/-! ### Lemma 1 for neighbours -/

theorem knot_next (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hb : Site b) (g : ℕ → ℝ) {i p j : ℕ}
    (h1 : Next (pts (finCost δ e b g) M) i p) (h2 : Next (pts (finCost δ e b g) M) p j) :
    √e * √δ / 2 ≤ (δ * ((p:ℝ) - i)) * (δ * ((j:ℝ) - p)) ∧
    |MeshExcess.slope g p j - MeshExcess.slope g i p| ≤ 3/2 * (δ * √δ) * ((j:ℝ) - i) := by
  obtain ⟨h3, h4, -⟩ := knot_shape hδ he he1 hb g (by have := h2.2.2.1; omega) (next_prev h2)
    (by have := h1.2.2.1; omega) (next_prev h1)
  refine ⟨?_, h4⟩
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  rw [div_le_iff₀ (by positivity)] at h3
  calc √e * √δ / 2 ≤ ((p:ℝ) - i) * ((j:ℝ) - p) * (2 * (δ * √δ)) * √δ / 2 := by gcongr
    _ = ((p:ℝ) - i) * ((j:ℝ) - p) * (δ * (√δ * √δ)) := by ring
    _ = _ := by rw [hsq]; ring

/-- The left bin of a knot p with a right bin of length at most Y is not too short. This gives the
least distance of the twins in part D. -/
theorem bin_ge_left {δ e Y : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) {M i p j : ℕ} (h1 : Next (pts (finCost δ e b g) M) i p)
    (h2 : Next (pts (finCost δ e b g) M) p j) (hY : δ * ((j:ℝ) - p) ≤ Y) :
    √e / (2 * Y) * √δ ≤ δ * ((p:ℝ) - i) := by
  have h3 := (knot_next hδ he he1 hb g h1 h2).1
  have h4 := len_pos h1.2.2.1
  have h5 := len_pos h2.2.2.1
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  rw [show √e / (2 * Y) * √δ = √e * √δ / 2 / Y by field_simp, div_le_iff₀ hY0]
  exact h3.trans (by gcongr)

/-- The right bin of a knot p with a left bin of length at most Y is not too short. -/
theorem bin_ge_right {δ e Y : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) {M i p j : ℕ} (h1 : Next (pts (finCost δ e b g) M) i p)
    (h2 : Next (pts (finCost δ e b g) M) p j) (hY : δ * ((p:ℝ) - i) ≤ Y) :
    √e / (2 * Y) * √δ ≤ δ * ((j:ℝ) - p) := by
  have h3 := (knot_next hδ he he1 hb g h1 h2).1
  have h4 := len_pos h1.2.2.1
  have h5 := len_pos h2.2.2.1
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  rw [show √e / (2 * Y) * √δ = √e * √δ / 2 / Y by field_simp, div_le_iff₀ hY0, mul_comm (δ * _)]
  exact h3.trans (by gcongr)

/-- Two bins of the chain: the slopes differ by at most three times the length from the beginning
of the first one to the end of the last one. -/
theorem bins_slope (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hb : Site b) (g : ℕ → ℝ)
    {i p x y : ℕ} (h1 : Next (pts (finCost δ e b g) M) i p)
    (h2 : Next (pts (finCost δ e b g) M) x y) (hx : i ≤ x) :
    |MeshExcess.slope g x y - MeshExcess.slope g i p| ≤ 3 * (δ * √δ) * ((y:ℝ) - i) := by
  have hη := unit_pos hδ
  have key : ∀ y x : ℕ, Next (pts (finCost δ e b g) M) x y → i ≤ x →
      |MeshExcess.slope g x y - MeshExcess.slope g i p| ≤
        3/2 * (δ * √δ) * (((y:ℝ) - i) + ((x:ℝ) - i)) := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro x h2 hx
      have h3 := len_pos h2.2.2.1
      rcases hx.eq_or_lt with rfl | hx
      · rw [h1.right_eq h2, sub_self, abs_zero, sub_self, add_zero]
        have : 0 ≤ (y:ℝ) - i := h3.le
        positivity
      · obtain ⟨w, hw, h4⟩ := exists_left h2.1 h1.1 hx
        have h5 := ih x h2.2.2.1 w h4 hw
        have h6 := (knot_next hδ he he1 hb g h4 h2).2
        have h7 := abs_sub_le (MeshExcess.slope g x y) (MeshExcess.slope g w x)
          (MeshExcess.slope g i p)
        linarith
  refine (key y x h2 hx).trans ?_
  have h3 := len_pos h2.2.2.1
  have : (x:ℝ) - i ≤ y - i := by linarith
  calc _ ≤ 3/2 * (δ * √δ) * (((y:ℝ) - i) + ((y:ℝ) - i)) := by gcongr
    _ = _ := by ring

/-- If all bins between two points of a chain have a slope near s, then so has the chord. -/
theorem chord_slope {P : Finset ℕ} {s C : ℝ} {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≤ y)
    (h : ∀ a b, Next P a b → x ≤ a → b ≤ y → |MeshExcess.slope g a b - s| ≤ C) :
    |psum g y - psum g x - s * ((y:ℝ) - x)| ≤ C * ((y:ℝ) - x) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    · obtain ⟨w, hw, h4⟩ := exists_left hy hx hxy
      have h5 := ih w h4.2.2.1 h4.1 hw fun a b h1 h2 h3 => h a b h1 h2 (h3.trans h4.2.2.1.le)
      have h6 := h w y h4 hw le_rfl
      have h7 := len_pos h4.2.2.1
      have h8 : psum g y - psum g w - s * ((y:ℝ) - w) =
          (MeshExcess.slope g w y - s) * ((y:ℝ) - w) := by
        unfold MeshExcess.slope; field_simp
      have h9 : |psum g y - psum g w - s * ((y:ℝ) - w)| ≤ C * ((y:ℝ) - w) := by
        rw [h8, abs_mul, abs_of_pos h7]; gcongr
      have h10 := abs_add_le (psum g w - psum g x - s * ((w:ℝ) - x))
        (psum g y - psum g w - s * ((y:ℝ) - w))
      have h11 : (psum g w - psum g x - s * ((w:ℝ) - x)) +
        (psum g y - psum g w - s * ((y:ℝ) - w)) = psum g y - psum g x - s * ((y:ℝ) - x) := by ring
      rw [h11] at h10
      linarith

/-! ### The exchange -/

/-- Between two of its points the chain costs at least the square of one bin, also if the points
are equal. -/
theorem part_lower (hδ : 0 < δ) (he : 0 < e) (hb : Site b) (g : ℕ → ℝ) {i j : ℕ}
    (hi : i ∈ pts (finCost δ e b g) M) (hj : j ∈ pts (finCost δ e b g) M) (hij : i ≤ j) :
    (√δ * (psum g j - psum g i))^2 / (δ * ((j:ℝ) - i)) ≤
      opt (finCost δ e b g) j - opt (finCost δ e b g) i := by
  rcases hij.eq_or_lt with rfl | hij
  · simp
  have hsq : √δ^2 = δ := Real.sq_sqrt hδ.le
  have e1 (x y : ℕ) : (√δ * (psum g y - psum g x))^2 / (δ * ((y:ℝ) - x)) =
      (psum g y - psum g x)^2 / ((y:ℝ) - x) := by
    rw [mul_pow, hsq, mul_div_mul_left _ _ hδ.ne']
  rw [e1]
  refine mid_sq (fun x y hxy _ => ?_) hj hi hij
  have h1 := fin_lower hδ he b g hxy
  have h2 := hb.1 y
  have h3 := len_pos hxy
  have h4 : 0 ≤ (δ * ((y:ℝ) - x))^3 / 12 := by positivity
  rw [← e1]; linarith

/-- **One point for several.** a and z are points of the chain, a' is the right neighbour of a, z'
the left neighbour of z, and i ≤ j are points between them. All points between a and z are replaced
by one coarse point t. The old chain is estimated from below: the squares of (a, i) and (j, z), and
the cubes of the first and of the last bin. -/
theorem exchange {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (_he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) {M a a' i j z' z t : ℕ} (ha : Next (pts (finCost δ e b g) M) a a') (hai : a' ≤ i)
    (hi : i ∈ pts (finCost δ e b g) M) (hij : i ≤ j) (hj : j ∈ pts (finCost δ e b g) M)
    (hjz : j ≤ z') (hz : Next (pts (finCost δ e b g) M) z' z) (hat : a < t) (htz : t < z)
    (ht : Even t) :
    (√δ * (psum g i - psum g a))^2 / (δ * ((i:ℝ) - a)) +
        (√δ * (psum g z - psum g j))^2 / (δ * ((z:ℝ) - j)) +
        ((δ * ((a':ℝ) - a))^3 + (δ * ((z:ℝ) - z'))^3) / 12 ≤
      (√δ * (psum g t - psum g a))^2 / (δ * ((t:ℝ) - a)) +
        (√δ * (psum g z - psum g t))^2 / (δ * ((z:ℝ) - t)) +
        ((δ * ((t:ℝ) - a))^3 + (δ * ((z:ℝ) - t))^3) / 12 +
        (e * δ / (δ * ((t:ℝ) - a)) + e * δ / (δ * ((z:ℝ) - t))) +
        2 * √(e * δ) * (δ * ((z:ℝ) - a)) := by
  have split {x y w : ℕ} (h1 : x ≤ y) (h2 : y ≤ w) (h3 : x < w) :
      (√δ * (psum g w - psum g x))^2 / (δ * ((w:ℝ) - x)) ≤
        (√δ * (psum g y - psum g x))^2 / (δ * ((y:ℝ) - x)) +
          (√δ * (psum g w - psum g y))^2 / (δ * ((w:ℝ) - y)) := by
    rcases h1.eq_or_lt with rfl | h1
    · simp
    rcases h2.eq_or_lt with rfl | h2
    · simp
    have h4 := sq_split (mul_pos hδ (len_pos h1)) (mul_pos hδ (len_pos h2))
      (√δ * (psum g y - psum g x)) (√δ * (psum g w - psum g y))
    convert h4 using 2 <;> ring
  -- the new chain
  have n1 := opt_le (finCost δ e b g) hat
  have n2 := opt_le (finCost δ e b g) htz
  have n3 := fin_upper hδ he b g hat
  have n4 := fin_upper hδ he b g htz
  rw [hb.2 t ht] at n3
  -- the old chain
  have o1 := next_opt ha
  have o2 := next_opt hz
  have o3 := fin_lower hδ he b g ha.2.2.1
  have o4 := fin_lower hδ he b g hz.2.2.1
  have o5 := part_lower hδ he hb g ha.2.1 hi hai
  have o6 := part_lower hδ he hb g hj hz.1 hjz
  have o7 := part_lower hδ he hb g hi hj hij
  have o8 : 0 ≤ (√δ * (psum g j - psum g i))^2 / (δ * ((j:ℝ) - i)) := by
    have : (0:ℝ) ≤ (j:ℝ) - i := sub_nonneg.2 (Nat.cast_le.2 hij)
    positivity
  have o9 := hb.1 a'
  have s1 := split ha.2.2.1.le hai (ha.2.2.1.trans_le hai)
  have s2 := split hjz hz.2.2.1.le (hjz.trans_lt hz.2.2.1)
  linarith

end OracleCount.PhiFinite

module

public import RegularSecond.LineGap.Var
public import RegularSecond.LineGap.Close

/-! # Mesh of grids

A grid (h,a) is written P = (1/h, b) with b the fractional part of a/h. The mesh consists of the
points with coordinates in $R^{-1}\mathbb Z$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {h : ℝ} {n : ℕ} {P Q : ℝ × ℝ} {m : ℝ} {j : ℤ}

/-! ## Normal form -/

theorem bin_shift_nat (hh : 0 < h) (a x : ℝ) (k : ℤ) :
    bin h (a - k * h) x = bin h a x + k := by
  unfold bin
  have : (x - (a - k * h)) / h = (x - a) / h + (k : ℤ) := by field_simp; ring
  rw [this, Int.ceil_add_intCast]; ring

/-- A shift of the origin by a multiple of h changes nothing. -/
theorem loss_shift (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (a : ℝ) (k : ℤ) (X : Fin n → ℝ) :
    loss f h (a - k * h) X = loss f h a X := by
  unfold loss hist count
  simp only [bin_shift_nat hh, add_left_inj]

/-- The normal form of a grid. -/
def nrm (G : ℝ × ℝ) : ℝ × ℝ := (1 / G.1, Int.fract (G.2 / G.1))

/-- The loss of a grid in normal form. -/
def lossP (f : ℝ → ℝ) (X : Fin n → ℝ) (P : ℝ × ℝ) : ℝ := loss f (1 / P.1) (P.2 / P.1) X

theorem lossP_nrm (f : ℝ → ℝ) {G : ℝ × ℝ} (hG : 0 < G.1) (X : Fin n → ℝ) :
    lossP f X (nrm G) = loss f G.1 G.2 X := by
  have e : Int.fract (G.2 / G.1) / (1 / G.1) = G.2 - (⌊G.2 / G.1⌋ : ℤ) * G.1 := by
    rw [Int.fract]; field_simp
  rw [lossP, nrm, one_div_one_div, e, loss_shift f hG]

theorem gridDist_le {G G' : ℝ × ℝ} : gridDist G G' ≤ dist2 (nrm G) (nrm G') := by
  have h1 : nd (G.2 / G.1 - G'.2 / G'.1) = nd ((nrm G').2 - (nrm G).2) := by
    have e : (nrm G').2 - (nrm G).2 = -(G.2 / G.1 - G'.2 / G'.1) +
        ((⌊G.2 / G.1⌋ - ⌊G'.2 / G'.1⌋ : ℤ) : ℝ) := by simp only [nrm, Int.fract]; push_cast; ring
    rw [e, nd_add_int, nd_neg]
  have h2 := nd_nonneg ((nrm G').2 - (nrm G).2)
  refine max_le ?_ ?_
  · rw [abs_sub_comm]; exact le_add_of_nonneg_right h2
  · change nd _ ≤ _
    rw [h1]; exact le_add_of_nonneg_left (abs_nonneg _)

theorem dist2_symm (P Q : ℝ × ℝ) : dist2 P Q = dist2 Q P := by
  rw [dist2, dist2, abs_sub_comm, ← nd_neg, neg_sub]

theorem dist2_tri (P Q S : ℝ × ℝ) : dist2 P S ≤ dist2 P Q + dist2 Q S := by
  have h1 := abs_add_le (S.1 - Q.1) (Q.1 - P.1)
  have h2 := nd_add (S.2 - Q.2) (Q.2 - P.2)
  rw [sub_add_sub_cancel] at h1 h2
  unfold dist2; linarith

/-! ## Rounding -/

/-- Round both coordinates down to multiples of 1/R. -/
def rd (R : ℕ) (P : ℝ × ℝ) : ℝ × ℝ := ((⌊P.1 * R⌋ : ℝ) / R, (⌊P.2 * R⌋ : ℝ) / R)

theorem floor_near {R : ℕ} (hR : 0 < R) (x : ℝ) : 0 ≤ x - ⌊x * R⌋ / R ∧ x - ⌊x * R⌋ / R ≤ 1 / R := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 := Int.floor_le (x * R)
  have h2 := Int.lt_floor_add_one (x * R)
  constructor
  · rw [sub_nonneg, div_le_iff₀ hR']; exact h1
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hR']; linarith

theorem dist2_rd {R : ℕ} (hR : 0 < R) (P : ℝ × ℝ) : dist2 P (rd R P) ≤ 2 / R := by
  obtain ⟨a1, a2⟩ := floor_near hR P.1
  obtain ⟨b1, b2⟩ := floor_near hR P.2
  have h1 : |(rd R P).1 - P.1| ≤ 1 / R := by
    rw [abs_sub_comm, rd, abs_of_nonneg a1]; exact a2
  have h2 : nd ((rd R P).2 - P.2) ≤ 1 / R := by
    refine (nd_le_abs _).trans ?_
    rw [abs_sub_comm, rd, abs_of_nonneg b1]; exact b2
  calc _ ≤ 1 / (R:ℝ) + 1 / R := add_le_add h1 h2
    _ = _ := by ring

/-- The mesh. -/
def mesh (R : ℕ) (U : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range (U + 1) ×ˢ Finset.range R).image fun p => ((p.1 : ℝ) / R, (p.2 : ℝ) / R)

theorem mesh_card (R U : ℕ) : (mesh R U).card ≤ (U + 1) * R := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

theorem rd_mem {R U : ℕ} (hR : 0 < R) (h1 : 0 ≤ P.1) (h2 : P.1 * R ≤ U) (h3 : P.2 ∈ Ico (0:ℝ) 1) :
    rd R P ∈ mesh R U := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  refine Finset.mem_image.2 ⟨(⌊P.1 * R⌋.toNat, ⌊P.2 * R⌋.toNat), ?_, ?_⟩
  · have a1 : ⌊P.1 * R⌋ ≤ U := by
      have : (⌊P.1 * R⌋ : ℝ) ≤ U := (Int.floor_le _).trans h2
      exact_mod_cast this
    have a2 : ⌊P.2 * R⌋ < R := by
      refine Int.floor_lt.2 ?_
      push_cast
      calc _ < 1 * (R:ℝ) := by gcongr; exact h3.2
        _ = _ := one_mul _
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor <;> dsimp only <;> omega
  · have a1 : 0 ≤ ⌊P.1 * R⌋ := Int.floor_nonneg.2 (by positivity)
    have a2 : 0 ≤ ⌊P.2 * R⌋ := Int.floor_nonneg.2 (mul_nonneg h3.1 hR'.le)
    have e1 : ((⌊P.1 * R⌋.toNat : ℕ) : ℝ) = ⌊P.1 * R⌋ := by exact_mod_cast Int.toNat_of_nonneg a1
    have e2 : ((⌊P.2 * R⌋.toNat : ℕ) : ℝ) = ⌊P.2 * R⌋ := by exact_mod_cast Int.toNat_of_nonneg a2
    simp only [rd, e1, e2]

theorem mesh_snd {R U : ℕ} (hQ : Q ∈ mesh R U) : Q.2 ∈ Ico (0:ℝ) 1 := by
  obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.1 hQ
  have h2 : v < R := Finset.mem_range.1 (Finset.mem_product.1 h).2
  have hR : (0:ℝ) < R := by exact_mod_cast (Nat.zero_le v).trans_lt h2
  exact ⟨by positivity, by rw [div_lt_one hR]; exact_mod_cast h2⟩

theorem mesh_fst {R U : ℕ} (hR : 0 < R) (hQ : Q ∈ mesh R U) : 0 ≤ Q.1 ∧ Q.1 * R ≤ U := by
  obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.1 hQ
  have h1 : u ≤ U := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)
  have hR : (0:ℝ) < R := by exact_mod_cast hR
  refine ⟨by positivity, ?_⟩
  simp only
  rw [div_mul_cancel₀ _ hR.ne']; exact_mod_cast h1

/-- All edges of the mesh grids are multiples of 1/U!. -/
theorem mesh_onMesh {R U : ℕ} (hR : 0 < R) (hQ : Q ∈ mesh R U) (h0 : 0 < Q.1) (j : ℤ) :
    OnMesh U.factorial (1 / Q.1) (Q.2 / Q.1 - j) := by
  obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.1 hQ
  have h1 : u ≤ U := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  simp only at h0
  have hu : (0:ℝ) < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · simp at h0
    · exact_mod_cast h
  have hu' : 0 < u := by exact_mod_cast hu
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hu' h1
  have ht' : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · rw [mul_zero] at ht; exact absurd ht (Nat.factorial_ne_zero _)
    · exact h
  have ht'' : (0:ℝ) < t := by exact_mod_cast ht'
  intro k
  refine ⟨(v + k * R - j * u) * t, ?_⟩
  rw [ht]; push_cast; field_simp; ring

/-- The edges of the rounded grid are close to those of the grid. -/
theorem nearby_rd {R W : ℕ} (hR : 0 < R) (h1 : 1 ≤ P.1) (h2 : 1 ≤ (rd R P).1)
    (h2' : (rd R P).1 ≤ 2 * m) (h3 : P.2 ∈ Ico (0:ℝ) 1) (hW : 2 * m * (|(j:ℝ)| + 2) + 1 ≤ W) :
    Nearby ((W + 2) / R) (-W) W (1 / P.1) (P.2 / P.1 - j) (1 / (rd R P).1)
      ((rd R P).2 / (rd R P).1 - j) := by
  set Q := rd R P with hQ
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  obtain ⟨a1, a2⟩ := floor_near hR P.1
  obtain ⟨b1, b2⟩ := floor_near hR P.2
  change 0 ≤ P.1 - Q.1 at a1
  change P.1 - Q.1 ≤ _ at a2
  change 0 ≤ P.2 - Q.2 at b1
  change P.2 - Q.2 ≤ _ at b2
  have q0 : 0 ≤ Q.2 := by
    rw [hQ, rd]
    have : (0:ℝ) ≤ ⌊P.2 * R⌋ := by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg h3.1 hR'.le)
    positivity
  have q1 : Q.2 < 1 := by linarith [h3.2]
  have hQ0 : 0 < Q.1 := by linarith
  have hP0 : 0 < P.1 := by linarith
  have j0 := abs_nonneg (j:ℝ)
  have j1 := le_abs_self (j:ℝ)
  have j2 := neg_abs_le (j:ℝ)
  have hQW : Q.1 * (|(j:ℝ)| + 2) + 1 ≤ W := le_trans (by gcongr) hW
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have e : Q.2 / Q.1 - j + ((-(W:ℤ) : ℤ) : ℝ) * (1 / Q.1) = (Q.2 - W) / Q.1 - j := by
      push_cast; field_simp; ring
    rw [e, sub_le_iff_le_add, div_le_iff₀ hQ0]
    nlinarith
  · have e : Q.2 / Q.1 - j + ((W:ℤ) : ℝ) * (1 / Q.1) = (Q.2 + W) / Q.1 - j := by
      push_cast; field_simp; ring
    rw [e, le_sub_iff_add_le, le_div_iff₀ hQ0]
    nlinarith
  · have e : P.2 / P.1 - j + k * (1 / P.1) - (Q.2 / Q.1 - j + k * (1 / Q.1)) =
        (P.2 - Q.2) / P.1 - (Q.2 + k) * (P.1 - Q.1) / (P.1 * Q.1) := by field_simp; ring
    have hk' : |Q.2 + k| ≤ 1 + W := by
      have h1 : -(W:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
      have h2 : (k:ℝ) ≤ W := by exact_mod_cast (Finset.mem_Icc.1 hk).2
      rw [abs_le]; constructor <;> linarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_nonneg b1, abs_of_nonneg a1, abs_of_pos hP0,
      abs_of_pos (mul_pos hP0 hQ0)]
    have t1 : (P.2 - Q.2) / P.1 ≤ 1 / R := (div_le_self b1 h1).trans b2
    have t2 : |Q.2 + k| * (P.1 - Q.1) / (P.1 * Q.1) ≤ (1 + W) * (1 / R) :=
      (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le h1 h2)).trans (by gcongr)
    calc _ ≤ 1 / (R:ℝ) + (1 + W) * (1 / R) := add_le_add t1 t2
      _ = _ := by ring

/-! ## The number of mesh points near a point -/

theorem card_near {R : ℕ} (hR : 0 < R) {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    ((Finset.Icc ⌈(x - δ) * R⌉ ⌊(x + δ) * R⌋).card : ℝ) ≤ 2 * δ * R + 1 := by
  have h1 := Int.le_ceil ((x - δ) * R)
  have h2 := Int.floor_le ((x + δ) * R)
  rw [Int.card_Icc]
  rcases le_total 0 (⌊(x + δ) * R⌋ + 1 - ⌈(x - δ) * R⌉) with h | h
  · have : (((⌊(x + δ) * R⌋ + 1 - ⌈(x - δ) * R⌉).toNat : ℕ) : ℝ) =
        ⌊(x + δ) * R⌋ + 1 - ⌈(x - δ) * R⌉ := by exact_mod_cast Int.toNat_of_nonneg h
    rw [this]; linarith
  · rw [Int.toNat_eq_zero.2 h, Nat.cast_zero]; positivity

theorem mem_near {R : ℕ} (hR : 0 < R) {δ x : ℝ} {u : ℕ} (h : |x - (u:ℝ) / R| ≤ δ) :
    (u : ℤ) ∈ Finset.Icc ⌈(x - δ) * R⌉ ⌊(x + δ) * R⌋ := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rw [abs_le] at h
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  push_cast
  constructor
  · rw [← le_div_iff₀ hR']; linarith
  · rw [← div_le_iff₀ hR']; linarith

theorem mesh_near_card {R U : ℕ} (hR : 0 < R) {δ : ℝ} (hδ : 0 ≤ δ) (hP : P.2 ∈ Ico (0:ℝ) 1) :
    (Nat.card {α : {Q // Q ∈ mesh R U} // ¬ δ ≤ dist2 α.1 P} : ℝ) ≤ 3 * (2 * δ * R + 1) ^ 2 := by
  classical
  let I (x : ℝ) := Finset.Icc ⌈(x - δ) * R⌉ ⌊(x + δ) * R⌋
  let T : Finset (ℝ × ℝ) := (I P.1 ×ˢ (I P.2 ∪ I (P.2 + 1) ∪ I (P.2 - 1))).image
    fun p => ((p.1 : ℝ) / R, (p.2 : ℝ) / R)
  have h1 (α : {α : {Q // Q ∈ mesh R U} // ¬ δ ≤ dist2 α.1 P}) : α.1.1 ∈ T := by
    obtain ⟨⟨Q, hQ⟩, h⟩ := α
    simp only at h ⊢
    have hs := mesh_snd hQ
    obtain ⟨⟨u, v⟩, h', rfl⟩ := Finset.mem_image.1 hQ
    simp only at hs h
    have hd := not_le.1 h
    unfold dist2 at hd
    simp only at hd
    have n0 := nd_nonneg (P.2 - (v:ℝ) / R)
    have n1 := abs_nonneg (P.1 - (u:ℝ) / R)
    refine Finset.mem_image.2 ⟨((u:ℤ), (v:ℤ)), Finset.mem_product.2 ⟨mem_near hR (by linarith), ?_⟩, by simp⟩
    have hr : |P.2 - (v:ℝ) / R - round (P.2 - (v:ℝ) / R)| ≤ δ := by
      change nd _ ≤ _; linarith
    set r := round (P.2 - (v:ℝ) / R) with hrd
    have r1 : |P.2 - (v:ℝ) / R - r| ≤ 1 / 2 := abs_sub_round _
    have r2 : -1 ≤ r ∧ r ≤ 1 := by
      rw [abs_le] at r1
      constructor
      · have : (-2:ℝ) < r := by linarith [hP.1, hs.2, r1.2]
        have : -2 < r := by exact_mod_cast this
        omega
      · have : (r:ℝ) < 2 := by linarith [hP.2, hs.1, r1.1]
        have : r < 2 := by exact_mod_cast this
        omega
    rw [Finset.mem_union, Finset.mem_union]
    have : r = 0 ∨ r = -1 ∨ r = 1 := by omega
    rcases this with h | h | h <;> rw [h] at hr
    · left; left; exact mem_near hR (by push_cast at hr; rwa [sub_zero] at hr)
    · left; right; refine mem_near hR (le_of_eq_of_le ?_ hr); push_cast; congr 1; ring
    · right; refine mem_near hR (le_of_eq_of_le ?_ hr); push_cast; congr 1; ring
  have h2 : Nat.card {α : {Q // Q ∈ mesh R U} // ¬ δ ≤ dist2 α.1 P} ≤ T.card := by
    rw [← Nat.card_eq_finsetCard T]
    exact Nat.card_le_card_of_injective (fun α => (⟨α.1.1, h1 α⟩ : T))
      fun α α' h => Subtype.ext (Subtype.ext (congrArg (fun t : T => t.1) h :))
  have h3 : T.card ≤ (I P.1).card * ((I P.2).card + (I (P.2 + 1)).card + (I (P.2 - 1)).card) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    gcongr
    exact (Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _)
  calc _ ≤ (((I P.1).card * ((I P.2).card + (I (P.2 + 1)).card + (I (P.2 - 1)).card) : ℕ) : ℝ) := by
        exact_mod_cast h2.trans h3
    _ ≤ (2 * δ * R + 1) * ((2 * δ * R + 1) + (2 * δ * R + 1) + (2 * δ * R + 1)) := by
        push_cast
        gcongr <;> exact card_near hR hδ _
    _ = _ := by ring

end OracleCount.RegularSecond.LineGap

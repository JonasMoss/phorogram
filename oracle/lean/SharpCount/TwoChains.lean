module

public import SharpCount.LocalBins

/-! # Two nearly optimal partitions on a good window

This is the deterministic half of the rigidity lemma. The window consists of 2n cells of H mesh
points. Two partitions are nearly optimal, their mean slopes agree on every cell, and the path is
not nearly affine on the window. Then the partitions have nearly the same interpolation
(`itp_close`), nearly the same bumps (`bump_close`), and so nearly the same tube mass
(`window_tube`).

The argument is shorter than in the note. The interpolations are compared at the ends of the cells
only, by second differences. For the bumps no case distinction is needed: if a knot of one partition
splits a bin of the other into lengths α and β, then αβ is small, and the difference of the two
bumps is a combination of such products. -/

open Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

variable {δ a : ℝ} {W : ℕ → ℝ} {π π' : Finset ℕ} {p q s e k x : ℕ}

/-! ### Bumps -/

/-- A knot of any kind inside a bin of a nearly optimal partition is near an end, unless the
interpolation is far from the path there. -/
theorem inner_knot (hδ : 0 < δ) (hs : s < k) (he : k < e) {z σ : ℝ}
    (hex : stepOf (cst δ W) s e ≤ best (cst δ W) s e + z) (hz : 0 ≤ z)
    (hσ : |W k - itp δ W s e k| ≤ σ) :
    (wid δ s k * wid δ k e)^2 ≤ 4*z*wid δ s e + 4*σ^2 := by
  have h1 := stepOf_split (W := W) hδ hs he
  have h2 := (best_add (cst δ W) hs.le he.le).trans
    (add_le_add (best_le_step _ hs) (best_le_step _ he))
  have h3 := wid_add δ s k e
  have a1 := wid_pos hδ hs
  have a2 := wid_pos hδ he
  have a3 := wid_pos hδ (hs.trans he)
  set α := wid δ s k
  set β := wid δ k e
  set w := wid δ s e
  have h4 : (W k - itp δ W s e k)^2 ≤ σ^2 := by rw [← sq_abs]; gcongr
  have h5 : α*β*w/4 - σ^2*w/(α*β) ≤ z := by
    have : (W k - itp δ W s e k)^2*w/(α*β) ≤ σ^2*w/(α*β) := by gcongr
    linarith
  have h6 : (α*β)^2*w ≤ 4*z*(α*β) + 4*σ^2*w := by
    have h7 : (α*β*w/4 - σ^2*w/(α*β))*(4*(α*β)) ≤ z*(4*(α*β)) := by gcongr
    have h8 : (α*β*w/4 - σ^2*w/(α*β))*(4*(α*β)) = (α*β)^2*w - 4*σ^2*w := by field_simp
    linarith
  have h9 : α*β ≤ w*w := by
    have : α ≤ w := by linarith
    have : β ≤ w := by linarith
    gcongr
  have h10 : (α*β)^2*w ≤ (4*z*w + 4*σ^2)*w := by
    have := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 4*z by linarith)
    nlinarith
  exact le_of_mul_le_mul_right h10 a3

/-- The bumps of two bins that contain x. The hypotheses say that the ends of each bin that lie
inside the other bin split it into parts with a small product. -/
theorem bump_close {s e s' e' x ζ : ℝ} (hζ : 0 ≤ ζ) (h1 : s ≤ x) (h2 : x ≤ e) (h3 : s' ≤ x)
    (h4 : x ≤ e') (a1 : s ≤ s' → (s'-s)*(e-s') ≤ ζ) (a2 : e' ≤ e → (e'-s)*(e-e') ≤ ζ)
    (a3 : s' ≤ s → (s-s')*(e'-s) ≤ ζ) (a4 : e ≤ e' → (e-s')*(e'-e) ≤ ζ) :
    |(x-s)*(e-x)/2 - (x-s')*(e'-x)/2| ≤ ζ := by
  have key : (x-s)*(e-x)/2 - (x-s')*(e'-x)/2 = ((s'-s)*(e-x) + (x-s')*(e-e'))/2 := by ring
  rw [key, abs_le]
  rcases le_total s s' with h5 | h5 <;> rcases le_total e e' with h6 | h6
  · have := a1 h5
    have := a4 h6
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h6),
      mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2)
      (sub_nonneg.2 h6)]
  · have := a1 h5
    have := a2 h6
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h6), mul_nonneg (sub_nonneg.2 h5)
      (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 (h5.trans (h3.trans h4))) (sub_nonneg.2 h6),
      mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h6)]
  · have := a3 h5
    have := a4 h6
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h6), mul_nonneg (sub_nonneg.2 h5)
      (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h6),
      mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)]
  · have := a3 h5
    have := a2 h6
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h6), mul_nonneg (sub_nonneg.2 h5)
      (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h6)]

/-! ### Interpolations -/

/-- A sequence with small second differences has a small second difference at large scale. -/
theorem second_diff {A : ℕ → ℝ} {n : ℕ} {ε : ℝ}
    (h : ∀ k, k+1 < 2*n → |A (k+1) - A k| ≤ ε) :
    |∑ k ∈ Finset.range n, (A (n+k) - A k)| ≤ n^2*ε := by
  have key (k j : ℕ) (hj : k + j < 2*n) : |A (k+j) - A k| ≤ j*ε := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := h (k+j) (by omega)
      have e : A (k+(j+1)) - A k = (A (k+j+1) - A (k+j)) + (A (k+j) - A k) := by
        rw [← add_assoc]; ring
      rw [e]; push_cast
      linarith [abs_add_le (A (k+j+1) - A (k+j)) (A (k+j) - A k)]
  calc _ ≤ ∑ k ∈ Finset.range n, |A (n+k) - A k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, n*ε := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [add_comm]; exact key k n (by omega)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Integral of the slope over cell k of the window that starts at y. -/
def Mean (δ : ℝ) (W : ℕ → ℝ) (π : Finset ℕ) (y H k : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico (y+k*H) (y+(k+1)*H), δ * Slp δ W π x

variable {y H n : ℕ}

theorem mean_eq (hδ : 0 < δ) (hq : q ∈ π) (hyq : y+(k+1)*H ≤ q) :
    Mean δ W π y H k = Itp δ W π (y+(k+1)*H) - Itp δ W π (y+k*H) :=
  (Itp_sub hδ hq (by gcongr; omega) hyq).symm

/-- Without a knot inside two neighbouring cells the two means are equal. -/
theorem mean_same (h : ∀ j ∈ π, y+k*H < j → y+(k+2)*H ≤ j) :
    Mean δ W π y H (k+1) = Mean δ W π y H k := by
  have key (x : ℕ) (h1 : y+k*H ≤ x) (h2 : x < y+(k+2)*H) :
      Slp δ W π x = Slp δ W π (y+k*H) := by
    obtain ⟨h3, h4⟩ := same_bin (π := π) h1 fun j hj h5 => h2.trans_le (h j hj h5)
    rw [Slp, Slp, h3, h4]
  have e1 : (k+1)*H = k*H + H := by ring
  have e2 : (k+2)*H = k*H + H + H := by ring
  rw [e2] at key
  have aux (z : ℕ) (h1 : y+k*H ≤ z) (h2 : z + H ≤ y+k*H+H+H) :
      ∑ x ∈ Finset.Ico z (z+H), δ * Slp δ W π x = H * (δ * Slp δ W π (y+k*H)) := by
    have : ∀ x ∈ Finset.Ico z (z+H), δ * Slp δ W π x = δ * Slp δ W π (y+k*H) := fun x hx => by
      rw [Finset.mem_Ico] at hx; rw [key x (by omega) (by omega)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
      nsmul_eq_mul]
  unfold Mean
  rw [show y+(k+1+1)*H = (y+(k+1)*H)+H by ring, show y+(k+1)*H = (y+k*H)+H by ring,
    aux _ (by omega) (by omega), aux _ le_rfl (by omega)]

/-- If the path is not nearly affine on the window, then some pair of neighbouring cells contains a
knot of π and a knot of π'. -/
theorem close_knots (hδ : 0 < δ) (hq : q ∈ π) (hend : y+2*n*H ≤ q) {ρ B : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : 2*n^2*ρ ≤ 1)
    (hm : ∀ k < 2*n, |Mean δ W π y H k - Mean δ W π' y H k| ≤ ρ)
    (hB : ∀ x, x = y ∨ x = y+n*H ∨ x = y+2*n*H → |W x - Itp δ W π x| ≤ B)
    (hna : 4*B + 1 < |W y - 2*W (y+n*H) + W (y+2*n*H)|) :
    ∃ k, k+1 < 2*n ∧ (∃ j ∈ π, y+k*H < j ∧ j < y+(k+2)*H) ∧
      ∃ j ∈ π', y+k*H < j ∧ j < y+(k+2)*H := by
  by_contra hc
  have h1 : ∀ k, k+1 < 2*n → |Mean δ W π y H (k+1) - Mean δ W π y H k| ≤ 2*ρ := by
    intro k hk
    by_cases h2 : ∃ j ∈ π, y+k*H < j ∧ j < y+(k+2)*H
    · have h3 : ∀ j ∈ π', y+k*H < j → y+(k+2)*H ≤ j := fun j hj h4 => by
        by_contra h5
        exact hc ⟨k, hk, h2, j, hj, h4, not_le.1 h5⟩
      have h4 := mean_same (δ := δ) (W := W) h3
      have h5 := hm k (by omega)
      have h6 := hm (k+1) hk
      rw [h4] at h6
      rw [abs_le] at h5 h6 ⊢
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    · push Not at h2
      rw [mean_same h2, sub_self, abs_zero]; linarith
  have h2 := second_diff (n := n) h1
  have tel (j N : ℕ) (hN : j + N ≤ 2*n) : ∑ k ∈ Finset.range N, Mean δ W π y H (j+k) =
      Itp δ W π (y+(j+N)*H) - Itp δ W π (y+j*H) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih (by omega), mean_eq hδ hq, ← add_assoc]
      · ring
      · refine le_trans ?_ hend
        gcongr; omega
  have e1 := tel n n (by omega)
  have e2 := tel 0 n (by omega)
  simp only [zero_add, zero_mul, add_zero] at e2
  rw [Finset.sum_sub_distrib, e1, e2, ← two_mul] at h2
  have b1 := hB y (.inl rfl)
  have b2 := hB _ (.inr (.inl rfl))
  have b3 := hB _ (.inr (.inr rfl))
  refine absurd hna (not_lt.2 ?_)
  rw [abs_le] at h2 b1 b2 b3 ⊢
  constructor <;> linarith [h2.1, h2.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- Integral of the slope difference from the start of the window to x. -/
theorem slope_diff (hδ : 0 < δ) (hH : 0 < H) {ρ E : ℝ} (hρ0 : 0 ≤ ρ)
    (hm : ∀ k < 2*n, |Mean δ W π y H k - Mean δ W π' y H k| ≤ ρ)
    (hE : ∑ x ∈ Finset.Ico y (y+2*n*H), δ * Slp δ W π x ^ 2 ≤ E)
    (hE' : ∑ x ∈ Finset.Ico y (y+2*n*H), δ * Slp δ W π' x ^ 2 ≤ E)
    (h1 : y ≤ x) (h2 : x ≤ y+2*n*H) :
    |∑ z ∈ Finset.Ico y x, δ * (Slp δ W π z - Slp δ W π' z)| ≤ 2*n*ρ + 2*√(H*δ*E) := by
  have hE0 : 0 ≤ E := (Finset.sum_nonneg fun _ _ => by positivity).trans hE
  set k := (x-y)/H with hk
  have k1 : k*H ≤ x-y := Nat.div_mul_le_self _ _
  have k2 : x-y < (k+1)*H := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hH
  have k3 : k ≤ 2*n := Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
  have b1 (N : ℕ) (hN : N ≤ 2*n) :
      |∑ z ∈ Finset.Ico y (y+N*H), δ * (Slp δ W π z - Slp δ W π' z)| ≤ N*ρ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [← Finset.sum_Ico_consecutive _ (show y ≤ y+N*H by omega)
        (show y+N*H ≤ y+(N+1)*H by gcongr; omega)]
      have e : ∑ z ∈ Finset.Ico (y+N*H) (y+(N+1)*H), δ * (Slp δ W π z - Slp δ W π' z) =
          Mean δ W π y H N - Mean δ W π' y H N := by
        rw [Mean, Mean, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]; push_cast
      linarith [abs_add_le (∑ z ∈ Finset.Ico y (y+N*H), δ * (Slp δ W π z - Slp δ W π' z))
        (Mean δ W π y H N - Mean δ W π' y H N), ih (by omega), hm N (by omega)]
  have aux (ρ' : Finset ℕ) (h : ∑ x ∈ Finset.Ico y (y+2*n*H), δ * Slp δ W ρ' x ^ 2 ≤ E) :
      ∑ z ∈ Finset.Ico (y+k*H) x, δ * |Slp δ W ρ' z| ≤ √(H*δ*E) := by
    refine Real.le_sqrt_of_sq_le ((slope_sum_sq hδ _ (by omega)).trans ?_)
    have h3 : wid δ (y+k*H) x ≤ H*δ := by
      have : wid δ (y+k*H) (y+k*H+H) = H*δ := by unfold wid; push_cast; ring
      rw [← this]
      exact wid_le hδ le_rfl (by rw [add_mul, one_mul] at k2; omega)
    have h4 : ∑ x ∈ Finset.Ico (y+k*H) x, δ * Slp δ W ρ' x ^ 2 ≤ E :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) h2)
        fun _ _ _ => by positivity).trans h
    have h5 : 0 ≤ ∑ x ∈ Finset.Ico (y+k*H) x, δ * Slp δ W ρ' x ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    gcongr
  have b2 : |∑ z ∈ Finset.Ico (y+k*H) x, δ * (Slp δ W π z - Slp δ W π' z)| ≤ 2*√(H*δ*E) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ z ∈ Finset.Ico (y+k*H) x, (δ * |Slp δ W π z| + δ * |Slp δ W π' z|) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [abs_mul, abs_of_pos hδ, ← mul_add]
          gcongr
          exact abs_sub _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [aux π hE, aux π' hE']
  rw [← Finset.sum_Ico_consecutive _ (show y ≤ y+k*H by omega) (show y+k*H ≤ x by omega)]
  have b3 : (k:ℝ)*ρ ≤ 2*n*ρ := by gcongr; exact_mod_cast k3
  linarith [abs_add_le (∑ z ∈ Finset.Ico y (y+k*H), δ * (Slp δ W π z - Slp δ W π' z))
    (∑ z ∈ Finset.Ico (y+k*H) x, δ * (Slp δ W π z - Slp δ W π' z)), b1 k k3]

/-- **The interpolations agree** on the whole window. -/
theorem itp_close (hδ : 0 < δ) (hH : 0 < H) (hq : q ∈ π) (hq' : q ∈ π')
    (hend : y+2*n*H ≤ q) {ρ B E σ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : 2*n^2*ρ ≤ 1)
    (hm : ∀ k < 2*n, |Mean δ W π y H k - Mean δ W π' y H k| ≤ ρ)
    (hB : ∀ x, x = y ∨ x = y+n*H ∨ x = y+2*n*H → |W x - Itp δ W π x| ≤ B)
    (hna : 4*B + 1 < |W y - 2*W (y+n*H) + W (y+2*n*H)|)
    (hE : ∑ x ∈ Finset.Ico y (y+2*n*H), δ * Slp δ W π x ^ 2 ≤ E)
    (hE' : ∑ x ∈ Finset.Ico y (y+2*n*H), δ * Slp δ W π' x ^ 2 ≤ E)
    (hmod : ∀ k, k+1 < 2*n → ∀ j j', y+k*H < j → j < y+(k+2)*H → y+k*H < j' →
      j' < y+(k+2)*H → |W j - W j'| ≤ σ)
    (h1 : y ≤ x) (h2 : x ≤ y+2*n*H) :
    |Itp δ W π x - Itp δ W π' x| ≤ σ + 4*n*ρ + 6*√(H*δ*E) := by
  have hE0 : 0 ≤ E := (Finset.sum_nonneg fun _ _ => by positivity).trans hE
  obtain ⟨k, hk, ⟨j, hj, j1, j2⟩, j', hj', j1', j2'⟩ := close_knots hδ hq hend hρ0 hρ hm hB hna
  have hkn : y+(k+2)*H ≤ y+2*n*H := by gcongr; omega
  -- the increment of the interpolation of π' between the two knots
  have inc {u v : ℕ} (huv : u ≤ v) (hu : y+k*H < u) (hv : v < y+(k+2)*H) :
      |Itp δ W π' v - Itp δ W π' u| ≤ 2*√(H*δ*E) := by
    rw [Itp_sub hδ hq' huv (by omega)]
    have c1 : (∑ z ∈ Finset.Ico u v, δ * |Slp δ W π' z|)^2 ≤ 4*(H*δ*E) := by
      refine (slope_sum_sq hδ _ huv).trans ?_
      have h3 : wid δ u v ≤ 4*(H*δ) := by
        have : wid δ (y+k*H) (y+(k+2)*H) = 2*(H*δ) := by unfold wid; push_cast; ring
        have h4 := wid_le hδ (j := v) (j' := y+(k+2)*H) hu.le hv.le
        have : 0 < H*δ := by positivity
        linarith
      have h4 : ∑ x ∈ Finset.Ico u v, δ * Slp δ W π' x ^ 2 ≤ E :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun _ _ _ => by positivity).trans hE'
      have h5 : 0 ≤ ∑ x ∈ Finset.Ico u v, δ * Slp δ W π' x ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      rw [← mul_assoc]
      gcongr
    have c2 := Real.le_sqrt_of_sq_le c1
    rw [Real.sqrt_mul (by norm_num), show √(4:ℝ) = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at c2
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq_of_le ?_ c2)
    exact Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_of_pos hδ]
  have inc' : |Itp δ W π' j' - Itp δ W π' j| ≤ 2*√(H*δ*E) := by
    rcases le_total j j' with h | h
    · exact inc h j1 j2'
    · rw [abs_sub_comm]; exact inc h j1' j2
  have hjj : |Itp δ W π j - Itp δ W π' j| ≤ σ + 2*√(H*δ*E) := by
    have e : Itp δ W π j - Itp δ W π' j = (W j - W j') + (Itp δ W π' j' - Itp δ W π' j) := by
      rw [Itp_knot δ W hj, Itp_knot δ W hj']; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hmod k hk j j' j1 j2 j1' j2') inc')
  -- transport to x through the start of the window
  have tr (u : ℕ) (hu1 : y ≤ u) (hu2 : u ≤ y+2*n*H) :
      |(Itp δ W π u - Itp δ W π' u) - (Itp δ W π y - Itp δ W π' y)| ≤
        2*n*ρ + 2*√(H*δ*E) := by
    have e : (Itp δ W π u - Itp δ W π' u) - (Itp δ W π y - Itp δ W π' y) =
        ∑ z ∈ Finset.Ico y u, δ * (Slp δ W π z - Slp δ W π' z) := by
      have e1 := Itp_sub (W := W) hδ hq hu1 (hu2.trans hend)
      have e2 := Itp_sub (W := W) hδ hq' hu1 (hu2.trans hend)
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← e1, ← e2]; ring
    rw [e]
    exact slope_diff hδ hH hρ0 hm hE hE' hu1 hu2
  have t1 := tr x h1 h2
  have t2 := tr j (by omega) (by omega)
  rw [abs_le] at t1 t2 hjj ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, hjj.1, hjj.2]

end OracleCount.SharpCount.Mesh

module

public import PhiFinite.CellsDefs
import Mathlib.Tactic

/-! # Replacing the knots near one place by one knot

A partition P is bounded above by the energy of any curve u with u = W on P, and by the second moment
of the cells about any centres μ that are constant on the bins (`tot_le_frame`). For the partition
itself, its interpolation and the midpoints, this is an equality (`frame_self`). `Frame.swap`: if all
knots in [l, r] are replaced by one knot t, then u and μ change in [l, r] only. So replacements at
disjoint places add up (`swap_all`), and the neighbours in the partition play no role. -/

open Finset
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpCount.Mesh PhiFinite

variable {δ : ℝ} {W : ℕ → ℝ} {m : ℕ}

/-- The energy of u and the second moment about μ on the cell x. -/
def cellF (δ : ℝ) (u μ : ℕ → ℝ) (x : ℕ) : ℝ :=
  (u (x+1) - u x)^2/δ + (δ*((x+1/2)*δ - μ x)^2 + δ^3/12)

/-- The curve u passes through the knots of P and μ is constant on its bins. -/
structure Frame (W : ℕ → ℝ) (m : ℕ) (P : Finset ℕ) (u μ : ℕ → ℝ) : Prop where
  part : Part P m
  knot : ∀ k ∈ P, u k = W k
  const : ∀ x y, x ≤ y → (∀ k ∈ P, x < k → y < k) → μ x = μ y

/-- Second moments of the cells of a bin. -/
theorem moment_sum (δ ν : ℝ) (s n : ℕ) :
    ∑ x ∈ Ico s (s+n), (δ*((x+1/2)*δ - ν)^2 + δ^3/12) =
      (n*δ)^3/12 + n*δ*((s+n/2)*δ - ν)^2 := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Cauchy and Schwarz for the increments of a curve. -/
theorem energy_lower (hδ : 0 < δ) (u : ℕ → ℝ) {s e : ℕ} (h : s < e) :
    (u e - u s)^2/(((e:ℝ)-s)*δ) ≤ ∑ x ∈ Ico s e, (u (x+1) - u x)^2/δ := by
  have h1 : (0:ℝ) < (e:ℝ) - s := sub_pos.2 (by exact_mod_cast h)
  have h2 := sq_sum_le_card_mul_sum_sq (s := Ico s e) (f := fun x => u (x+1) - u x)
  rw [sum_Ico_sub _ h.le, Nat.card_Ico, Nat.cast_sub h.le] at h2
  rw [← sum_div, div_le_div_iff₀ (by positivity) hδ]
  nlinarith

theorem energy_line (hδ : 0 < δ) {u : ℕ → ℝ} {s e : ℕ} (h : s < e) (a b : ℝ)
    (hu : ∀ x, s ≤ x → x ≤ e → u x = a + b*((x:ℝ)-s)) :
    ∑ x ∈ Ico s e, (u (x+1) - u x)^2/δ = (u e - u s)^2/(((e:ℝ)-s)*δ) := by
  have h1 : (0:ℝ) < (e:ℝ) - s := sub_pos.2 (by exact_mod_cast h)
  rw [sum_congr (g := fun _ => b^2/δ) rfl fun x hx => ?_, sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub h.le, hu e h.le le_rfl, hu s le_rfl h.le]
  · field_simp; ring
  · have := mem_Ico.1 hx
    rw [hu (x+1) (by omega) (by omega), hu x (by omega) (by omega)]
    push_cast; ring

/-- **The upper bound for the cost.** -/
theorem tot_le_frame (hδ : 0 < δ) {P : Finset ℕ} {u μ : ℕ → ℝ} (h : Frame W m P u μ) :
    tot (cst δ W) P 0 m ≤ ∑ x ∈ Ico 0 m, cellF δ u μ x := by
  refine chain_induct (P := fun q => tot (cst δ W) P 0 q ≤ ∑ x ∈ Ico 0 q, cellF δ u μ x)
    h.part.1 (by simp [tot]) (fun s e hs he _ hse hno ih => ?_) m h.part.2.1 (Nat.zero_le _)
  rw [tot_add _ _ (Nat.zero_le s) hse.le, ← sum_Ico_consecutive _ (Nat.zero_le s) hse.le,
    tot_bin hs he hno, stepOf_cst hδ hse]
  refine add_le_add ih ?_
  unfold cellF
  rw [sum_add_distrib, wid]
  have h1 := energy_lower hδ u hse
  rw [h.knot s hs, h.knot e he] at h1
  refine add_le_add h1 ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hse
  have h2 := moment_sum δ (μ s) s (n+1)
  rw [← add_assoc] at h2
  rw [sum_congr (g := fun x : ℕ => δ*((x+1/2)*δ - μ s)^2 + δ^3/12) rfl fun x hx => ?_, h2]
  · have h3 : 0 ≤ ((n+1:ℕ):ℝ)*δ*((s+((n+1:ℕ):ℝ)/2)*δ - μ s)^2 := by positivity
    push_cast at h3 ⊢
    have h4 : ((s:ℝ)+n+1-s) = n+1 := by ring
    rw [h4]; linarith
  · have hx' := mem_Ico.1 hx
    rw [h.const s x hx'.1 fun k hk hsk => hx'.2.trans_le (hno k hk hsk)]

/-- The midpoint of the bin of x. -/
def midp (δ : ℝ) (P : Finset ℕ) (x : ℕ) : ℝ := ((lo P x : ℝ) + hi P x)/2*δ

/-- **Equality for the interpolation and the midpoints.** -/
theorem frame_self (hδ : 0 < δ) {P : Finset ℕ} (h : Part P m) :
    Frame W m P (Itp δ W P) (midp δ P) ∧
      tot (cst δ W) P 0 m = ∑ x ∈ Ico 0 m, cellF δ (Itp δ W P) (midp δ P) x := by
  refine ⟨⟨h, fun k hk => Itp_knot δ W hk, fun x y hxy hno => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := same_bin hxy hno
    rw [midp, midp, h1, h2]
  refine chain_induct (P := fun q => tot (cst δ W) P 0 q =
      ∑ x ∈ Ico 0 q, cellF δ (Itp δ W P) (midp δ P) x)
    h.1 (by simp [tot]) (fun s e hs he _ hse hno ih => ?_) m h.2.1 (Nat.zero_le _)
  rw [tot_add _ _ (Nat.zero_le s) hse.le, ← sum_Ico_consecutive _ (Nat.zero_le s) hse.le,
    tot_bin hs he hno, stepOf_cst hδ hse, ih]
  congr 1
  unfold cellF
  have hb (x : ℕ) (hx : x ∈ Ico s e) : lo P x = s ∧ hi P x = e :=
    ⟨lo_eq hs (mem_Ico.1 hx).1 (mem_Ico.1 hx).2 hno, hi_eq he (mem_Ico.1 hx).1 (mem_Ico.1 hx).2 hno⟩
  have h1 : (0:ℝ) < (e:ℝ) - s := sub_pos.2 (by exact_mod_cast hse)
  rw [sum_add_distrib, wid]
  congr 1
  · rw [sum_congr (g := fun _ => δ*((W e - W s)/((e-s)*δ))^2) rfl fun x hx => ?_, sum_const,
      Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hse.le]
    · field_simp
    · have h3 : x < m := (mem_Ico.1 hx).2.trans_le (h.2.2 e he)
      rw [Itp_succ hδ h.2.1 h3, Slp, (hb x hx).1, (hb x hx).2, slp, wid]
      field_simp; ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hse
    have h2 := moment_sum δ (((s:ℝ)+(s+n+1:ℕ))/2*δ) s (n+1)
    rw [← add_assoc] at h2
    rw [sum_congr (g := fun x : ℕ => δ*((x+1/2)*δ - ((s:ℝ)+(s+n+1:ℕ))/2*δ)^2 + δ^3/12) rfl
      fun x hx => ?_, h2]
    · push_cast; ring
    · rw [midp, (hb x hx).1, (hb x hx).2]

/-- The cost of the two bins from l over x to r, with the values A and B at the ends. -/
def twoBins (δ : ℝ) (W : ℕ → ℝ) (l r : ℕ) (A B : ℝ) (x : ℕ) : ℝ :=
  (W x - A)^2/(((x:ℝ)-l)*δ) + (B - W x)^2/(((r:ℝ)-x)*δ)

/-- What a place needs. All knots of P in [l, r] are at most D cells from t, and q is one of them. -/
structure Place (δ Λ : ℝ) (P : Finset ℕ) (μ : ℕ → ℝ) (m l t r q D : ℕ) : Prop where
  low : l + D < t
  high : t + D < r
  end_le : r ≤ m
  mem : q ∈ P
  left : l < q
  right : q < r
  near : ∀ k ∈ P, l ≤ k → k ≤ r → t ≤ k + D ∧ k ≤ t + D
  widl : ∀ x, t ≤ x + D → x < t → |((x:ℝ)+1/2)*δ - μ l| ≤ Λ
  widr : ∀ x, t ≤ x → x < t + D → |((x:ℝ)+1/2)*δ - μ r| ≤ Λ

/-- The new partition. -/
def swapP (P : Finset ℕ) (l t r : ℕ) : Finset ℕ := insert t (P.filter fun k => ¬ (l ≤ k ∧ k ≤ r))
/-- The new curve. -/
def swapU (W u : ℕ → ℝ) (l t r x : ℕ) : ℝ :=
  if l ≤ x ∧ x ≤ r then (if x ≤ t then u l + (W t - u l)/((t:ℝ)-l)*((x:ℝ)-l)
    else W t + (u r - W t)/((r:ℝ)-t)*((x:ℝ)-t)) else u x
/-- The new centres. -/
def swapM (μ : ℕ → ℝ) (l t r x : ℕ) : ℝ :=
  if l ≤ x ∧ x ≤ r then (if x < t then μ l else μ r) else μ x

/-- **One replacement.** -/
theorem Frame.swap (hδ : 0 < δ) {Λ : ℝ} {P : Finset ℕ} {u μ : ℕ → ℝ} (h : Frame W m P u μ)
    {l t r q D : ℕ} (hp : Place δ Λ P μ m l t r q D) :
    Frame W m (swapP P l t r) (swapU W u l t r) (swapM μ l t r) ∧
      ∑ x ∈ Ico 0 m, cellF δ (swapU W u l t r) (swapM μ l t r) x +
        (twoBins δ W l r (u l) (u r) q - twoBins δ W l r (u l) (u r) t - 2*D*δ*Λ^2) ≤
      ∑ x ∈ Ico 0 m, cellF δ u μ x := by
  obtain ⟨hl, hr, hrm, hq, hlq, hqr, hnear, hwl, hwr⟩ := hp
  have hlt : l < t := by omega
  have htr : t < r := by omega
  have t1 : (0:ℝ) < (t:ℝ) - l := sub_pos.2 (by exact_mod_cast hlt)
  have t2 : (0:ℝ) < (r:ℝ) - t := sub_pos.2 (by exact_mod_cast htr)
  have ul : swapU W u l t r l = u l := by simp [swapU, hlt.le, (hlt.trans htr).le]
  have ut : swapU W u l t r t = W t := by simp [swapU, hlt.le, htr.le, t1.ne']
  have ur : swapU W u l t r r = u r := by
    simp only [swapU, (hlt.trans htr).le, le_refl, and_self, ite_true, not_le.2 htr, ite_false]
    field_simp; ring
  constructor
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine mem_insert_of_mem (mem_filter.2 ⟨h.part.1, fun h1 => ?_⟩)
      have := hnear 0 h.part.1 h1.1 h1.2; omega
    · refine mem_insert_of_mem (mem_filter.2 ⟨h.part.2.1, fun h1 => ?_⟩)
      have := hnear m h.part.2.1 h1.1 h1.2; omega
    · intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · omega
      · exact h.part.2.2 k (mem_filter.1 hk).1
    · intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · exact ut
      · obtain ⟨h1, h2⟩ := mem_filter.1 hk
        rw [swapU, ite_eq_right h2]; exact h.knot k h1
    · intro x y hxy hno
      have hnt : x < t → y < t := hno t (mem_insert_self _ _)
      have hout (k : ℕ) (hk : k ∈ P) (h1 : ¬ (l ≤ k ∧ k ≤ r)) : x < k → y < k :=
        hno k (mem_insert_of_mem (mem_filter.2 ⟨hk, h1⟩))
      unfold swapM
      by_cases hx : l ≤ x ∧ x ≤ r
      · rw [ite_eq_left hx]
        by_cases hy : l ≤ y ∧ y ≤ r
        · rw [ite_eq_left hy]
          by_cases h1 : x < t
          · rw [ite_eq_left h1, ite_eq_left (hnt h1)]
          · rw [ite_eq_right h1, ite_eq_right (by omega)]
        · rw [ite_eq_right hy, ite_eq_right (by omega)]
          exact h.const r y (by omega) fun k hk hk1 => hout k hk (by omega) (by omega)
      · rw [ite_eq_right hx]
        by_cases hy : l ≤ y ∧ y ≤ r
        · rw [ite_eq_left hy, ite_eq_left (by omega)]
          refine h.const x l (by omega) fun k hk hk1 => ?_
          by_contra h2
          have hkl : k ≠ l := by
            rintro rfl; have := hnear k hk le_rfl (by omega); omega
          have := hout k hk (by omega) hk1; omega
        · rw [ite_eq_right hy]
          rcases lt_or_ge x t with h1 | h1
          · have := hnt h1
            refine h.const x y hxy fun k hk hk1 => ?_
            by_cases h2 : l ≤ k ∧ k ≤ r
            · omega
            · exact hout k hk h2 hk1
          · refine h.const x y hxy fun k hk hk1 => hout k hk (by omega) hk1
  · have hc1 : l ≤ m := by omega
    have hc2 : l ≤ r := by omega
    rw [← sum_Ico_consecutive _ (Nat.zero_le l) hc1, ← sum_Ico_consecutive _ hc2 hrm,
      ← sum_Ico_consecutive (cellF δ u μ) (Nat.zero_le l) hc1,
      ← sum_Ico_consecutive (cellF δ u μ) hc2 hrm]
    have e1 : ∑ x ∈ Ico 0 l, cellF δ (swapU W u l t r) (swapM μ l t r) x =
        ∑ x ∈ Ico 0 l, cellF δ u μ x := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := (mem_Ico.1 hx).2
      have e3 : swapU W u l t r (x+1) = u (x+1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx') with h1 | h1
        · rw [show x+1 = l from h1, ul]
        · rw [swapU, ite_eq_right (by omega)]
      rw [cellF, cellF, e3, swapU, ite_eq_right (by omega), swapM, ite_eq_right (by omega)]
    have e2 : ∑ x ∈ Ico r m, cellF δ (swapU W u l t r) (swapM μ l t r) x =
        ∑ x ∈ Ico r m, cellF δ u μ x := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := (mem_Ico.1 hx).1
      have e3 : swapU W u l t r x = u x := by
        rcases eq_or_lt_of_le hx' with h1 | h1
        · rw [← h1, ur]
        · rw [swapU, ite_eq_right (by omega)]
      have e4 : swapM μ l t r x = μ x := by
        rcases eq_or_lt_of_le hx' with h1 | h1
        · rw [← h1, swapM, ite_eq_left ⟨hc2, le_rfl⟩, ite_eq_right (by omega)]
        · rw [swapM, ite_eq_right (by omega)]
      rw [cellF, cellF, e3, swapU, ite_eq_right (by omega), e4]
    rw [e1, e2]
    -- the energy
    have a1 : ∑ x ∈ Ico l r, (swapU W u l t r (x+1) - swapU W u l t r x)^2/δ =
        twoBins δ W l r (u l) (u r) t := by
      rw [← sum_Ico_consecutive _ hlt.le htr.le,
        energy_line hδ hlt (u l) ((W t - u l)/((t:ℝ)-l)) fun x h1 h2 => by
          rw [swapU, ite_eq_left ⟨h1, by omega⟩, ite_eq_left h2],
        energy_line hδ htr (W t) ((u r - W t)/((r:ℝ)-t)) fun x h1 h2 => by
          rcases eq_or_lt_of_le h1 with h3 | h3
          · rw [← h3, ut]; ring
          · rw [swapU, ite_eq_left ⟨by omega, h2⟩, ite_eq_right (by omega)], ul, ut, ur]
      rfl
    have a2 : twoBins δ W l r (u l) (u r) q ≤ ∑ x ∈ Ico l r, (u (x+1) - u x)^2/δ := by
      rw [← sum_Ico_consecutive _ hlq.le hqr.le, twoBins, ← h.knot q hq]
      exact add_le_add (energy_lower hδ u hlq) (energy_lower hδ u hqr)
    -- the moments
    have a3 : ∑ x ∈ Ico l r, (δ*((x+1/2)*δ - swapM μ l t r x)^2 + δ^3/12) ≤
        ∑ x ∈ Ico l r, (δ*((x+1/2)*δ - μ x)^2 + δ^3/12) + 2*D*δ*Λ^2 := by
      have b1 : ∑ x ∈ Ico l r, (if t ≤ x + D ∧ x < t + D then δ*Λ^2 else 0) = 2*D*δ*Λ^2 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have : (Ico l r).filter (fun x => t ≤ x + D ∧ x < t + D) = Ico (t-D) (t+D) := by
          ext x; simp only [mem_filter, mem_Ico]; omega
        rw [this, Nat.card_Ico, show t+D-(t-D) = 2*D by omega]
        push_cast; ring
      rw [← b1, ← sum_add_distrib]
      refine sum_le_sum fun x hx => ?_
      have hx' := mem_Ico.1 hx
      have p1 : 0 ≤ δ*((x+1/2)*δ - μ x)^2 := by positivity
      by_cases h1 : x < t
      · rw [swapM, ite_eq_left ⟨hx'.1, hx'.2.le⟩, ite_eq_left h1]
        split_ifs with h2
        · have h3 := sq_le_sq' (neg_le_of_abs_le (hwl x h2.1 h1)) (le_of_abs_le (hwl x h2.1 h1))
          have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
          linarith
        · rw [← h.const l x hx'.1 fun k hk hk1 => ?_, add_zero]
          by_contra h3
          have := hnear k hk hk1.le (by omega); omega
      · rw [swapM, ite_eq_left ⟨hx'.1, hx'.2.le⟩, ite_eq_right h1]
        split_ifs with h2
        · have h3 := sq_le_sq' (neg_le_of_abs_le (hwr x (by omega) h2.2))
            (le_of_abs_le (hwr x (by omega) h2.2))
          have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
          linarith
        · rw [← h.const x r hx'.2.le fun k hk hk1 => ?_, add_zero]
          by_contra h3
          have := hnear k hk (by omega) (by omega); omega
    unfold cellF
    simp only [sum_add_distrib (s := Ico l r) (f := fun x => (_:ℝ)^2/δ)]
    linarith

end OracleCount.MenuSharp

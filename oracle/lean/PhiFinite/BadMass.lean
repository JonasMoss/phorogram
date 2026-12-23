module

public import PhiFinite.BadCount

/-! # The mass of the knots that are not good

Stage 8, part C, in `oracle/notes/phi-law-finite.md`, 9.3, for one path. The mass of a knot is
λ = δ(j-i). The knots that are not good have small mass, or a small kink and bins that are not very
short. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ ρ₁ ρ₅ σ B Y a c d t : ℝ} {b g : ℕ → ℝ} {i p j M : ℕ} {P : Finset ℕ}

/-! ### Sums over knots and sums over bins -/

open scoped Classical in
theorem kinkSum_ifs_aux (hδ : 0 < δ) (g : ℕ → ℝ) (P : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop) :
    kinkSum δ g P Q = knotSum P fun i p j => if Q i p j then |kink δ g i p j| else 0 := by
  unfold kinkSum knotSum
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun x _ => and_assoc.symm) fun x _ => ?_
  rw [kink_abs hδ]

/-- The sum of |κ| as a sum over the knots. -/
theorem kinkSum_ifs (hδ : 0 < δ) (g : ℕ → ℝ) (P : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop)
    [∀ i p j, Decidable (Q i p j)] :
    kinkSum δ g P Q = knotSum P fun i p j => if Q i p j then |kink δ g i p j| else 0 :=
  (kinkSum_ifs_aux hδ g P Q).trans (knotSum_eq fun i p j _ _ => by split_ifs <;> rfl)

open scoped Classical in
theorem knotSum_left {f : ℕ → ℕ → ℝ} {R : ℕ → ℕ → Prop} (hf : ∀ i j, Next P i j → 0 ≤ f i j)
    (hR : ∀ i j, R i j) : knotSum P (fun i p _ => f i p) ≤
      ∑ x ∈ (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ R x.1 x.2, f x.1 x.2 := by
  refine le_trans (le_of_eq ?_) (triple_left (Q := fun i p _ => R i p) hf fun _ _ _ h => h)
  unfold knotSum
  exact Finset.sum_congr (Finset.filter_congr fun x _ => by simp [hR]) fun _ _ => rfl

open scoped Classical in
theorem knotSum_right {f : ℕ → ℕ → ℝ} {R : ℕ → ℕ → Prop} (hf : ∀ i j, Next P i j → 0 ≤ f i j)
    (hR : ∀ i j, R i j) : knotSum P (fun _ p j => f p j) ≤
      ∑ x ∈ (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ R x.1 x.2, f x.1 x.2 := by
  refine le_trans (le_of_eq ?_) (triple_right (Q := fun _ p j => R p j) hf fun _ _ _ h => h)
  unfold knotSum
  exact Finset.sum_congr (Finset.filter_congr fun x _ => by simp [hR]) fun _ _ => rfl

/-! ### Long or steep bins -/

/-- One knot. s, s' are the slopes and n, n' the lengths of its bins. -/
theorem mass_core {s s' n n' : ℝ} (hY : 0 < Y) (hn : 0 < n) (hn' : 0 < n')
    (hκ : |s' - s| ≤ 3/2 * (n + n')) (h : Y < n + n' ∨ Y < |s| ∨ Y < |s'|) :
    n + n' ≤ 432/Y^2 * ((s^2*n + n^3/12) + (s'^2*n' + n'^3/12)) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have p1 : 0 ≤ s^2*n := by positivity
  have p2 : 0 ≤ s'^2*n' := by positivity
  rcases le_or_gt (n + n') (Y/3) with hl | hl
  · have h1 := abs_sub_abs_le_abs_sub s' s
    have h2 := abs_sub_abs_le_abs_sub s s'
    rw [abs_sub_comm] at h2
    have h3 : Y/2 ≤ |s| ∧ Y/2 ≤ |s'| := by
      rcases h with h | h | h
      · linarith
      · constructor <;> linarith
      · constructor <;> linarith
    have h4 : (Y/2)^2 ≤ s^2 := by rw [← sq_abs s]; gcongr; exact h3.1
    have h5 : (Y/2)^2 ≤ s'^2 := by rw [← sq_abs s']; gcongr; exact h3.2
    have h6 := mul_le_mul_of_nonneg_right h4 hn.le
    have h7 := mul_le_mul_of_nonneg_right h5 hn'.le
    have p3 : 0 ≤ n^3 := by positivity
    have p4 : 0 ≤ n'^3 := by positivity
    have p5 : 0 ≤ Y^2 * (n+n') := by positivity
    linarith
  · have h1 : Y^2 ≤ (3*(n+n'))^2 := by gcongr; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ n+n' by positivity)
    have h3 : 0 ≤ (n+n')*(n-n')^2 := by positivity
    linarith

open scoped Classical in
/-- The mass of the knots with a long bin or a steep bin. -/
theorem mass_steep (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hY : 0 < Y) (hb : Site b)
    (g : ℕ → ℝ) (M : ℕ) :
    knotSum (pts (finCost δ e b g) M) (fun i p j => if Y < δ * ((j:ℝ) - i) ∨
        Y * √δ < |MeshExcess.slope g i p| ∨ Y * √δ < |MeshExcess.slope g p j|
          then δ * ((j:ℝ) - i) else 0) ≤ 864 / Y^2 * opt (finCost δ e b g) M := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hc (i j : ℕ) (h : i < j) : 0 ≤ finCost δ e b g i j := finCost_nonneg hδ he (hb.1 j) g h
  have hs {i j : ℕ} (h : Y * √δ < |MeshExcess.slope g i j|) :
      Y < |MeshExcess.slope g i j / √δ| := by
    rwa [abs_div, abs_of_pos hr, lt_div_iff₀ hr]
  set c := finCost δ e b g with hcd
  have h0 (i j : ℕ) (h : Next (pts c M) i j) : 0 ≤ c i j := hc i j h.2.2.1
  have h1 : knotSum (pts c M) (fun i p j => if Y < δ * ((j:ℝ) - i) ∨
        Y * √δ < |MeshExcess.slope g i p| ∨ Y * √δ < |MeshExcess.slope g p j|
          then δ * ((j:ℝ) - i) else 0) ≤
      knotSum (pts c M) fun i p j => 432/Y^2 * (c i p + c p j) := by
    refine knotSum_le fun i p j h1 h2 => ?_
    split_ifs with h3
    · have hn : 0 < δ * ((p:ℝ) - i) := mul_pos hδ (len_pos h1.2.2.1)
      have hn' : 0 < δ * ((j:ℝ) - p) := mul_pos hδ (len_pos h2.2.2.1)
      have h4 := mass_core hY hn hn' (kink_real hδ he he1 hb g h1 h2) (by
        rcases h3 with h3 | h3 | h3
        · exact .inl (by linarith)
        · exact .inr (.inl (hs h3))
        · exact .inr (.inr (hs h3)))
      calc δ * ((j:ℝ) - i) = δ * ((p:ℝ) - i) + δ * ((j:ℝ) - p) := by ring
        _ ≤ _ := h4
        _ ≤ _ := by
          gcongr
          · exact fin_slope hδ he hb g h1.2.2.1
          · exact fin_slope hδ he hb g h2.2.2.1
    · have := h0 _ _ h1
      have := h0 _ _ h2
      positivity
  rw [knotSum_mul, knotSum_add] at h1
  have h2 := (knotSum_left h0 fun _ _ => trivial).trans (pair_opt hc (fun _ _ => True) M)
  have h3 := (knotSum_right h0 fun _ _ => trivial).trans (pair_opt hc (fun _ _ => True) M)
  calc _ ≤ 432/Y^2 * (opt c M + opt c M) := h1.trans (by gcongr)
    _ = _ := by ring

/-! ### Two short bins -/

open scoped Classical in
theorem mass_short (hδ : 0 < δ) (P : Finset ℕ) :
    knotSum P (fun i p j => if δ * ((p:ℝ) - i) < ρ ∧ δ * ((j:ℝ) - p) < ρ
      then δ * ((j:ℝ) - i) else 0) ≤ 2 * shortLen δ ρ P := by
  let f (i j : ℕ) : ℝ := if δ * ((j:ℝ) - i) < ρ then δ * ((j:ℝ) - i) else 0
  have hf (i j : ℕ) (h : Next P i j) : 0 ≤ f i j := by
    have : 0 < δ * ((j:ℝ) - i) := mul_pos hδ (len_pos h.2.2.1)
    dsimp only [f]; split_ifs
    · exact this.le
    · exact le_rfl
  have h1 {R : ℕ → ℕ → Prop} (hR : ∀ i j, R i j) :
      (∑ x ∈ (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ R x.1 x.2, f x.1 x.2) =
        shortLen δ ρ P := by
    unfold shortLen
    rw [← Finset.sum_filter, Finset.filter_filter]
    exact Finset.sum_congr (Finset.filter_congr fun x _ => by simp [hR]) fun _ _ => rfl
  have h2 :=
    (knotSum_left (R := fun _ _ => True) hf fun _ _ => trivial).trans (h1 fun _ _ => trivial).le
  have h3 :=
    (knotSum_right (R := fun _ _ => True) hf fun _ _ => trivial).trans (h1 fun _ _ => trivial).le
  have h4 : knotSum P (fun i p j => if δ * ((p:ℝ) - i) < ρ ∧ δ * ((j:ℝ) - p) < ρ
      then δ * ((j:ℝ) - i) else 0) ≤ knotSum P fun i p j => f i p + f p j := by
    refine knotSum_le fun i p j k1 k2 => ?_
    split_ifs with k3
    · dsimp only [f]; rw [ite_eq_left k3.1, ite_eq_left k3.2]; linarith
    · exact add_nonneg (hf _ _ k1) (hf _ _ k2)
  rw [knotSum_add] at h4
  linarith

/-! ### A very short bin next to a bin of length at least ρ₅ -/

open scoped Classical in
/-- The knots with a very short bin on the left. The bin behind it is longer than ρ₅ by Lemma 1, so
it is an isolated cluster of two knots, or it begins at 0. -/
theorem mass_pair_left (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hY : 0 < Y) (hb : Site b)
    (g : ℕ → ℝ) (M : ℕ) (h1 : B * √δ ≤ ρ₅) (h2 : B * √δ ≤ d) (hB : B = √e/(2*ρ₅)) (hd : 0 < d) :
    knotSum (pts (finCost δ e b g) M) (fun i p j => if δ * ((j:ℝ) - i) ≤ Y ∧
        δ * ((p:ℝ) - i) < B * √δ ∧ ρ₅ ≤ δ * ((j:ℝ) - p) then δ * ((j:ℝ) - i) else 0) ≤
      Y * (1 + pairCount δ ρ₅ d (pts (finCost δ e b g) M)) := by
  set c := finCost δ e b g with hcd
  let Q (i p j : ℕ) : Prop := δ * ((j:ℝ) - i) ≤ Y ∧ δ * ((p:ℝ) - i) < B * √δ ∧
    ρ₅ ≤ δ * ((j:ℝ) - p)
  let A := (pts c M).filter fun p => ∃ i j, Next (pts c M) i p ∧ Next (pts c M) p j ∧ Q i p j
  have hA (p : ℕ) (hp : p ∈ A) : ∃ i j, Next (pts c M) i p ∧ Next (pts c M) p j ∧ Q i p j :=
    (Finset.mem_filter.1 hp).2
  have h3 : knotSum (pts c M) (fun i p j => if Q i p j then δ * ((j:ℝ) - i) else 0) ≤
      ∑ _p ∈ A, Y := by
    refine knotSum_points (fun _ _ => hY.le) fun i p j k1 k2 => ?_
    split_ifs with k3
    · exact .inr ⟨Finset.mem_filter.2 ⟨k1.2.1, i, j, k1, k2, k3⟩, k3.1⟩
    · exact .inl le_rfl
  obtain ⟨B', D, hBA, hDA, k1, k2, -, k4⟩ := left_split (c := c) (M := M) (A := A) (δ := δ)
    (ρ := ρ₅) (d := d) fun p hp => by
      obtain ⟨i, j, k1, k2, k3⟩ := hA p hp
      exact ⟨i, j, k1, k2, k3.2.1.trans_le h1, k3.2.2⟩
  have hD : D = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨i, j, l1, l2, l3⟩ := hA p (hDA hp)
    obtain ⟨x, hx, l4, l5⟩ := k4 p hp
    have l6 : x < p := by
      have := (mul_pos_iff_of_pos_left hδ).1 (hd.trans_le l4)
      exact_mod_cast sub_pos.1 this
    have l7 : x ≤ i := (l1.2.2.2 x hx).resolve_right (by omega)
    rcases l7.eq_or_lt with rfl | l8
    · linarith [l3.2.1]
    · obtain ⟨h, hh, l9⟩ := exists_left l1.1 hx l8
      have m1 := l5 h i l9 hh l1.2.2.1.le
      have m2 := bin_ge_right hδ he he1 hb g l9 l1 m1.le
      rw [← hB] at m2
      linarith [l3.2.1]
  rw [hD, Finset.card_empty] at k1
  have k5 : (A.card:ℝ) ≤ 1 + pairCount δ ρ₅ d (pts c M) := by exact_mod_cast k1.trans (by omega)
  refine h3.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  gcongr

open scoped Classical in
/-- The mirror image. -/
theorem mass_pair_right (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hY : 0 < Y) (hb : Site b)
    (g : ℕ → ℝ) (M : ℕ) (h1 : B * √δ ≤ ρ₅) (h2 : B * √δ ≤ d) (hB : B = √e/(2*ρ₅)) (hd : 0 < d) :
    knotSum (pts (finCost δ e b g) M) (fun i p j => if δ * ((j:ℝ) - i) ≤ Y ∧
        δ * ((j:ℝ) - p) < B * √δ ∧ ρ₅ ≤ δ * ((p:ℝ) - i) then δ * ((j:ℝ) - i) else 0) ≤
      Y * (1 + pairCount δ ρ₅ d (pts (finCost δ e b g) M)) := by
  set c := finCost δ e b g with hcd
  let Q (i p j : ℕ) : Prop := δ * ((j:ℝ) - i) ≤ Y ∧ δ * ((j:ℝ) - p) < B * √δ ∧
    ρ₅ ≤ δ * ((p:ℝ) - i)
  let A := (pts c M).filter fun p => ∃ i j, Next (pts c M) i p ∧ Next (pts c M) p j ∧ Q i p j
  have hA (p : ℕ) (hp : p ∈ A) : ∃ i j, Next (pts c M) i p ∧ Next (pts c M) p j ∧ Q i p j :=
    (Finset.mem_filter.1 hp).2
  have h3 : knotSum (pts c M) (fun i p j => if Q i p j then δ * ((j:ℝ) - i) else 0) ≤
      ∑ _p ∈ A, Y := by
    refine knotSum_points (fun _ _ => hY.le) fun i p j k1 k2 => ?_
    split_ifs with k3
    · exact .inr ⟨Finset.mem_filter.2 ⟨k1.2.1, i, j, k1, k2, k3⟩, k3.1⟩
    · exact .inl le_rfl
  obtain ⟨B', D, hBA, hDA, k1, k2, -, k4⟩ := right_split (c := c) (M := M) (A := A) (δ := δ)
    (ρ := ρ₅) (d := d) fun p hp => by
      obtain ⟨i, j, k1, k2, k3⟩ := hA p hp
      exact ⟨i, j, k1, k2, k3.2.1.trans_le h1, k3.2.2⟩
  have hD : D = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨i, j, l1, l2, l3⟩ := hA p (hDA hp)
    obtain ⟨x, hx, l4, l5⟩ := k4 p hp
    have l6 : p < x := by
      have := (mul_pos_iff_of_pos_left hδ).1 (hd.trans_le l4)
      exact_mod_cast sub_pos.1 this
    have l7 : j ≤ x := (l2.2.2.2 x hx).resolve_left (by omega)
    rcases l7.eq_or_lt with rfl | l8
    · linarith [l3.2.1]
    · obtain ⟨h, hh, l9⟩ := exists_right l2.2.1 hx l8
      have m1 := l5 j h l9 l2.2.2.1.le hh
      have m2 := bin_ge_left hδ he he1 hb g l2 l9 m1.le
      rw [← hB] at m2
      linarith [l3.2.1]
  rw [hD, Finset.card_empty] at k1
  have k5 : (A.card:ℝ) ≤ 1 + pairCount δ ρ₅ d (pts c M) := by exact_mod_cast k1.trans (by omega)
  refine h3.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  gcongr

/-! ### One knot -/

/-- A knot with a small kink, with bins that are not very short, and with λ ≥ ρ₁. -/
theorem move_small (hδ : 0 < δ) (hB : 0 < B) (hBt : 2/B ≤ t) (hρ₁ : 0 < ρ₁) (ht : 0 < t)
    (h1 : B * √δ ≤ δ * ((p:ℝ) - i)) (h2 : B * √δ ≤ δ * ((j:ℝ) - p)) (h3 : ρ₁ ≤ δ * ((j:ℝ) - i))
    (h4 : |kink δ g i p j| ≤ t) :
    moveMain δ g i p j ≤ √δ * (2*t/ρ₁ * (δ * ((j:ℝ) - i) * (1 + g (p-1)^4))) := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hr2 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have hBr : 0 < B * √δ := by positivity
  unfold moveMain
  set G := g (p-1)
  have g1 : |G| ≤ 1 + G^4 := by
    have := sq_abs G
    nlinarith [sq_nonneg (|G| - 1), sq_nonneg (G^2 - 1)]
  have g2 : G^2 ≤ 1 + G^4 := by nlinarith [sq_nonneg (G^2 - 1)]
  have e1 : 1 / (δ * ((p:ℝ) - i)) ≤ 1 / (B * √δ) := one_div_le_one_div_of_le hBr h1
  have e2 : 1 / (δ * ((j:ℝ) - p)) ≤ 1 / (B * √δ) := one_div_le_one_div_of_le hBr h2
  have e3 : 1 ≤ δ * ((j:ℝ) - i) / ρ₁ := by rwa [le_div_iff₀ hρ₁, one_mul]
  have e4 : δ * (1 / (B * √δ) + 1 / (B * √δ)) = √δ * (2/B) := by
    rw [← hr2]; field_simp; norm_num
  calc _ ≤ √δ * t * (1 + G^4) + δ * (1 + G^4) * (1 / (B * √δ) + 1 / (B * √δ)) := by
          gcongr
          have := hBr.trans_le h1
          have := hBr.trans_le h2
          positivity
    _ = √δ * ((t + 2/B) * (1 + G^4)) := by linear_combination (1 + G^4) * e4
    _ ≤ √δ * ((t + t) * (1 + G^4)) := by gcongr
    _ = √δ * (2*t * (1 + G^4)) * 1 := by ring
    _ ≤ √δ * (2*t * (1 + G^4)) * (δ * ((j:ℝ) - i) / ρ₁) := by gcongr
    _ = _ := by ring

open scoped Classical in
/-- All cases for a knot that is not good. a and c are from `move_mass`. -/
theorem bad_point (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hb : Site b)
    (h1 : Next (pts (finCost δ e b g) M) i p) (h2 : Next (pts (finCost δ e b g) M) p j)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hB : 0 < B) (hBt : 2/B ≤ t) (hρ₁ : 0 < ρ₁) (hρ₅ : ρ₅ ≤ ρ₁)
    (ht : 0 < t) (hBρ : B * √δ ≤ ρ₅) (hY : 0 < Y)
    (hm : moveMain δ g i p j ≤ √δ * (a * (δ * ((j:ℝ) - i)) +
      c * (δ * ((j:ℝ) - i) * (1 + g (p-1)^4))))
    (hg : ¬ GoodKnot δ ρ t (3/2*Y) Y g i p j) :
    moveMain δ g i p j ≤ √δ * ((c + 2*t/ρ₁) * (δ * ((j:ℝ) - i) * (1 + g (p-1)^4)) + a * (
      (if Y < δ * ((j:ℝ) - i) ∨ Y * √δ < |MeshExcess.slope g i p| ∨
        Y * √δ < |MeshExcess.slope g p j| then δ * ((j:ℝ) - i) else 0) +
      (if δ * ((p:ℝ) - i) < ρ₁ ∧ δ * ((j:ℝ) - p) < ρ₁ then δ * ((j:ℝ) - i) else 0) +
      Y/t * (if δ * ((p:ℝ) - i) < ρ ∨ δ * ((j:ℝ) - p) < ρ then |kink δ g i p j| else 0) +
      (if δ * ((j:ℝ) - i) ≤ Y ∧ δ * ((p:ℝ) - i) < B * √δ ∧ ρ₅ ≤ δ * ((j:ℝ) - p)
        then δ * ((j:ℝ) - i) else 0) +
      (if δ * ((j:ℝ) - i) ≤ Y ∧ δ * ((j:ℝ) - p) < B * √δ ∧ ρ₅ ≤ δ * ((p:ℝ) - i)
        then δ * ((j:ℝ) - i) else 0))) := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hn : 0 < δ * ((p:ℝ) - i) := mul_pos hδ (len_pos h1.2.2.1)
  have hn' : 0 < δ * ((j:ℝ) - p) := mul_pos hδ (len_pos h2.2.2.1)
  have hκ := kink_len hδ he he1 hb h1 h2
  obtain ⟨l, hl⟩ : ∃ l, l = δ * ((j:ℝ) - i) := ⟨_, rfl⟩
  have hl' : l = δ * ((p:ℝ) - i) + δ * ((j:ℝ) - p) := by rw [hl]; ring
  rw [← hl] at hm hκ ⊢
  have hl0 : 0 < l := by linarith
  obtain ⟨H, hH⟩ : ∃ H, H = l * (1 + g (p-1)^4) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  rw [← hH] at hm ⊢
  have ite0 (R : Prop) [Decidable R] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ if R then x else 0 := by
    split_ifs <;> simp [hx]
  have n1 := ite0 (Y < l ∨ Y * √δ < |MeshExcess.slope g i p| ∨
    Y * √δ < |MeshExcess.slope g p j|) hl0.le
  have n2 := ite0 (δ * ((p:ℝ) - i) < ρ₁ ∧ δ * ((j:ℝ) - p) < ρ₁) hl0.le
  have n3 := mul_nonneg (div_pos hY ht).le
    (ite0 (δ * ((p:ℝ) - i) < ρ ∨ δ * ((j:ℝ) - p) < ρ) (abs_nonneg (kink δ g i p j)))
  have n4 := ite0 (l ≤ Y ∧ δ * ((p:ℝ) - i) < B * √δ ∧ ρ₅ ≤ δ * ((j:ℝ) - p)) hl0.le
  have n5 := ite0 (l ≤ Y ∧ δ * ((j:ℝ) - p) < B * √δ ∧ ρ₅ ≤ δ * ((p:ℝ) - i)) hl0.le
  have ht0 : 0 ≤ 2*t/ρ₁ := by positivity
  -- small mass
  have mass {x : ℝ} (hx : l ≤ x) : moveMain δ g i p j ≤ √δ * ((c + 2*t/ρ₁) * H + a * x) := by
    refine hm.trans ?_
    have k1 : a * l ≤ a * x := by gcongr
    have k2 : 0 ≤ 2*t/ρ₁ * H := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  by_cases c1 : Y < l ∨ Y * √δ < |MeshExcess.slope g i p| ∨ Y * √δ < |MeshExcess.slope g p j|
  · rw [ite_eq_left c1] at n1 ⊢
    exact mass (by linarith)
  by_cases c2 : δ * ((p:ℝ) - i) < ρ₁ ∧ δ * ((j:ℝ) - p) < ρ₁
  · rw [ite_eq_left c2] at n2 ⊢
    exact mass (by linarith)
  by_cases c4 : l ≤ Y ∧ δ * ((p:ℝ) - i) < B * √δ ∧ ρ₅ ≤ δ * ((j:ℝ) - p)
  · rw [ite_eq_left c4] at n4 ⊢
    exact mass (by linarith)
  by_cases c5 : l ≤ Y ∧ δ * ((j:ℝ) - p) < B * √δ ∧ ρ₅ ≤ δ * ((p:ℝ) - i)
  · rw [ite_eq_left c5] at n5 ⊢
    exact mass (by linarith)
  have c1' := c1
  simp only [not_or, not_lt] at c1'
  obtain ⟨d1, d2, d3⟩ := c1'
  rcases le_or_gt t |kink δ g i p j| with c6 | c6
  · have c3 : δ * ((p:ℝ) - i) < ρ ∨ δ * ((j:ℝ) - p) < ρ := by
      by_contra h
      rw [not_or, not_lt, not_lt] at h
      exact hg ⟨h.1, h.2, hl ▸ d1, d2, d3, c6, hκ.trans (by gcongr)⟩
    rw [ite_eq_left c3] at n3 ⊢
    have h3 : l ≤ Y/t * |kink δ g i p j| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      gcongr
    exact mass (by linarith)
  · -- a small kink
    have c7 : ρ₁ ≤ l ∧ B * √δ ≤ δ * ((p:ℝ) - i) ∧ B * √δ ≤ δ * ((j:ℝ) - p) := by
      rcases not_and_or.1 c2 with h | h <;> rw [not_lt] at h
      · have h3 : B * √δ ≤ δ * ((p:ℝ) - i) := by linarith
        exact ⟨by linarith, h3, not_lt.1 fun h4 => c5 ⟨d1, h4, by linarith⟩⟩
      · have h3 : B * √δ ≤ δ * ((j:ℝ) - p) := by linarith
        exact ⟨by linarith, not_lt.1 fun h4 => c4 ⟨d1, h4, by linarith⟩, h3⟩
    have h3 := move_small (g := g) hδ hB hBt hρ₁ ht c7.2.1 c7.2.2 (hl ▸ c7.1) c6.le
    rw [← hl, ← hH] at h3
    refine h3.trans ?_
    have k1 : 0 ≤ c * H := by positivity
    gcongr
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ha (by linarith)))
    linarith

end OracleCount.PhiFinite

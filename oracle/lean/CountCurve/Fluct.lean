import BinNumber.Cuts
import Mathlib.Tactic

/-! # The gap of a histogram with bins of width at least w

The bins are cut by a fixed grid of m cells of width between w and 2w. On each piece the
fluctuation is at most its bound M j for the cell. A short piece belongs to a bin that is at least
w wide, so the height of that bin minus f is controlled by the loss near the cell. -/

open Set
noncomputable section
namespace OracleCount.CountCurve
open BinNumber

variable {k m : ℕ} {w h : ℝ} {c : Fin (k+1) → ℝ}

/-- Clamp x to the bin [a,b]. -/
def clamp (a b x : ℝ) : ℝ := max a (min b x)

theorem clamp_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem clamp_mono (a b : ℝ) : Monotone (clamp a b) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem clamp_right {a b x : ℝ} (hab : a ≤ b) (h : b ≤ x) : clamp a b x = b := by
  simp [clamp, min_eq_left h, hab]

theorem clamp_left {a b x : ℝ} (h : x ≤ a) : clamp a b x = a := by
  simp [clamp, (min_le_right b x).trans h]

theorem clamp_of_mem {a b x : ℝ} (h : x ∈ Icc a b) : clamp a b x = x := by
  simp [clamp, h.1, h.2]

theorem sum_steps (g : Fin (k+1) → ℝ) :
    ∑ i : Fin k, (g i.succ - g i.castSucc) = g (Fin.last k) - g 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ g
  have h2 := Fin.sum_univ_castSucc g
  linarith

/-- The pieces of [a,b] in the bins add up. -/
theorem sum_clamp (hc : BinNumber.Cuts c) (G : ℝ → ℝ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) :
    ∑ i : Fin k, (G (clamp (c i.castSucc) (c i.succ) b) -
      G (clamp (c i.castSucc) (c i.succ) a)) = G b - G a := by
  have key : ∀ x (i : Fin k), G (clamp (c i.castSucc) (c i.succ) x) =
      G (min x (c i.succ)) - G (min x (c i.castSucc)) + G (c i.castSucc) := by
    intro x i
    have h := (hc.lt i).le
    rcases le_total x (c i.castSucc) with h1 | h1
    · rw [clamp_left h1, min_eq_left h1, min_eq_left (h1.trans h)]; ring
    rcases le_total x (c i.succ) with h2 | h2
    · rw [clamp_of_mem ⟨h1,h2⟩, min_eq_left h2, min_eq_right h1]; ring
    · rw [clamp_right h h2, min_eq_right h2, min_eq_right h1]; ring
  have e : ∀ x ∈ Icc (0:ℝ) 1, ∑ i : Fin k, (G (min x (c i.succ)) - G (min x (c i.castSucc))) =
      G x - G 0 := fun x hx => by
    rw [sum_steps fun j => G (min x (c j)), hc.last, hc.first, min_eq_left hx.2, min_eq_right hx.1]
  calc _ = ∑ i : Fin k, (G (min b (c i.succ)) - G (min b (c i.castSucc))) -
        ∑ i : Fin k, (G (min a (c i.succ)) - G (min a (c i.castSucc))) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [key, key]; ring
    _ = _ := by rw [e b hb, e a ha]; ring

private theorem grid_mem (hh : 0 < h) (hm : m * h = 1) {j : ℕ} (hj : j ≤ m) :
    (j:ℝ) * h ∈ Icc (0:ℝ) 1 := by
  refine ⟨by positivity, hm ▸ ?_⟩
  gcongr

/-- The enlarged cell. -/
private def lo (h : ℝ) (j : ℕ) := max 0 (((j:ℝ)-1)*h)
private def hi (h : ℝ) (j : ℕ) := min 1 (((j:ℝ)+2)*h)

private theorem overlap {U : ℝ → ℝ} (hU : Monotone U) (hh : 0 < h) (hm : m * h = 1) :
    ∑ j ∈ Finset.range m, (U (hi h j) - U (lo h j)) ≤ 3 * (U 1 - U 0) := by
  let V := fun x : ℝ => U (max 0 (min 1 x))
  have hV0 : ∀ x, U 0 ≤ V x := fun x => hU (le_max_left _ _)
  have hV1 : ∀ x, V x ≤ U 1 := fun x => hU (max_le zero_le_one (min_le_left _ _))
  have e : ∀ j ∈ Finset.range m, U (hi h j) - U (lo h j) =
      V (((j:ℝ)+2)*h) - V (((j:ℝ)-1)*h) := by
    intro j hj
    have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    have h1 : ((j:ℝ)-1)*h ≤ 1 := by nlinarith
    simp only [V, hi, lo, min_eq_right h1]
    rw [max_eq_right (le_min zero_le_one (by positivity : (0:ℝ) ≤ ((j:ℝ)+2)*h))]
  rw [Finset.sum_congr rfl e]
  have tel : ∀ s : ℝ, ∑ j ∈ Finset.range m, (V (((j:ℝ)+s+1)*h) - V (((j:ℝ)+s)*h)) ≤ U 1 - U 0 := by
    intro s
    have := Finset.sum_range_sub (fun j : ℕ => V (((j:ℝ)+s)*h)) m
    refine le_trans (le_of_eq ?_) (sub_le_sub (hV1 (((m:ℝ)+s)*h)) (hV0 (((0:ℕ)+s)*h)))
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [show (j:ℝ)+1+s = j+s+1 by ring]
  calc _ = ∑ j ∈ Finset.range m, (V (((j:ℝ)+(-1)+1)*h) - V (((j:ℝ)+(-1))*h)) +
        ∑ j ∈ Finset.range m, (V (((j:ℝ)+0+1)*h) - V (((j:ℝ)+0)*h)) +
        ∑ j ∈ Finset.range m, (V (((j:ℝ)+1+1)*h) - V (((j:ℝ)+1)*h)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (j:ℝ)+(-1)+1 = j+0 by ring, show (j:ℝ)+0+1 = j+1 by ring,
          show (j:ℝ)+1+1 = j+2 by ring, show (j:ℝ)+(-1) = j-1 by ring]
        ring
    _ ≤ _ := by linarith [tel (-1), tel 0, tel 1]

/-- The local comparison of a height with f, in terms of a primitive U of the squared error. -/
structure LocalLoss (c : Fin (k+1) → ℝ) (g : Fin k → ℝ) (f U : ℝ → ℝ) (L : ℝ) : Prop where
  mono : Monotone U
  bound : ∀ (i : Fin k) (a b y r : ℝ), c i.castSucc ≤ a → a ≤ b → b ≤ c i.succ → 0 ≤ r →
    y ∈ Icc (0:ℝ) 1 → (∀ x ∈ Icc a b, |x - y| ≤ r) →
    (b-a) * (g i - f y)^2 ≤ 2*(U b - U a) + 2*(b-a)*(L*r)^2

/-- **The gap inequality**, for any heights g on bins of width at least w. The reference
Σ f (j h) (G ((j+1) h) - G (j h)) does not depend on the bins. -/
theorem gap_sq (hw : 0 < w) (hwh : w ≤ h) (hh2 : h ≤ 2*w) (hm : m * h = 1)
    (hc : WideCuts w c) {g : Fin k → ℝ} {f U G : ℝ → ℝ} {L : ℝ} (hL : LocalLoss c g f U L)
    {M : ℕ → ℝ} (hM : ∀ j < m, ∀ a b, (j:ℝ)*h ≤ a → a ≤ b → b ≤ ((j:ℝ)+1)*h →
      |G b - G a| ≤ M j) :
    (∑ i, g i * (G (c i.succ) - G (c i.castSucc)) -
      ∑ j ∈ Finset.range m, f (j*h) * (G (((j:ℝ)+1)*h) - G (j*h)))^2 ≤
    6 * ((∑ j ∈ Finset.range m, M j ^ 2)/w) * (6*(U 1 - U 0) + 192*(L*w)^2) := by
  classical
  have hh : 0 < h := hw.trans_le hwh
  have hC := hc.cuts hw
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  let P := fun (i : Fin k) (j : ℕ) => G (clamp (c i.castSucc) (c i.succ) (((j:ℝ)+1)*h)) -
    G (clamp (c i.castSucc) (c i.succ) (j*h))
  let meet := fun (i : Fin k) (j : ℕ) => c i.castSucc < ((j:ℝ)+1)*h ∧ (j:ℝ)*h < c i.succ
  have hP0 : ∀ i j, ¬ meet i j → P i j = 0 := by
    intro i j hn
    have hle : (j:ℝ)*h ≤ ((j:ℝ)+1)*h := by nlinarith
    rw [not_and_or, not_lt, not_lt] at hn
    simp only [P]
    rcases hn with hn | hn
    · rw [clamp_left hn, clamp_left (hle.trans hn), sub_self]
    · rw [clamp_right (hC.lt i).le hn, clamp_right (hC.lt i).le (hn.trans hle), sub_self]
  have hP1 : ∀ i j, j < m → meet i j → |P i j| ≤ M j := by
    intro i j hj ⟨h1,h2⟩
    have hle : (j:ℝ)*h ≤ ((j:ℝ)+1)*h := by nlinarith
    refine hM j hj _ _ ?_ (clamp_mono _ _ hle) ?_
    · exact le_max_of_le_right (le_min h2.le le_rfl)
    · exact max_le h1.le (min_le_right _ _)
  -- the two sums over pieces
  have s1 : ∀ i, G (c i.succ) - G (c i.castSucc) = ∑ j ∈ Finset.range m, P i j := by
    intro i
    have := Finset.sum_range_sub (fun j : ℕ => G (clamp (c i.castSucc) (c i.succ) (j*h))) m
    simp only [P]
    push_cast at this
    rw [this, hm, zero_mul, clamp_right (hC.lt i).le (hC.mem _).2, clamp_left (hC.mem _).1]
  have s2 : ∀ j ∈ Finset.range m, G (((j:ℝ)+1)*h) - G (j*h) = ∑ i, P i j := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    refine (sum_clamp hC G (grid_mem hh hm hj'.le) ?_).symm
    exact_mod_cast grid_mem hh hm (Nat.succ_le_of_lt hj')
  have e1 : ∑ i, g i * (G (c i.succ) - G (c i.castSucc)) -
      ∑ j ∈ Finset.range m, f (j*h) * (G (((j:ℝ)+1)*h) - G (j*h)) =
      ∑ x ∈ Finset.univ ×ˢ Finset.range m,
        (if meet x.1 x.2 then g x.1 - f (x.2*h) else 0) * P x.1 x.2 := by
    rw [Finset.sum_product]
    simp_rw [s1, Finset.mul_sum]
    have e2 : ∑ j ∈ Finset.range m, f (j*h) * (G (((j:ℝ)+1)*h) - G (j*h)) =
        ∑ j ∈ Finset.range m, ∑ i, f (j*h) * P i j :=
      Finset.sum_congr rfl fun j hj => by rw [s2 j hj, Finset.mul_sum]
    rw [e2, Finset.sum_comm (s := Finset.range m), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hx
    · ring
    · rw [hP0 i j hx]; ring
  rw [e1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  -- the part of a bin near a cell
  let A := fun (i : Fin k) (j : ℕ) => clamp (c i.castSucc) (c i.succ) (lo h j)
  let B := fun (i : Fin k) (j : ℕ) => clamp (c i.castSucc) (c i.succ) (hi h j)
  have hlohi : ∀ j, j < m → lo h j ≤ j*h ∧ ((j:ℝ)+1)*h ≤ hi h j := by
    intro j hj
    have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
    refine ⟨max_le (by positivity) (by nlinarith), le_min ?_ (by nlinarith)⟩
    exact (mul_le_mul_of_nonneg_right hj' hh.le).trans_eq hm
  have hAB : ∀ i j, j < m → A i j ≤ B i j := fun i j hj => by
    obtain ⟨h1,h2⟩ := hlohi j hj
    exact clamp_mono _ _ (h1.trans (le_trans (by nlinarith) h2))
  have hlen : ∀ i j, j < m → meet i j → w ≤ B i j - A i j := by
    intro i j hj ⟨h1,h2⟩
    have hwi := hc.wide i
    have b1 := hC.mem i.succ
    have b0 := hC.mem i.castSucc
    have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
    have hs1 : ((j:ℝ)+1)*h = j*h + h := by ring
    have hs2 : ((j:ℝ)+2)*h = j*h + 2*h := by ring
    have hs3 : ((j:ℝ)-1)*h = j*h - h := by ring
    have hB : min (c i.succ) (j*h+2*h) ≤ B i j := by
      refine le_max_of_le_right (le_min (min_le_left _ _) (le_min ((min_le_left _ _).trans b1.2) ?_))
      rw [hs2]; exact min_le_right _ _
    have hA : A i j ≤ max (c i.castSucc) (j*h-h) := by
      refine max_le (le_max_left _ _) ((min_le_right _ _).trans (max_le ?_ ?_))
      · exact b0.1.trans (le_max_left _ _)
      · rw [hs3]; exact le_max_right _ _
    rw [hs1] at h1
    rcases min_cases (c i.succ) (j*h+2*h) with ⟨e,_⟩ | ⟨e,_⟩ <;>
    rcases max_cases (c i.castSucc) (j*h-h) with ⟨e',_⟩ | ⟨e',_⟩ <;>
    rw [e] at hB <;> rw [e'] at hA <;> linarith
  have mem01 : ∀ j, j < m → lo h j ∈ Icc (0:ℝ) 1 ∧ hi h j ∈ Icc (0:ℝ) 1 := by
    intro j hj
    obtain ⟨h1,h2⟩ := hlohi j hj
    have g1 := grid_mem hh hm hj.le
    exact ⟨⟨le_max_left _ _, h1.trans g1.2⟩, ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have cnt : ∀ j ∈ Finset.range m, ((Finset.univ.filter fun i => meet i j).card : ℝ) ≤ 6 := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have t := sum_clamp hC (fun x => x) (mem01 j hj').1 (mem01 j hj').2
    have t1 : ∑ i ∈ Finset.univ.filter (fun i => meet i j), w ≤ hi h j - lo h j := by
      rw [← t]
      refine (Finset.sum_le_sum fun i hi => hlen i j hj' (Finset.mem_filter.mp hi).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          sub_nonneg.mpr (hAB i j hj'))
    have t2 : hi h j - lo h j ≤ 6*w := by
      have h1 := min_le_right 1 (((j:ℝ)+2)*h)
      have h2 := le_max_right 0 (((j:ℝ)-1)*h)
      unfold hi lo; nlinarith
    rw [Finset.sum_const, nsmul_eq_mul] at t1
    exact le_of_mul_le_mul_right (t1.trans t2) hw
  have hD : 0 ≤ U 1 - U 0 := sub_nonneg.mpr (hL.mono zero_le_one)
  have hmw : m * w ≤ 1 := hm ▸ mul_le_mul_of_nonneg_left hwh hm0
  have t1 : ∑ x ∈ Finset.univ ×ˢ Finset.range m,
      (if meet x.1 x.2 then g x.1 - f (x.2*h) else 0)^2 ≤ (6*(U 1 - U 0) + 192*(L*w)^2)/w := by
    have one : ∀ i, ∀ j ∈ Finset.range m, (if meet i j then g i - f (j*h) else 0)^2 * w ≤
        2*(U (B i j) - U (A i j)) + (if meet i j then 1 else 0) * (32*(L*w)^2*w) := by
      intro i j hj
      have hj' := Finset.mem_range.mp hj
      have hU := sub_nonneg.mpr (hL.mono (hAB i j hj'))
      split_ifs with hx
      · have hl := hlen i j hj' hx
        have b := hL.bound i (A i j) (B i j) (j*h) (4*w) (clamp_mem (hC.lt i).le _).1 (hAB i j hj')
          (clamp_mem (hC.lt i).le _).2 (by positivity) (grid_mem hh hm hj'.le) fun x hx' => by
            obtain ⟨p1,p2⟩ := hx
            have q1 : lo h j ≤ x := by
              refine le_trans ?_ hx'.1
              refine le_max_of_le_right (le_min ?_ le_rfl)
              exact (hlohi j hj').1.trans p2.le
            have q2 : x ≤ hi h j := by
              refine hx'.2.trans (max_le ?_ (min_le_right _ _))
              exact p1.le.trans (hlohi j hj').2
            have q3 := (le_max_right 0 (((j:ℝ)-1)*h)).trans q1
            have q4 := q2.trans (min_le_right 1 (((j:ℝ)+2)*h))
            rw [abs_le]; constructor <;> nlinarith
        rcases le_total ((g i - f (j*h))^2) (32*(L*w)^2) with h3 | h3
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h3)]
      · nlinarith
    rw [le_div_iff₀ hw, Finset.sum_mul, Finset.sum_product_right]
    calc _ ≤ ∑ j ∈ Finset.range m, ∑ i, (2*(U (B i j) - U (A i j)) +
          (if meet i j then 1 else 0) * (32*(L*w)^2*w)) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ => one i j hj
      _ ≤ ∑ j ∈ Finset.range m, (2*(U (hi h j) - U (lo h j)) + 6*(32*(L*w)^2*w)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right ?_ (by positivity))
          · rw [sum_clamp hC U (mem01 j hj').1 (mem01 j hj').2]
          · simpa using cnt j hj
      _ = 2*(∑ j ∈ Finset.range m, (U (hi h j) - U (lo h j))) + (m*w)*(192*(L*w)^2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring
      _ ≤ _ := by
          have := overlap hL.mono hh hm
          nlinarith [mul_le_mul_of_nonneg_right hmw (show 0 ≤ 192*(L*w)^2 by positivity)]
  have t2 : ∑ x ∈ Finset.univ ×ˢ Finset.range m, P x.1 x.2 ^ 2 ≤
      6 * ∑ j ∈ Finset.range m, M j ^ 2 := by
    rw [Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    calc _ ≤ ∑ i, (if meet i j then 1 else 0) * M j ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hx
          · rw [one_mul, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hP1 i j hj' hx) 2
          · rw [hP0 i j hx]; simp
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by simpa using cnt j hj) (sq_nonneg _)
  refine (mul_le_mul t1 t2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end OracleCount.CountCurve

module

public import GridCounts.Seq
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

/-- The integer determinant separates distinct centers even before reduction. -/
theorem center_gap {p q r s : ℕ} {ν R n : ℝ} (hν : 0 < ν) (hn : 0 < n)
    (hr : 0 < r) (hs : 0 < s) (hr' : (r:ℝ) < 2*R) (hs' : (s:ℝ) < 2*R)
    (hne : p*s ≠ q*r) :
    n/(ν*R^2)/(4*n) ≤ |(p:ℝ)/(ν*r) - (q:ℝ)/(ν*s)| := by
  have hR : 0 < R := by linarith [Nat.cast_pos (α := ℝ) |>.mpr hr]
  have hd : (1:ℝ) ≤ |(p:ℝ)*s-q*r| := by
    rcases lt_or_gt_of_ne hne with h|h
    · have h' : (p:ℝ)*s+1 ≤ q*r := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have h' : (q:ℝ)*r+1 ≤ p*s := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  rw [show (p:ℝ)/(ν*r) - (q:ℝ)/(ν*s) = ((p:ℝ)*s-q*r)/(ν*r*s) by field_simp,
    abs_div,abs_of_pos (by positivity : 0 < ν*r*s)]
  refine le_trans ?_ (div_le_div_of_nonneg_right hd (by positivity))
  field_simp
  nlinarith [mul_le_mul hr'.le hs'.le (Nat.cast_nonneg _) (by positivity)]

/-- Exact uniform margins for x = logₙ h and y = logₙ S. -/
theorem scale_margins {x y : ℝ} (hx : 27/200 ≤ x) (hx' : x ≤ 2/9)
    (hy : 3*x ≤ y) (hy' : y ≤ 69/100) :
    let a := max (5/2*x+1/200) (y-x)
    let b := min y (63/100)
    1/20 ≤ b-a ∧ 1/40 ≤ 1+x-2*a ∧ 1/16 ≤ a-2*x-1/100 ∧
      1/100 ≤ 2*a-5*x ∧ 1/200 ≤ 32/100-b/2 ∧ 11/450 ≤ (1/3-x)/3-1/100 := by
  dsimp only
  simp only [max_def,min_def]
  split_ifs <;>
    repeat' first | constructor | linarith

/-- Uniform in both exponents, allowing any fixed ratio of prefactors.
Use with the exponent pairs for (A,L), (d,h), (U,A), (ν,d) and the cutoff. -/
theorem absorb_constants (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, 1/200 ≤ v-u → C*(n:ℝ)^u ≤ (n:ℝ)^v := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/200:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C,eventually_ge_atTop 1] with n hn hn1 u v huv
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  calc C*(n:ℝ)^u ≤ (n:ℝ)^(v-u)*(n:ℝ)^u :=
        mul_le_mul_of_nonneg_right (hn.trans (rpow_le_rpow_of_exponent_le hn' huv)) (by positivity)
    _ = _ := by rw [← rpow_add (by linarith : (0:ℝ) < n),sub_add_cancel]

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- The nonnegative merge gain bounds the height step by the combined width. -/
theorem adjacent_step {l x r : ℝ} (h : GridMinimizer X G B)
    (he : (l,x) ∈ B) (hf : (x,r) ∈ B) :
    sampleHeight X x r - sampleHeight X l x ∈ Set.Icc (0:ℝ) (r-l) := by
  have hl : l < x := (h.valid.proper _ he).2.1
  have hr : x < r := (h.valid.proper _ hf).2.1
  have ha := sub_pos.mpr hl
  have hb := sub_pos.mpr hr
  have hc := sub_pos.mpr (hl.trans hr)
  let z := fittedCDF X l r x - leftCDF X x
  have hg := h.join_gain he hf
  rw [sampleGain_eq X hl hr,gain,le_div_iff₀ (by positivity),zero_mul] at hg
  have hp : 0 ≤ z*((x-l)*(r-x)-z) := by
    rw [mul_assoc] at hg
    exact nonneg_of_mul_nonneg_right hg (by positivity)
  have hz : 0 ≤ z ∧ z ≤ (x-l)*(r-x) := by
    constructor
    · by_contra! hz
      exact hp.not_gt (mul_neg_of_neg_of_pos hz (by have := mul_pos ha hb; linarith))
    · by_contra! hz
      exact hp.not_gt (mul_neg_of_pos_of_neg (lt_trans (by positivity) hz) (by linarith))
  have heq : sampleHeight X x r - sampleHeight X l x = z*(r-l)/((x-l)*(r-x)) := by
    unfold z fittedCDF sampleHeight
    rw [sampleMass_eq X hr.le,sampleMass_eq X hl.le,sampleMass_eq X (hl.trans hr).le]
    field_simp
    ring
  rw [heq]
  exact ⟨div_nonneg (mul_nonneg hz.1 hc.le) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm (r-l)]; exact mul_le_mul_of_nonneg_right hz.2 hc.le)⟩

/-- Telescope the two endpoint displacements over any contiguous block
of complete bins. A single bin contributes zero, regardless of its width. -/
theorem block_variation (h : GridMinimizer X G B) {u : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j)
    (bins : ∀ k, i ≤ k → k ≤ j → (u k,u (k+1)) ∈ B) :
    sampleHeight X (u j) (u (j+1)) - sampleHeight X (u i) (u (i+1)) ∈
      Set.Icc (0:ℝ) (2*(u (j+1)-u i)) := by
  have bound : sampleHeight X (u j) (u (j+1)) - sampleHeight X (u i) (u (i+1)) ∈
      Set.Icc (0:ℝ) (u j-u i + (u (j+1)-u (i+1))) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have a := ih (fun k hk hk' => bins k hk (Nat.le_succ_of_le hk'))
      have b := adjacent_step h (bins j hij (Nat.le_succ j))
        (bins (j+1) (Nat.le_succ_of_le hij) le_rfl)
      constructor <;> linarith [a.1,a.2,b.1,b.2]
  have hi : u i < u (i+1) := (h.valid.proper _ (bins i le_rfl hij)).2.1
  have hj : u j < u (j+1) := (h.valid.proper _ (bins j hij le_rfl)).2.1
  exact ⟨bound.1,by linarith [bound.2]⟩

/-- Simultaneous power comparisons for A/L, d/h, U/A, ν/d and the cutoff.
The arbitrary prefactor C absorbs fixed scale constants and inverse tolerances. -/
theorem middle_powers (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, 27/200 ≤ x → x ≤ 2/9 → 3*x ≤ y → y ≤ 69/100 →
      let a := max (5/2*x+1/200) (y-x)
      let b := min y (63/100)
      C*(n:ℝ)^a ≤ (n:ℝ)^b ∧ C*(n:ℝ)^(2*a-1) ≤ (n:ℝ)^x ∧
      C*(n:ℝ)^(2*x+1/100) ≤ (n:ℝ)^a ∧ C*(n:ℝ)^(5*x-1) ≤ (n:ℝ)^(2*a-1) ∧
      C*(n:ℝ)^(b/2) ≤ (n:ℝ)^(32/100:ℝ) := by
  filter_upwards [absorb_constants C] with n hn x y hx hx' hy hy'
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := scale_margins hx hx' hy hy'
  exact ⟨hn _ _ (by linarith),hn _ _ (by linarith),hn _ _ (by linarith),
    hn _ _ (by linarith),hn _ _ h5⟩

end OracleCount.GridMiddle

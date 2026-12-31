import Greedy.StuckSharp

/-!
# The factor two cannot be improved: the theorem

The cuts are i/K^2 for 0 < i < K^2, and N = K^7 observations imitate G with s = 1/K. Together the
cuts gain at least 1/K^2 - 5/K^3. Each single cut of the bin gains at most 1/(2 K^2).
-/

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace GreedyStuck

def halfLine (x : ℝ) : ℝ := 1/2 + x

variable {X : List ℝ}

theorem halfLine_integral (v : ℝ) : ∫ x in (0:ℝ)..v, halfLine x = v/2 + v^2/2 := by
  have := integral_affine (1/2) 1 0 v
  simp only [halfLine]
  simp only [one_mul] at this
  rw [this]; ring

/-- The cut at i/m, with observations at the cut sent right. -/
def gridCut (X : List ℝ) (m i : ℕ) : Cut X where
  x := (i:ℝ) / m
  k := X.countP (fun y => y < (i:ℝ) / m)
  below := le_rfl
  above := List.countP_mono_left fun y _ h => by
    simp only [decide_eq_true_eq] at h ⊢; exact h.le

/-- The j cuts after the one at i/m. -/
def gridCuts (X : List ℝ) (m : ℕ) : ℕ → ℕ → List (Cut X)
  | _, 0 => []
  | i, j+1 => gridCut X m (i+1) :: gridCuts X m (i+1) j

theorem gridCut_lt {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (gridCut X m i).x < (gridCut X m (i+1)).x := by
  have : (0:ℝ) < m := by exact_mod_cast hm
  change (i:ℝ)/m < ((i+1:ℕ):ℝ)/m
  push_cast
  gcongr
  linarith

theorem gridCuts_increasing {m : ℕ} (hm : 0 < m) (j : ℕ) : ∀ i, i + j + 1 = m →
    Cuts (gridCut X m i) (gridCuts X m i j) (gridCut X m m) := by
  induction j with
  | zero => intro i hi; subst hi; exact increasing_nil.mpr (gridCut_lt hm i)
  | succ j ih =>
    intro i hi
    exact increasing_cons.mpr ⟨gridCut_lt hm i, ih (i+1) (by omega)⟩

theorem grid_energy {t q R : Cut X → ℝ} {P : ℕ → ℝ} {m : ℕ} {η : ℝ}
    (h : ∀ i < m, P (i+1) - P i - η ≤ edge t q R (gridCut X m i) (gridCut X m (i+1))) (j : ℕ) :
    ∀ i, i + j + 1 = m →
      P m - P i - (j+1) * η ≤ energy t q R (gridCut X m i) (gridCuts X m i j) (gridCut X m m) := by
  induction j with
  | zero =>
    intro i hi
    have := h i (by omega)
    subst hi
    simpa [gridCuts, energy] using this
  | succ j ih =>
    intro i hi
    have h1 := h i (by omega)
    have h2 := ih (i+1) (by omega)
    simp only [gridCuts, energy]
    push_cast
    linarith

/-- **The factor 2 is the best one.** For every C < 2 there is a sample from [0,1] and a finite set
of cuts of the bin [0,1] that lowers the loss for f = 1/2 + x, and gains more than C times what any
single cut of the bin gains. -/
theorem two_is_sharp {C : ℝ} (hC0 : 0 ≤ C) (hC : C < 2) :
    ∃ X : List ℝ, (∀ y ∈ X, y ∈ Icc (0:ℝ) 1) ∧ ∃ l r : Cut X,
      l.x = 0 ∧ l.k = 0 ∧ r.x = 1 ∧ r.k = X.length ∧ ∃ cs, Cuts l cs r ∧
        loss halfLine l cs r < loss halfLine l [] r ∧
        ∀ c : Cut X, l.x < c.x → c.x < r.x →
          C * (loss halfLine l [] r - loss halfLine l [c] r) <
            loss halfLine l [] r - loss halfLine l cs r := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 6 (10 / (2 - C)))
  obtain ⟨hK6, hKC⟩ := max_lt_iff.mp hK
  have hK0 : (0:ℝ) < K := by linarith
  have hK0' : 0 < K := by exact_mod_cast hK0
  have hK6' : 6 < K := by exact_mod_cast hK6
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / K := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsK : s * K = 1 := by rw [hs]; field_simp
  have hs2 : s ≤ 1/6 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hK6.le
  have hsC : 10 * s < 2 - C := by
    rw [div_lt_iff₀ (by linarith)] at hKC
    nlinarith
  let m := K^2
  let N := K^7
  have hm : 0 < m := pow_pos hK0' 2
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hN : 0 < N := pow_pos hK0' 7
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hmc : (m:ℝ) = K^2 := by simp [m]
  have hNc : (N:ℝ) = K^7 := by simp [N]
  have hsh : s ≤ 1/2 := by linarith
  obtain ⟨X, hX, hXm, hc⟩ := exists_sample hs0.le hsh hN
  have hxm : (gridCut X m m).x = 1 := div_self hm'.ne'
  have hx0 : (gridCut X m 0).x = 0 := by simp [gridCut]
  have hk0 : (gridCut X m 0).k = 0 := by
    rw [gridCut, List.countP_eq_zero]
    intro y hy
    simpa using (hXm y hy).1
  have hkm : (gridCut X m m).k = X.length := by
    rw [gridCut, List.countP_eq_length]
    intro y hy
    simpa [div_self hm'.ne'] using (hXm y hy).2
  obtain ⟨l, hl⟩ : ∃ l, l = gridCut X m 0 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = gridCut X m m := ⟨_, rfl⟩
  rw [← hl] at hx0 hk0
  rw [← hr] at hxm hkm
  have hlr : l.x < r.x := by rw [hx0, hxm]; norm_num
  obtain ⟨i1, i2⟩ := line_integrable (f := halfLine) (a := 1/2) (b := 1) hlr
    (fun x _ => by simp [halfLine])
  -- target and noise at a cut
  have eT (c : Cut X) : target halfLine l r c = -(c.x * (1 - c.x) / 2) := by
    simp only [target, hx0, hxm, halfLine_integral]; ring
  have eN (c : Cut X) : noise halfLine l r c = (c.k:ℝ) / N - (c.x/2 + c.x^2/2) := by
    simp only [noise, hx0, hxm, hk0, hkm, halfLine_integral, hX]
    field_simp
    push_cast
    ring
  have hcnt (c : Cut X) (h0 : 0 ≤ c.x) (h1 : c.x ≤ 1) :
      0 ≤ (c.k:ℝ)/N - G s c.x ∧ (c.k:ℝ)/N - G s c.x ≤ 1/N := by
    obtain ⟨h2, h3⟩ := hc c h0 h1
    constructor
    · rw [sub_nonneg, le_div_iff₀ hN']; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hN', add_mul, one_div, inv_mul_cancel₀ hN'.ne']; linarith
  -- a single cut
  have hsingle (c : Cut X) (h1 : l.x < c.x) (h2 : c.x < r.x) :
      loss halfLine l [] r - loss halfLine l [c] r ≤ s^2/2 := by
    rw [gain_single h1 h2 i1 i2, eT, eN, hx0, hxm]
    rw [hx0] at h1
    rw [hxm] at h2
    obtain ⟨b1, b2, b3⟩ := G_bounds hs0.le hsh h1.le h2.le
    obtain ⟨c1, _⟩ := hcnt c h1.le h2.le
    have p := mul_pos h1 (sub_pos.mpr h2)
    rw [sub_zero, sub_zero, div_mul_eq_mul_div, div_le_iff₀ p, one_mul]
    generalize (c.k:ℝ)/N = u at *
    have h3 : c.x * (1 - c.x)/2 - s^2/2 ≤ u - (c.x/2 + c.x^2/2) := by linarith
    have h4 : 0 ≤ u - (c.x/2 + c.x^2/2) := by linarith
    generalize u - (c.x/2 + c.x^2/2) = w at *
    rcases le_total w (c.x * (1 - c.x)/2) with h5 | h5
    · nlinarith
    · nlinarith [sq_nonneg s]
  -- all cuts together
  have hcs : Cuts l (gridCuts X m 0 (m-1)) r := by
    rw [hl, hr]; exact gridCuts_increasing hm (m-1) 0 (by omega)
  have hall : s^2 - 5*s^3 ≤
      loss halfLine l [] r - loss halfLine l (gridCuts X m 0 (m-1)) r := by
    rw [gain_eq hcs i1 i2]
    have hs' : s = (K:ℝ) / m := by rw [hs, hmc]; field_simp
    have hcell : ∀ i < m, Phi s (((i+1:ℕ):ℝ)/m) - Phi s ((i:ℝ)/m) -
        ((1/(m:ℝ))^3/12 + 3*(1/N)/(1/m)) ≤ edge Cut.x (target halfLine l r)
          (noise halfLine l r) (gridCut X m i) (gridCut X m (i+1)) := by
      intro i hi
      have hd : ((i+1:ℕ):ℝ)/m - (i:ℝ)/m = 1/m := by push_cast; ring
      have h0 : (0:ℝ) ≤ (i:ℝ)/m := by positivity
      have hlt := gridCut_lt (X := X) hm i
      have h1 : ((i+1:ℕ):ℝ)/m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hi)
      have hgrid : ((i+1:ℕ):ℝ)/m ≤ s ∨ (s ≤ (i:ℝ)/m ∧ ((i+1:ℕ):ℝ)/m ≤ 1 - s) ∨
          1 - s ≤ (i:ℝ)/m := by
        have hKm : K ≤ m := Nat.le_self_pow (by norm_num) K
        have e : 1 - s = ((m - K : ℕ):ℝ)/m := by
          rw [Nat.cast_sub hKm, hs']; field_simp
        rw [e, hs']
        have mono {a b : ℕ} (h : a ≤ b) : (a:ℝ)/m ≤ (b:ℝ)/m := by gcongr
        rcases (by omega : i+1 ≤ K ∨ (K ≤ i ∧ i+1 ≤ m-K) ∨ m-K ≤ i) with h | h | h
        · exact .inl (mono h)
        · exact .inr (.inl ⟨mono h.1, mono h.2⟩)
        · exact .inr (.inr (mono h))
      have hN1 : 1/(N:ℝ) ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hN)
      have h := cell_gain hs0.le hsh h0 hlt h1 hgrid
        (hcnt (gridCut X m i) h0 (hlt.le.trans h1))
        (hcnt (gridCut X m (i+1)) (h0.trans hlt.le) h1) hN1
      change _ ≤ _ at h
      rw [edge, eT, eT, eN, eN]
      simp only [gridCut] at h ⊢
      rw [hd] at h ⊢
      refine le_trans (le_of_eq (by ring)) (h.trans (le_of_eq ?_))
      ring
    have h := grid_energy (P := fun i => Phi s ((i:ℝ)/m)) hcell (m-1) 0 (by omega)
    rw [← hl, ← hr] at h
    refine le_trans ?_ h
    have e1 : Phi s ((m:ℝ)/m) - Phi s (((0:ℕ):ℝ)/m) = s^2 - 4/3*s^3 := by
      rw [div_self hm'.ne', Nat.cast_zero, zero_div]
      unfold Phi lo hi
      rw [max_eq_right (by linarith : 0 ≤ 1 - (1 - s)), max_eq_left (by linarith : s - 1 ≤ 0),
        max_eq_left (by linarith : 0 - (1 - s) ≤ 0), max_eq_right (by linarith : 0 ≤ s - 0)]
      ring
    have e2 : (((m-1:ℕ):ℝ) + 1) * ((1/(m:ℝ))^3/12 + 3*(1/N)/(1/m)) = s^4/12 + 3*s^3 := by
      rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel, hmc, hNc, hs]
      field_simp
    rw [e1, e2]
    nlinarith [pow_pos hs0 3]
  have hpos : 0 < s^2 - 5*s^3 := by nlinarith [pow_pos hs0 2]
  refine ⟨X, fun y hy => Ico_subset_Icc_self (hXm y hy), l, r, hx0, hk0, hxm, hkm, _, hcs,
    by linarith, fun c h1 h2 => ?_⟩
  have h3 := mul_le_mul_of_nonneg_left (hsingle c h1 h2) hC0
  refine h3.trans_lt (lt_of_lt_of_le ?_ hall)
  nlinarith [mul_pos (pow_pos hs0 2) (sub_pos.mpr hsC)]

end GreedyStuck

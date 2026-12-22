module

public import Count.Histogram

/-!
# Half-open sample bins and local optimality

Each observation has its own index, so ties are counted with multiplicity.
The sample mass is that of [l,r). For a sample in (0,1) this agrees with
including the final endpoint 1. The grid tests here concern one bin at a
time and only require comparison with single splits.
-/

@[expose] public section
namespace OracleCount
noncomputable section

variable {n G : ℕ} (X : Fin n → ℝ) {l x r : ℝ}

def leftCDF (t : ℝ) : ℝ := (∑ i, if X i < t then (1 : ℝ) else 0) / n

def rightCDF (t : ℝ) : ℝ := (∑ i, if X i ≤ t then (1 : ℝ) else 0) / n

def sampleMass (l r : ℝ) : ℝ :=
  (∑ i, if l ≤ X i ∧ X i < r then (1 : ℝ) else 0) / n

theorem sampleMass_card (l r : ℝ) :
    sampleMass X l r = ((Finset.univ.filter fun i => X i ∈ Set.Ico l r).card : ℝ) / n := by
  simp [sampleMass, Set.mem_Ico, Finset.sum_boole]

theorem sampleMass_eq (hlr : l ≤ r) :
    sampleMass X l r = leftCDF X r - leftCDF X l := by
  rw [sampleMass, leftCDF, leftCDF, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : X i < l
  · simp [hi, hi.trans_le hlr, not_le.mpr hi]
  · simp [hi, le_of_not_gt hi]

theorem sampleMass_split (hlx : l ≤ x) (hxr : x ≤ r) :
    sampleMass X l x + sampleMass X x r = sampleMass X l r := by
  rw [sampleMass_eq X hlx, sampleMass_eq X hxr, sampleMass_eq X (hlx.trans hxr)]
  ring

theorem sampleMass_unit (hn : 0 < n) (h : ∀ i, X i ∈ Set.Ioo (0 : ℝ) 1) :
    sampleMass X 0 1 = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [sampleMass, fun i => (h i).1.le, fun i => (h i).2, hn']

theorem leftCDF_mono : Monotone (leftCDF X) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : X i < a
  · simp [hi, hi.trans_le hab]
  · simp [hi]; split <;> norm_num

theorem rightCDF_le_leftCDF (hlr : l < r) : rightCDF X l ≤ leftCDF X r := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : X i ≤ l
  · simp [hi, hi.trans_lt hlr]
  · simp [hi]; split <;> norm_num

/-- A knot coinciding with an observation assigns it to the right bin. -/
theorem singleton_knot (hlx : l < x) (hxr : x < r) :
    sampleMass (fun _ : Fin 1 => x) l x = 0 ∧
    sampleMass (fun _ : Fin 1 => x) x r = 1 ∧
    leftCDF (fun _ : Fin 1 => x) x = 0 ∧ rightCDF (fun _ : Fin 1 => x) x = 1 := by
  simp [sampleMass, leftCDF, rightCDF, hlx.le, hxr]

def sampleLoss (l r : ℝ) : ℝ := binLoss l r (sampleMass X l r)

def sampleHeight (l r : ℝ) : ℝ := sampleMass X l r / (r - l)

def fittedCDF (l r x : ℝ) : ℝ := leftCDF X l + (x - l) * sampleHeight X l r

def sampleGain (l x r : ℝ) : ℝ := sampleLoss X l r - (sampleLoss X l x + sampleLoss X x r)

theorem sampleGain_eq (hlx : l < x) (hxr : x < r) :
    sampleGain X l x r = gain (x - l) (r - x) (fittedCDF X l r x - leftCDF X x) := by
  have hmass : sampleMass X x r = sampleMass X l r - sampleMass X l x := by
    linarith [sampleMass_split X hlx.le hxr.le]
  unfold sampleGain sampleLoss
  rw [hmass, split_gain hlx hxr]
  congr 1
  unfold fittedCDF sampleHeight splitGap
  rw [sampleMass_eq X hlx.le, show x - l + (r - x) = r - l by ring, mul_div_assoc]
  ring

def OnGrid (G : ℕ) (x : ℝ) : Prop := ∃ j : ℕ, j ≤ G ∧ x = (j : ℝ) / G

/-- A necessary condition for a partition within ε of the grid minimum. -/
def GridSplitBound (G : ℕ) (l r ε : ℝ) : Prop :=
  ∀ x, OnGrid G x → l < x → x < r → sampleGain X l x r ≤ ε

variable {X} {ε T : ℝ}

/-- Positive empirical mass costs at least one observation. -/
theorem sampleMass_lower (hn : 0 < n) (hp : 0 < sampleMass X l r) :
    1 ≤ (n : ℝ) * sampleMass X l r := by
  rw [sampleMass_card] at hp ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_pos_iff_of_pos_right hn'] at hp
  rw [mul_div_cancel₀ _ hn'.ne']
  exact_mod_cast hp

/-- A bin with scaled loss at most 3/4 cannot be taller than 3. -/
theorem sampleHeight_le (hn : 0 < n) (hlr : l < r) (hr : r ≤ 1)
    (hloss : (n : ℝ) * sampleLoss X l r ≤ 3 / 4) :
    sampleHeight X l r ≤ 3 := by
  by_contra! ht
  have hw := sub_pos.mpr hlr
  rw [sampleHeight, lt_div_iff₀ hw] at ht
  have hp : 0 < sampleMass X l r := by linarith
  have hd : cdf r - cdf l ≤ 3 / 2 * (r - l) := by
    unfold cdf
    nlinarith [mul_nonneg hw.le (show 0 ≤ 2 - (l + r) by linarith)]
  have hs : 3 / 4 * sampleMass X l r < sampleLoss X l r := by
    rw [sampleLoss, binLoss_eq hlr]
    refine lt_add_of_nonneg_of_lt (by positivity) ?_
    rw [lt_div_iff₀ hw]
    nlinarith [mul_lt_mul_of_pos_right ht hp,
      sq_nonneg (sampleMass X l r / 2 - (cdf r - cdf l)),
      mul_le_mul_of_nonneg_right hd hp.le]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  linarith [sampleMass_lower hn hp, mul_lt_mul_of_pos_left hs hn']

theorem GridSplitBound.chord (h : GridSplitBound X G l r ε)
    (hT : 0 < T) (hx : OnGrid G x) (hlx : l < x) (hxr : x < r)
    (hε : ε < (r - l) * (x - l) * (r - x) / 8) :
    T ^ 2 * (x - l) * (r - x) / 4 < |chordError (leftCDF X) T l x r| := by
  by_contra! hc
  have hs := h x hx hlx hxr
  unfold sampleGain sampleLoss at hs
  rw [sampleMass_eq X (hlx.trans hxr).le, sampleMass_eq X hlx.le, sampleMass_eq X hxr.le] at hs
  exact hε.not_ge ((split_gain_chord hT hlx hxr hc).trans hs)

theorem GridSplitBound.chord_zero (h : GridSplitBound X G l r 0)
    (hT : 0 < T) (hx : OnGrid G x) (hlx : l < x) (hxr : x < r) :
    T ^ 2 * (x - l) * (r - x) / 4 < |chordError (leftCDF X) T l x r| := by
  apply h.chord hT hx hlx hxr
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr (hlx.trans hxr)) (sub_pos.mpr hlx))
    (sub_pos.mpr hxr)) (by norm_num)

/-- Take the first grid point after u at which z reaches δ. Downward jumps
are unrestricted. An upper bound on increases controls the overshoot. -/
theorem exists_grid_crossing {z : ℝ → ℝ} {u v m δ : ℝ} (hG : 0 < G)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hmesh : 3 / (G : ℝ) ≤ δ) (hm : 4 * δ ≤ m)
    (hstart : ∀ t, u < t → z t ≤ -m + 3 * (t - u))
    (hend : m ≤ z v) (hrise : ∀ s t, s ≤ t → z t - z s ≤ 3 * (t - s)) :
    ∃ x, OnGrid G x ∧ u < x ∧ x < v ∧
      m / 6 ≤ x - u ∧ m / 6 ≤ v - x ∧ δ ≤ z x ∧ z x ≤ 2 * δ := by
  classical
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  have hd := (show (0 : ℝ) < 3 / G by positivity).trans_le hmesh
  rw [show (3 : ℝ) / G = 3 * (1 / G) by ring] at hmesh
  let P := fun j : ℕ => u < (j : ℝ) / G ∧ (j : ℝ) / G ≤ v ∧ δ ≤ z (j / (G : ℝ))
  have hP : ∃ j, P j := by
    let k := ⌊v * G⌋₊
    have hk : (k : ℝ) / G ≤ v := (div_le_iff₀ hG').mpr
      (Nat.floor_le (mul_nonneg (hu.trans huv.le) hG'.le))
    have hnear : v < (k : ℝ) / G + 1 / G := by
      rw [← add_div, lt_div_iff₀ hG']
      exact Nat.lt_floor_add_one _
    refine ⟨k, ?_, hk, ?_⟩
    · linarith [hstart v huv]
    · linarith [hrise _ _ hk]
  let j := Nat.find hP
  obtain ⟨hj, hjv, hz⟩ : P j := Nat.find_spec hP
  have hjG : j ≤ G := by
    have hh := (div_le_iff₀ hG').mp (hjv.trans hv)
    rw [one_mul] at hh
    exact_mod_cast hh
  have hjpos : 0 < j := by
    have hj' := (lt_div_iff₀ hG').mp (hu.trans_lt hj)
    rw [zero_mul] at hj'
    exact_mod_cast hj'
  let y := ((j - 1 : ℕ) : ℝ) / G
  have hy : y = (j : ℝ) / G - 1 / G := by
    unfold y
    rw [Nat.cast_sub hjpos, Nat.cast_one, sub_div]
  have hstep : 3 * (j / (G : ℝ) - y) ≤ δ := by linarith
  have hzy : z (j / (G : ℝ)) ≤ 2 * δ := by
    by_cases hyu : u < y
    · have hyj : y ≤ (j : ℝ) / G := by rw [hy]; exact sub_le_self _ (by positivity)
      have hprev : ¬P (j - 1) := Nat.find_min hP (Nat.sub_lt hjpos (by decide))
      have hyz : z y < δ := lt_of_not_ge (fun h => hprev ⟨hyu, hyj.trans hjv, h⟩)
      linarith [hrise _ _ hyj]
    · linarith [hstart _ hj]
  have hr := hrise _ _ hjv
  exact ⟨_, ⟨j, hjG, rfl⟩, hj, by linarith, by linarith [hstart _ hj], by linarith, hz, hzy⟩

/-- The jump of the empirical CDF crosses the fitted CDF with both margins m. -/
def RobustCrossing (X : Fin n → ℝ) (l r m x : ℝ) : Prop :=
  m ≤ fittedCDF X l r x - leftCDF X x ∧ m ≤ rightCDF X x - fittedCDF X l r x

variable {u v β κ : ℝ}

/-- A pair of crossings in the same bin forces a grid split worth at least
βκ/(6n³). This uses the right limit at u and the left limit at v. -/
theorem robust_grid_gain (hn : 0 < n) (hG : 0 < G) (hβ : 0 < β) (hκ : 0 < κ)
    (hsize : 2 * κ ≤ β ^ 2 / 72) (hsmall : 4 * (κ / n ^ 2) ≤ β / n)
    (hmesh : 3 / (G : ℝ) ≤ κ / n ^ 2)
    (hu : 0 ≤ u) (hv : v ≤ 1) (hlu : l ≤ u) (huv : u < v) (hvr : v ≤ r)
    (hH : sampleHeight X l r ≤ 3)
    (h₁ : RobustCrossing X l r (β / n) u) (h₂ : RobustCrossing X l r (β / n) v) :
    ∃ x, OnGrid G x ∧ l < x ∧ x < r ∧ β * κ / (6 * n ^ 3) ≤ sampleGain X l x r := by
  let z := fun t => fittedCDF X l r t - leftCDF X t
  have hf (s t : ℝ) (hst : s ≤ t) :
      fittedCDF X l r t - fittedCDF X l r s ≤ 3 * (t - s) := by
    unfold fittedCDF
    linarith [mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr hst)]
  have hstart (t : ℝ) (ht : u < t) : z t ≤ -(β / n) + 3 * (t - u) := by
    unfold z
    linarith [hf _ _ ht.le, rightCDF_le_leftCDF X ht, h₁.2]
  have hrise (s t : ℝ) (hst : s ≤ t) : z t - z s ≤ 3 * (t - s) := by
    unfold z
    linarith [hf _ _ hst, leftCDF_mono X hst]
  obtain ⟨x, hx, hux, hxv, ha, hb, hz, hz'⟩ :=
    exists_grid_crossing hG hu huv hv hmesh hsmall hstart h₂.1 hrise
  have hlx := hlu.trans_lt hux
  have hxr := hxv.trans_le hvr
  refine ⟨x, hx, hlx, hxr, ?_⟩
  rw [sampleGain_eq X hlx hxr]
  have hc : β / (6 * n) = β / n / 6 := by ring
  rw [← mul_div_assoc] at hz'
  exact gain_robust (by positivity) hβ hκ hsize
    (by rw [hc]; linarith) (by rw [hc]; linarith) hz hz'

/-- A near-minimizer cannot contain two distinct robust crossings in this bin. -/
theorem GridSplitBound.separate (h : GridSplitBound X G l r ε)
    (hn : 0 < n) (hG : 0 < G) (hβ : 0 < β) (hκ : 0 < κ)
    (hsize : 2 * κ ≤ β ^ 2 / 72) (hsmall : 4 * (κ / n ^ 2) ≤ β / n)
    (hmesh : 3 / (G : ℝ) ≤ κ / n ^ 2) (hε : ε < β * κ / (6 * n ^ 3))
    (hl : 0 ≤ l) (hr : r ≤ 1) (hH : sampleHeight X l r ≤ 3) :
    Set.Subsingleton {x | x ∈ Set.Icc l r ∧ RobustCrossing X l r (β / n) x} := by
  have forbid {a b : ℝ} (ha : a ∈ Set.Icc l r ∧ RobustCrossing X l r (β / n) a)
      (hb : b ∈ Set.Icc l r ∧ RobustCrossing X l r (β / n) b) (hab : a < b) : False := by
    obtain ⟨t, ht, hlt, htr, hgain⟩ := robust_grid_gain hn hG hβ hκ hsize hsmall hmesh
      (hl.trans ha.1.1) (hb.1.2.trans hr) ha.1.1 hab hb.1.2 hH ha.2 hb.2
    exact hε.not_ge (hgain.trans (h t ht hlt htr))
  intro a ha b hb
  exact le_antisymm (le_of_not_gt (forbid hb ha)) (le_of_not_gt (forbid ha hb))

end
end OracleCount

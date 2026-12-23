module

public import H1Counts.Block

/-! Two robust crossings near points where f' is close to a cannot share a
bin of a near minimizer. Hence the crossings of all blocks count occupied bins. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {l r x y m M a A B lo hi ε η β : ℝ}
  {P : Bins} {O : Set ℝ}

/-- Outside O the derivative is close to a on every interval inside [A,B]. -/
def Calm (g : ℝ → ℝ) (a A B : ℝ) (O : Set ℝ) : Prop :=
  ∀ y ∉ O, ∀ l r, A ≤ l → l ≤ y → y ≤ r → r ≤ B → (∫ x in l..r, |g x - a|) ≤ |a|/8*(r-l)

theorem Calm.near (h : Calm g a A B O) (hD : Dens f g) (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B)
    (hy : y ∈ Icc A B) (hO : y ∉ O) (h1 : l - y ≤ r-l) (h2 : y - r ≤ r-l) : NearSlope g a l r := by
  have h3 := h y hO (min l y) (max r y) (le_min hl hy.1) (min_le_right _ _) (le_max_right _ _)
    (max_le hr hy.2)
  have h4 : (∫ x in l..r, |g x - a|) ≤ ∫ x in (min l y)..(max r y), |g x - a| :=
    intervalIntegral.integral_mono_interval (min_le_left _ _) hlr.le (le_max_left _ _)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hD.dev_int _ _ _)
  have h5 : max r y - min l y ≤ 2*(r-l) := by
    rcases le_total l y with h | h <;> rcases le_total r y with h' | h' <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] <;> linarith
  unfold NearSlope
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ |a|/8 by positivity)
  linarith

/-- Discrepancy used at the splitting point. -/
def H1Counts.level (a m M : ℝ) : ℝ := min (m/2) (|a| * (m/M*(m/(2*M)))/4)

open H1Counts (Near level)

theorem level_pos (ha : a ≠ 0) (hm : 0 < m) (hM : 0 < M) : 0 < level a m M := by
  have := abs_pos.mpr ha
  unfold level; positivity

theorem H1Counts.Near.separate (h : Near f X P ε) (hD : Dens f g) (hc : Calm g a A B O) (ha : a ≠ 0)
    (hm : 0 < m) (hM : 0 < M) (hε : ε < m/M*level a m M * |a|/4)
    (he : (l,r) ∈ P) (hl : A ≤ l) (hr : r ≤ B) (hh : sampleHeight X l r ≤ M)
    (hx : RobustCrossing X l r m x) (hy : RobustCrossing X l r m y)
    (hlx : l ≤ x) (hxy : x < y) (hyr : y ≤ r)
    {z : ℝ} (hz : z ∈ Icc A B) (hO : z ∉ O) (hzx : |x-z| ≤ m/M) : False := by
  have hlr : l < r := (h.valid.proper _ he).2.1
  have hv := level_pos ha hm hM
  have hv1 : level a m M ≤ m/2 := min_le_left _ _
  have hsg : |(SignType.sign a : ℝ)*level a m M| ≤ m/2 := by
    rw [abs_mul, abs_of_pos hv]
    have : |(SignType.sign a : ℝ)| ≤ 1 := by
      rcases lt_or_gt_of_ne ha with h | h <;> simp [h]
    exact (mul_le_of_le_one_left hv.le this).trans hv1
  obtain ⟨t, ht, h1, h2⟩ := hx.level hy hm hlr hlx hxy hyr hM hh hsg
  have p1 : 0 < m/M := by positivity
  have p2 : 0 < m/(2*M) := by positivity
  have hlt : l < t := by linarith
  have htr : t < r := by linarith
  obtain ⟨z1, z2⟩ := abs_le.mp hzx
  have hw : m/M ≤ r-l := by linarith
  have hn := hc.near hD hl hlr hr hz hO (by linarith) (by linarith)
  have hs : level a m M ≤ |a| * ((t-l)*(r-t))/4 := by
    refine (min_le_right _ _).trans ?_
    gcongr
  have hg := (hD.gain_small hn hlt htr hv.le hs ht).trans (h.split he hlt htr)
  have : m/M*level a m M * |a|/4 ≤ (r-l)*level a m M * |a|/4 := by gcongr
  linarith

/-- Cheap bins with a crossing are not too tall. -/
theorem Spot.height (s : Spot f lo hi A B) (hf : Continuous f) (hn : 0 < n) (hβ : 0 < β)
    (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B) (hc : (n:ℝ)*binLossOf f X l r ≤ lo*η^2)
    (hx : RobustCrossing X l r (β/n) x) (hlx : l ≤ x) (hxr : x ≤ r) :
    sampleHeight X l r ≤ 2*hi + 4*(lo*η^2)/β := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr hlr
  have hhi := s.hi_pos
  have hlo := s.pos
  set k := sampleHeight X l r with hk
  have hk0 : 0 ≤ k := div_nonneg (by unfold sampleMass; positivity) hw.le
  by_contra! hgt
  have hE : 0 ≤ 4*(lo*η^2)/β := by positivity
  have h1 : β/n ≤ k*(r-l) := by
    have h2 := hx.1
    have h3 := leftCDF_mono X hlx
    unfold fittedCDF at h2
    have h4 : k*(x-l) ≤ k*(r-l) := by gcongr
    rw [← hk] at h2; linarith
  have h2 : k*(r-l)/2 ≤ massErr f X l r := by
    have h3 := (s.time hf zero_le_one hl hlr.le hr).2
    have h4 : sampleMass X l r = k*(r-l) := by rw [hk, sampleHeight]; field_simp
    rw [massErr, h4]
    have : 2*hi*(r-l) ≤ k*(r-l) := by gcongr; linarith
    linarith
  have h3 := loss_ge (X := X) hf hlr
  have h4 : (k*(r-l)/2)^2/(r-l) ≤ massErr f X l r^2/(r-l) := by gcongr
  have h5 : k*(β/n)/4 ≤ (k*(r-l)/2)^2/(r-l) := by
    have : (k*(r-l)/2)^2/(r-l) = k*(k*(r-l))/4 := by field_simp; norm_num
    rw [this]; gcongr
  have h6 := mul_le_mul_of_nonneg_left (h5.trans (h4.trans h3)) hn'.le
  have h7 : (n:ℝ)*(k*(β/n)/4) = k*β/4 := by field_simp
  rw [h7] at h6
  have h8 : 4*(lo*η^2)/β < k := by linarith
  rw [div_lt_iff₀ hβ] at h8
  linarith

/-- Crossings from disjoint blocks inject into occupied bins. -/
theorem H1Counts.Near.count (h : Near f X P ε) (hD : Dens f g) (s : Spot f lo hi A B)
    (hc : Calm g a A B O) (ha : a ≠ 0) (hn : 0 < n) (hβ : 0 < β) (hM : 2*hi + 4*(lo*η^2)/β ≤ M)
    (hε : ε < β/n/M*level a (β/n) M * |a|/4) {ι : Type*} (I : Finset ι) (S : ι → Finset ℝ) {c : ℝ}
    (hcard : ∀ i ∈ I, c ≤ ((S i).card:ℝ))
    (hdis : (I : Set ι).PairwiseDisjoint S)
    (hS : ∀ i ∈ I, ∀ x ∈ S i, (∃ z ∈ Icc A B, z ∉ O ∧ |x-z| ≤ β/n/M) ∧
        ∃ e ∈ P, A ≤ e.1 ∧ e.2 ≤ B ∧ (n:ℝ)*binLossOf f X e.1 e.2 ≤ lo*η^2 ∧
          x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x) :
    (I.card:ℝ)*c ≤ occupied X P := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : 0 < β/n := by positivity
  have hhi := s.hi_pos
  have hlo := s.pos
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  let U := I.biUnion S
  have hU : ∀ x ∈ U, (∃ z ∈ Icc A B, z ∉ O ∧ |x-z| ≤ β/n/M) ∧
        ∃ e ∈ P, A ≤ e.1 ∧ e.2 ≤ B ∧ (n:ℝ)*binLossOf f X e.1 e.2 ≤ lo*η^2 ∧
          x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    exact hS i hi x hx
  choose! k hk using fun x hx => (hU x hx).2
  have hcU : U.card ≤ occupied X P := by
    refine Finset.card_le_card_of_injOn k ?_ ?_
    · intro x hx
      obtain ⟨he, -, -, -, hmem, hr⟩ := hk x hx
      exact Finset.mem_filter.mpr ⟨he, hr.occupied_bin hm (h.valid.proper _ he).2.1 hmem.1⟩
    · have key : ∀ x ∈ U, ∀ y ∈ U, k x = k y → ¬ x < y := by
        intro x hx y hy he hxy
        obtain ⟨he1, e2, e3, e4, e5, e6⟩ := hk x hx
        obtain ⟨-, -, -, -, f5, f6⟩ := hk y hy
        rw [← he] at f5 f6
        obtain ⟨z, hz, hO, hzx⟩ := (hU x hx).1
        have hlr := (h.valid.proper _ he1).2.1
        have hh := (s.height hD.cont hn hβ e2 hlr e3 e4 e6 e5.1 e5.2.le).trans hM
        exact h.separate hD hc ha hm hM0 hε he1 e2 e3 hh e6 f6 e5.1 hxy f5.2.le hz hO hzx
      intro x hx y hy he
      exact le_antisymm (not_lt.mp (key y hy x hx he.symm)) (not_lt.mp (key x hx y hy he))
  have h1 : (U.card:ℝ) = ∑ i ∈ I, ((S i).card:ℝ) := by
    rw [Finset.card_biUnion hdis]; push_cast; rfl
  have h2 := Finset.sum_le_sum hcard
  rw [Finset.sum_const, nsmul_eq_mul, ← h1] at h2
  exact h2.trans (by exact_mod_cast hcU)

end OracleCount

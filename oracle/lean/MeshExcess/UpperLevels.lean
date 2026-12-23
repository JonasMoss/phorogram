module

public import MeshExcess.UpperRare

/-! # The levels: how wild the noise is next to a knot

`oracle/notes/wip/mesh-upper.md`, section 6, the inner mean and the sum over the points.

At level m the window has R = 16^m cells on each side, and it is calm if both sums are at most
4·8^m. `rareSet k m` is the event that level m-1 is not calm (no condition for m = 1). Its
probability for a fresh path in a calm window of level m is at most a constant times 2^(-64(m-1))
(`rare_prob`). `level_sum` is the sum over all points for one level. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {η Λ : ℝ} {k m M : ℕ}

/-- The window of level m is calm. -/
def calmAt (k m : ℕ) : Set (ℕ → ℝ) := calm k (16^m) (4*8^m)

/-- Level m-1 is not calm. -/
def rareSet (k m : ℕ) : Set (ℕ → ℝ) := if m = 1 then univ else (calmAt k (m-1))ᶜ

theorem rareSet_measurable (k m : ℕ) : MeasurableSet (rareSet k m) := by
  unfold rareSet; split_ifs
  · exact MeasurableSet.univ
  · exact (calm_measurable _ _ _).compl

/-- Partial sums of a fresh block. -/
theorem fresh_part {R R' : ℕ} {s s' : Finset ℕ} (hs : s.card = R) (hs' : s'.card = R')
    (hss : s' ⊆ s) {x : ℝ} (hR : R = 16*R') (hR' : 0 < R') {g h Z : ℕ → ℝ}
    (hZ : ∀ l ∈ s, Z l = bmean s g + h l - bmean s h) (hg : |∑ l ∈ s, g l| ≤ 32*x)
    (hx : 4*x < |∑ l ∈ s', Z l|) :
    x ≤ |∑ l ∈ s', h l| ∨ 16*x ≤ |∑ l ∈ s, h l| := by
  by_contra hc
  push Not at hc
  have hRp : (0:ℝ) < R' := by exact_mod_cast hR'
  have e : ∑ l ∈ s', Z l = (∑ l ∈ s, g l)/16 + ∑ l ∈ s', h l - (∑ l ∈ s, h l)/16 := by
    rw [Finset.sum_congr rfl fun l hl => hZ l (hss hl), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hs', nsmul_eq_mul, nsmul_eq_mul,
      bmean, bmean, hs, hR]
    push_cast; field_simp
  rw [e] at hx
  have h1 := abs_le.1 hg
  have h2 := abs_lt.1 hc.1
  have h3 := abs_lt.1 hc.2
  have : |(∑ l ∈ s, g l)/16 + ∑ l ∈ s', h l - (∑ l ∈ s, h l)/16| ≤ 4*x := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- Tail of one sum with the numbers of level m. -/
theorem level_tail {s : Finset ℕ} {m : ℕ} (hs : s.card ≤ 16^m) {x : ℝ} (hx : 8^m ≤ x) :
    gaussLaw.real {g | x ≤ |∑ l ∈ s, g l|} ≤ mom 32 * ((1/2:ℝ)^(32*m))^2 := by
  have h0 : (0:ℝ) < 8^m := by positivity
  refine (sum_tail s 32 (h0.trans_le hx)).trans ?_
  have h1 : (s.card:ℝ)^32 ≤ (2^m)^128 := by
    have h : (s.card:ℝ) ≤ 16^m := by exact_mod_cast hs
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h 32).trans_eq ?_
    rw [← pow_mul, ← pow_mul, show (16:ℝ) = 2^4 by norm_num, ← pow_mul]; ring_nf
  have h2 : ((8:ℝ)^m)^(2*32) = (2^m)^192 := by
    rw [← pow_mul, ← pow_mul, show (8:ℝ) = 2^3 by norm_num, ← pow_mul]; ring_nf
  have h3 : ((1/2:ℝ)^(32*m))^2 = 1/(2^m)^64 := by
    rw [one_div, inv_pow, inv_pow, one_div, ← pow_mul, ← pow_mul]; ring_nf
  have h4 : ((8:ℝ)^m)^(2*32) ≤ x^(2*32) := pow_le_pow_left₀ h0.le hx _
  have h5 := mom_nonneg 32
  rw [h3]
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 h5) (by positivity)
    h4).trans_eq ?_
  rw [h2]; field_simp

theorem level_succ {m : ℕ} (hm : 2 ≤ m) : ∃ p, m = p + 1 ∧ 1 ≤ p := ⟨m-1, by omega, by omega⟩

theorem rare_prob (hm : 1 ≤ m) (hk : 16^m ≤ k) {g : ℕ → ℝ} (hg : g ∈ calmAt k m) :
    gaussLaw.real {h | fresh k (16^m) g h ∈ rareSet k m} ≤
      (1 + 4*mom 32) * ((1/2:ℝ)^(32*(m-1)))^2 := by
  have h5 := mom_nonneg 32
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this
    refine measureReal_le_one.trans ?_
    simp; linarith
  obtain ⟨p, rfl, hp⟩ := level_succ h
  have hR : (16:ℕ)^(p+1) = 16*16^p := by ring
  have hle : (16:ℕ)^p ≤ 16^(p+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx : (4:ℝ)*8^(p+1) = 32*8^p := by ring
  set sl := lblock k (16^(p+1)) with hsl
  set sr := rblock k (16^(p+1)) with hsr
  set tl := lblock k (16^p) with htl
  set tr := rblock k (16^p) with htr
  have hcl : sl.card = 16^(p+1) := card_lblock hk
  have hcr : sr.card = 16^(p+1) := card_rblock
  have hcl' : tl.card = 16^p := card_lblock (hle.trans hk)
  have hcr' : tr.card = 16^p := card_rblock
  have hsubl : tl ⊆ sl := Finset.Ico_subset_Ico (by omega) le_rfl
  have hsubr : tr ⊆ sr := Finset.Ico_subset_Ico le_rfl (by omega)
  have hsub : {h | fresh k (16^(p+1)) g h ∈ rareSet k (p+1)} ⊆
      (({h | (8:ℝ)^p ≤ |∑ l ∈ tl, h l|} ∪ {h | 16*(8:ℝ)^p ≤ |∑ l ∈ sl, h l|}) ∪
        ({h | (8:ℝ)^p ≤ |∑ l ∈ tr, h l|} ∪ {h | 16*(8:ℝ)^p ≤ |∑ l ∈ sr, h l|})) := by
    intro h hh
    have h1 : fresh k (16^(p+1)) g h ∉ calm k (16^p) (4*8^p) := by
      have h2 : fresh k (16^(p+1)) g h ∈ rareSet k (p+1) := hh
      rw [rareSet, ite_eq_right (by omega)] at h2
      exact h2
    simp only [calm, mem_ofPred_eq, not_and_or, not_le] at h1
    rcases h1 with h1 | h1
    · exact Or.inl (fresh_part hcl hcl' hsubl hR (by positivity)
        (fun l hl => fresh_left g h hl) (hx ▸ hg.1) h1)
    · exact Or.inr (fresh_part hcr hcr' hsubr hR (by positivity)
        (fun l hl => fresh_right g h hl) (hx ▸ hg.2) h1)
  have h8 : (0:ℝ) < 8^p := by positivity
  have hbig : (8:ℝ)^(p+1) ≤ 16*8^p := by rw [pow_succ]; linarith
  have hsmall : mom 32 * ((1/2:ℝ)^(32*(p+1)))^2 ≤ mom 32 * ((1/2:ℝ)^(32*p))^2 := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) h5
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have a1 := level_tail hcl'.le (le_refl ((8:ℝ)^p))
  have a2 := (level_tail hcl.le hbig).trans hsmall
  have a3 := level_tail hcr'.le (le_refl ((8:ℝ)^p))
  have a4 := (level_tail hcr.le hbig).trans hsmall
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have b1 := measureReal_union_le (μ := gaussLaw) {h | (8:ℝ)^p ≤ |∑ l ∈ tl, h l|}
    {h | 16*(8:ℝ)^p ≤ |∑ l ∈ sl, h l|}
  have b2 := measureReal_union_le (μ := gaussLaw) {h | (8:ℝ)^p ≤ |∑ l ∈ tr, h l|}
    {h | 16*(8:ℝ)^p ≤ |∑ l ∈ sr, h l|}
  rw [Nat.add_sub_cancel]
  have h6 : 0 ≤ ((1/2:ℝ)^(32*p))^2 := by positivity
  linarith

/-- Constant for the inner mean. -/
def cinner : ℝ := cfour + (1 + 4*mom 32)

theorem cinner_pos : 0 < cinner := by
  have := cfour_pos; have := mom_nonneg 32; unfold cinner; positivity

open scoped Classical in
theorem inner_mean (hm : 1 ≤ m) (hk : 16^m ≤ k) {g : ℕ → ℝ} (hg : g ∈ calmAt k m) :
    ∫ h, (1 + wsq k (16^m) h)^2 *
      (if fresh k (16^m) g h ∈ rareSet k m then 1 else 0) ∂gaussLaw ≤
      cinner * (1/2:ℝ)^(32*(m-1)) * ((16:ℝ)^m)^4 := by
  set s : ℝ := (1/2:ℝ)^(32*(m-1)) with hs
  have hs0 : 0 < s := by positivity
  have hR1 : 1 ≤ 16^m := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hi, hle⟩ := wsq_four hk hR1
  have hE : MeasurableSet {h | fresh k (16^m) g h ∈ rareSet k m} :=
    ((fresh_measurable k (16^m)).comp measurable_prodMk_left) (rareSet_measurable k m)
  have hEi : Integrable (fun h : ℕ → ℝ =>
      if fresh k (16^m) g h ∈ rareSet k m then (1:ℝ) else 0) gaussLaw :=
    ((integrable_const (1:ℝ)).indicator hE).congr (ae_of_all _ fun h => by
      simp [indicator, mem_ofPred_eq])
  have hEv : ∫ h : ℕ → ℝ, (if fresh k (16^m) g h ∈ rareSet k m then (1:ℝ) else 0) ∂gaussLaw =
      gaussLaw.real {h | fresh k (16^m) g h ∈ rareSet k m} := by
    rw [← integral_indicator_one hE]
    exact integral_congr_ae (ae_of_all _ fun h => by simp [indicator, mem_ofPred_eq])
  have hp := rare_prob hm hk hg
  rw [← hEv, ← hs] at hp
  have key : ∫ h, (1 + wsq k (16^m) h)^2 *
      (if fresh k (16^m) g h ∈ rareSet k m then 1 else 0) ∂gaussLaw ≤
      ∫ h, (s * (1 + wsq k (16^m) h)^4 +
        s⁻¹ * (if fresh k (16^m) g h ∈ rareSet k m then 1 else 0)) ∂gaussLaw := by
    refine integral_mono_of_nonneg (ae_of_all _ fun h => ?_)
      ((hi.const_mul s).add (hEi.const_mul s⁻¹)) (ae_of_all _ fun h => ?_)
    · simp only [Pi.zero_apply]; split_ifs <;> positivity
    · dsimp only
      split_ifs
      · set a := (1 + wsq k (16^m) h)^2
        have e : (1 + wsq k (16^m) h)^4 = a^2 := by ring
        rw [e]
        have h1 : 0 ≤ s⁻¹ * (s*a - 1)^2 := by positivity
        have h2 : s⁻¹ * (s*a - 1)^2 = s*a^2 - 2*a + s⁻¹ := by field_simp; ring
        have h3 : 0 ≤ a := by positivity
        linarith
      · rw [mul_zero, mul_zero, add_zero]; positivity
  refine key.trans ?_
  rw [integral_add (hi.const_mul s) (hEi.const_mul s⁻¹), integral_const_mul, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hle hs0.le
  have h2 := mul_le_mul_of_nonneg_left hp (inv_pos.2 hs0).le
  have h3 : s⁻¹ * ((1 + 4*mom 32) * s^2) = (1 + 4*mom 32) * s := by field_simp
  have h4 : (1:ℝ) ≤ ((16:ℝ)^m)^4 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h5 : (1 + 4*mom 32) * s ≤ (1 + 4*mom 32) * s * ((16:ℝ)^m)^4 := by
    have := mom_nonneg 32
    exact le_mul_of_one_le_right (by positivity) h4
  push_cast at h1
  unfold cinner
  linarith

/-- Every knot lies in at most 2R windows. -/
theorem near_sum (η : ℝ) (R M : ℕ) (s : Finset ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ s, near η k R M g ≤ 4 * R * M := by
  unfold near
  rw [← knotSum_sum s (taxCost η g)
    (fun k i q j => if k < q + R ∧ q ≤ k + R then (j:ℝ) - i else 0) M]
  have h1 : knotSum (taxCost η g) (fun i q j =>
      ∑ k ∈ s, if k < q + R ∧ q ≤ k + R then (j:ℝ) - i else 0) M ≤
      knotSum (taxCost η g) (fun i _ j => (2*R) * ((j:ℝ) - i)) M := by
    refine knotSum_mono fun i q j h2 h3 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (len_pos (h2.trans h3)).le
    have h4 : (s.filter fun k => k < q + R ∧ q ≤ k + R) ⊆ Finset.Ico (q-R) (q+R) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      omega
    have h5 := Finset.card_le_card h4
    rw [Nat.card_Ico] at h5
    have h6 : (s.filter fun k => k < q + R ∧ q ≤ k + R).card ≤ 2*R := by omega
    exact_mod_cast h6
  rw [knotSum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (knotSum_length (taxCost η g) M)
    (show (0:ℝ) ≤ 2*R by positivity)
  linarith

open scoped Classical in
/-- The term of the knot k at level m. -/
def levelTerm (η Λ : ℝ) (M k m : ℕ) (g : ℕ → ℝ) : ℝ :=
  if g ∈ taxed η Λ (4*8^m) k (16^m) M (rareSet k m) then knotLen η k M g * g (k-1) ^ 2 else 0

/-- Constant for the sum over the levels. -/
def clevel : ℝ := 6400 * 2^32 * cinner

theorem clevel_pos : 0 < clevel := by have := cinner_pos; unfold clevel; positivity

theorem near_integrable (η : ℝ) (k R M : ℕ) : Integrable (near η k R M) gaussLaw :=
  (integrable_const (2*(M:ℝ))).mono' (near_measurable η k R M).aestronglyMeasurable
    (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (near_nonneg _ _ _ _ _)]; exact near_le η k R M g)

/-- **All points at one level.** -/
theorem level_sum (hη : 0 < η) (hm : 1 ≤ m) (hΛ : 2*η*Λ*(16^m+1) ≤ 1) (M : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 16^m ≤ k) :
    ∑ k ∈ s, ∫ g, levelTerm η Λ M k m g ∂gaussLaw ≤ clevel * (1/2)^m * M := by
  have hR1 : 1 ≤ 16^m := Nat.one_le_pow _ _ (by norm_num)
  set B : ℝ := cinner * (1/2:ℝ)^(32*(m-1)) * ((16:ℝ)^m)^4 with hB
  have hc := cinner_pos
  have hB0 : 0 ≤ B := by positivity
  have ht : (4:ℝ)*8^m ≤ 2*((16^m:ℕ):ℝ) := by
    push_cast
    have h1 : (16:ℝ)^m = 2^m * 8^m := by rw [← mul_pow]; norm_num
    have h2 : (2:ℝ) ≤ 2^m := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hm
    rw [h1]
    have : (0:ℝ) < 8^m := by positivity
    nlinarith
  have h1 : ∑ k ∈ s, ∫ g, levelTerm η Λ M k m g ∂gaussLaw ≤
      ∑ k ∈ s, 1600*((16^m:ℕ):ℝ)^2*B * ∫ g, near η k (16^m) M g ∂gaussLaw := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h2 := rare_knot (M := M) (Λ := Λ) hη (by push_cast; exact hΛ) (hs k hk) hR1 ht
      (rareSet_measurable k m) hB0 fun g hg => by
        refine le_trans (le_of_eq ?_) (inner_mean hm (hs k hk) hg)
        rfl
    unfold levelTerm
    exact h2
  refine h1.trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => near_integrable η k (16^m) M]
  have h3 : ∫ g, ∑ k ∈ s, near η k (16^m) M g ∂gaussLaw ≤ 4*((16^m:ℕ):ℝ)*M := by
    have h4 := integral_mono (μ := gaussLaw)
      (integrable_finsetSum s fun k _ => near_integrable η k (16^m) M)
      (integrable_const (4*((16^m:ℕ):ℝ)*M)) fun g => near_sum η (16^m) M s g
    simpa using h4
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m-1, by omega⟩
  have e1 : ((16^(p+1):ℕ):ℝ) = 16*(2^p)^4 := by
    push_cast; rw [pow_succ, show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  have e2 : (16:ℝ)^(p+1) = 16*(2^p)^4 := by rw [← e1]; push_cast; rfl
  have e3 : (1/2:ℝ)^(32*(p+1-1)) = 1/(2^p)^32 := by
    rw [Nat.add_sub_cancel, one_div, inv_pow, one_div, ← pow_mul]; ring_nf
  have e4 : (1/2:ℝ)^(p+1) = 1/(2*2^p) := by
    rw [one_div, inv_pow, one_div, pow_succ]; ring_nf
  have hx : (1:ℝ) ≤ 2^p := one_le_pow₀ one_le_two
  rw [hB, e1, e2, e3, e4]
  unfold clevel
  set x : ℝ := 2^p
  have hx0 : 0 < x := by linarith
  have h5 : 1600*(16*x^4)^2*(cinner*(1/x^32)*(16*x^4)^4)*(4*(16*x^4)*M) =
      6400*2^28*cinner*M*(1/x^4) := by field_simp; ring
  have h6 : 6400*2^32*cinner*(1/(2*x))*M = 6400*2^28*cinner*M*(8/x) := by field_simp; ring
  rw [h5, h6]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) hx0]
  have h7 : x ≤ x^4 := le_self_pow₀ hx (by norm_num)
  nlinarith

end OracleCount.MeshExcess

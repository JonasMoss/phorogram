import PoleRisk.Near

/-! # The bias of equal bins at a pole, from above

Let f be monotone between finitely many points, and at most D ∑ |x-p|^(-β) over these points. Few bins come within 1/k of
one of them, and `bin_above` is enough for these. Elsewhere f² is at most a multiple of k^(2β), and on each piece the
changes of f² add up to no more. So the bias is at most of order k^(-(1-2β)) (`bias_above`). No derivative is needed. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PoleRisk
open GeneralPilot hiding bias
open SharpRisk SquareRisk.Lower TameRisk

variable {f : ℝ → ℝ} {k : ℕ} {β D : ℝ} {E : Finset ℝ}

/-- A sum over indices that are covered by finitely many sets. -/
theorem cover_sum {J : Finset ℕ} {Q : ℝ → ℕ → Prop} [∀ p, DecidablePred (Q p)] {F : ℕ → ℝ} (hF : ∀ j ∈ J, 0 ≤ F j)
    (h : ∀ j ∈ J, ∃ p ∈ E, Q p j) : ∑ j ∈ J, F j ≤ ∑ p ∈ E, ∑ j ∈ J.filter (Q p), F j := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨p, hp, hQ⟩ := h j hj
  have h1 := Finset.single_le_sum (f := fun p => if Q p j then F j else 0) (fun q _ => by
    split_ifs
    exacts [hF j hj, le_rfl]) hp
  simpa only [hQ, ite_true] using h1

/-- f is increasing or decreasing between neighbouring points of E. -/
def MonoOff (f : ℝ → ℝ) (E : Finset ℝ) : Prop := ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  Disjoint (Ioo a b) (E : Set ℝ) → Mono f (Ioo a b)

/-- The point p is within 1/k of the bin j. -/
def Close (k : ℕ) (p : ℝ) (j : ℕ) : Prop := (j:ℝ)/k - 1/k ≤ p ∧ p ≤ ((j:ℝ)+1)/k + 1/k

theorem close_card (hk : 0 < k) (p : ℝ) (J : Finset ℕ) [DecidablePred (Close k p)] :
    (J.filter (Close k p)).card ≤ 4 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have : J.filter (Close k p) ⊆ Finset.Icc (⌊k*p⌋₊-2) (⌊k*p⌋₊+1) := fun j hj => by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
    rw [← sub_div, div_le_iff₀ hk'] at h1
    rw [← add_div, le_div_iff₀ hk'] at h2
    have h3 : j ≤ ⌊k*p⌋₊+1 := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · omega
      have : j - 1 ≤ ⌊k*p⌋₊ := Nat.le_floor (by push_cast [Nat.cast_sub h0]; linarith)
      omega
    have h4 : ⌊k*p⌋₊ ≤ j + 2 := by
      have : ⌊k*p⌋₊ ≤ ⌊((j+2:ℕ):ℝ)⌋₊ := Nat.floor_le_floor (by push_cast; linarith)
      rwa [Nat.floor_natCast] at this
    rw [Finset.mem_Icc]; omega
  refine (Finset.card_le_card this).trans ?_
  rw [Nat.card_Icc]; omega

/-- The value of f² at a distance of at least 1/k from all points. -/
theorem far_le (h : SDens f) (hβ : 0 ≤ β) (hD0 : 0 ≤ D) (hD : PowerBound f E β D) (hk : 0 < k) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (hE : ∀ p ∈ E, 1/(k:ℝ) ≤ |x-p|) :
    f x ^ 2 ≤ D^2 * E.card^2 * (1/(k:ℝ))^(-(2*β)) := by
  have hk' : (0:ℝ) < 1/k := by positivity
  have h1 : f x ≤ D * (E.card * (1/(k:ℝ))^(-β)) := by
    refine (hD x hx fun hxE => ?_).trans ?_
    · have := hE x hxE
      rw [sub_self, abs_zero] at this; linarith
    · gcongr
      refine (Finset.sum_le_sum fun p hp => Real.rpow_le_rpow_of_nonpos hk' (hE p hp) (by linarith)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
  calc f x ^ 2 ≤ _ := pow_le_pow_left₀ (h.nonneg x) h1 2
    _ = D^2 * E.card^2 * ((1/(k:ℝ))^(-β))^2 := by ring
    _ = _ := by rw [← Real.rpow_mul_natCast hk'.le]; congr 2; push_cast; ring

/-- **The bins away from all points.** -/
theorem far_sum (h : SDens f) (hβ : 0 ≤ β) (hD0 : 0 ≤ D) (hD : PowerBound f E β D) (hm : MonoOff f E)
    (h0 : 0 ∈ E) (h1 : 1 ∈ E) (hk : 0 < k) {J : Finset ℕ} (hJ : J ⊆ Finset.range k)
    (hf : ∀ j ∈ J, ∀ p ∈ E, ¬ Close k p j) :
    ∑ j ∈ J, bias f ((j:ℝ)/k) (((j:ℝ)+1)/k) ≤ E.card * (1/k * (D^2 * E.card^2 * (1/(k:ℝ))^(-(2*β)))) := by
  classical
  have hw : (0:ℝ) < 1/k := by positivity
  have hlt := edge_lt hk
  set M := D^2 * E.card^2 * (1/(k:ℝ))^(-(2*β)) with hM
  have hM0 : 0 ≤ M := by positivity
  let Q (p : ℝ) (j : ℕ) : Prop := 0 ≤ p ∧ p < (j:ℝ)/k ∧ Disjoint (Ioo p (((j:ℝ)+1)/k + 1/k)) (E : Set ℝ)
  have hin : ∀ j ∈ J, 1/(k:ℝ) < (j:ℝ)/k ∧ ((j:ℝ)+1)/k + 1/k < 1 := fun j hj => by
    have a1 := hf j hj 0 h0
    have a2 := hf j hj 1 h1
    have a3 := edge_le (Finset.mem_range.mp (hJ hj))
    have a4 : (0:ℝ) ≤ ((j:ℝ)+1)/k := by positivity
    have a5 := hlt j
    simp only [Close, not_and, not_le] at a1 a2
    constructor
    · by_contra hc
      exact absurd (a1 (by linarith)) (by linarith)
    · exact a2 (by linarith)
  have hfar : ∀ j ∈ J, ∀ x ∈ Icc ((j:ℝ)/k) (((j:ℝ)+1)/k), ∀ p ∈ E, 1/(k:ℝ) ≤ |x-p| := fun j hj x hx p hp => by
    have a1 := hf j hj p hp
    simp only [Close, not_and_or, not_le] at a1
    rcases a1 with a1 | a1
    · rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    · rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
  have hcov : ∀ j ∈ J, ∃ p ∈ E, Q p j := fun j hj => by
    have hne : (E.filter (· ≤ (j:ℝ)/k)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, by positivity⟩⟩
    have hp := Finset.max'_mem _ hne
    have hmax := Finset.le_max' (E.filter (· ≤ (j:ℝ)/k))
    set p := (E.filter (· ≤ (j:ℝ)/k)).max' hne
    obtain ⟨hpE, hpj⟩ := Finset.mem_filter.mp hp
    refine ⟨p, hpE, hmax 0 (Finset.mem_filter.mpr ⟨h0, by positivity⟩), lt_of_le_of_ne hpj fun he => ?_,
      disjoint_left.mpr fun e he heE => ?_⟩
    · have := hfar j hj _ ⟨le_rfl, (hlt j).le⟩ p hpE
      rw [he, sub_self, abs_zero] at this; linarith
    · rcases le_or_gt e ((j:ℝ)/k) with h2 | h2
      · exact absurd (hmax e (Finset.mem_filter.mpr ⟨heE, h2⟩)) (not_le.mpr he.1)
      · exact hf j hj e heE ⟨by linarith, he.2.le⟩
  refine (cover_sum (fun j _ => bias_nonneg (hlt j).le) hcov).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
  rcases (J.filter (Q p)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; positivity
  -- the piece to the right of p
  have hmem := Finset.max'_mem _ hne
  have hmax := Finset.le_max' (J.filter (Q p))
  set i := (J.filter (Q p)).max' hne
  obtain ⟨hiJ, hp0, hpi, hdis⟩ := Finset.mem_filter.mp hmem
  have hi1 := (hin i hiJ).2
  have hi2 := hlt i
  have hpiece := hm p (((i:ℝ)+1)/k + 1/k) hp0 (by linarith) hi1.le hdis
  have hsub : ∀ j ∈ J.filter (Q p), Icc ((j:ℝ)/k) (((j:ℝ)+1)/k) ⊆ Ioo p (((i:ℝ)+1)/k + 1/k) := fun j hj x hx => by
    have a1 := (Finset.mem_filter.mp hj).2.2.1
    have a2 : ((j:ℝ)+1)/k ≤ ((i:ℝ)+1)/k := by
      have : (j:ℝ) ≤ i := by exact_mod_cast hmax j hj
      gcongr
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hstep : ∀ j ∈ J.filter (Q p), bias f ((j:ℝ)/k) (((j:ℝ)+1)/k) ≤
      1/k * |f (((j:ℝ)+1)/k) ^ 2 - f ((j:ℝ)/k) ^ 2| := fun j hj => by
    have := mono_bin h (hlt j) (hpiece.imp (·.mono (hsub j hj)) (·.mono (hsub j hj)))
    rwa [show ((j:ℝ)+1)/k - (j:ℝ)/k = 1/k by ring] at this
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  let S : Set ℝ := {x ∈ Ioo p (((i:ℝ)+1)/k + 1/k) | ∀ q ∈ E, 1/(k:ℝ) ≤ |x-q|}
  have hS : Mono (fun x => f x ^ 2) S := by
    rcases hpiece with hp | hp
    · exact Or.inl fun a ha b hb hab => pow_le_pow_left₀ (h.nonneg a) (hp ha.1 hb.1 hab) 2
    · exact Or.inr fun a ha b hb hab => pow_le_pow_left₀ (h.nonneg b) (hp ha.1 hb.1 hab) 2
  have := changes_le (g := fun j : ℕ => f ((j:ℝ)/k) ^ 2) (x := fun j : ℕ => (j:ℝ)/k) (F := fun x => f x ^ 2)
    (S := S) (M := M) (J := J.filter (Q p)) (k := k) (fun a b hab => by
      have : (a:ℝ) ≤ b := by exact_mod_cast hab
      simp only; gcongr) ((Finset.filter_subset _ _).trans hJ) rfl hS
    (fun y hy => ⟨sq_nonneg _, far_le h hβ hD0 hD hk ⟨hp0.trans_lt hy.1.1, hy.1.2.trans hi1⟩ hy.2⟩) hM0
    (fun j hj => by
      have hjJ := (Finset.mem_filter.mp hj).1
      have a1 : (j:ℝ)/k ∈ Icc ((j:ℝ)/k) (((j:ℝ)+1)/k) := ⟨le_rfl, (hlt j).le⟩
      have a2 : ((j:ℝ)+1)/k ∈ Icc ((j:ℝ)/k) (((j:ℝ)+1)/k) := ⟨(hlt j).le, le_rfl⟩
      refine ⟨⟨hsub j hj a1, hfar j hjJ _ a1⟩, ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact ⟨hsub j hj a2, hfar j hjJ _ a2⟩)
  simpa only [Nat.cast_add, Nat.cast_one] using this

/-- **The bias from above.** -/
theorem bias_above (h : SDens f) (hβ : 0 ≤ β) (hβ1 : β < 1/2) (hD0 : 0 ≤ D) (hD : PowerBound f E β D)
    (hm : MonoOff f E) (h0 : 0 ∈ E) (h1 : 1 ∈ E) :
    ∃ A : ℝ, ∀ k : ℕ, 0 < k → evenBias f k ≤ A * (k:ℝ)^(-(1-2*β)) := by
  classical
  set C := D^2 * E.card^2 * (1 + 2/(1-2*β)) with hC
  have hb : 0 < 1-2*β := by linarith
  have hC0 : 0 ≤ C := by positivity
  refine ⟨E.card * (4*C) + E.card * (D^2 * E.card^2), fun k hk => ?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hw : (0:ℝ) < 1/k := by positivity
  have e1 : (1/(k:ℝ))^(1-2*β) = (k:ℝ)^(-(1-2*β)) := by rw [one_div, Real.inv_rpow hk'.le, Real.rpow_neg hk'.le]
  have e2 : 1/(k:ℝ) * (1/(k:ℝ))^(-(2*β)) = (k:ℝ)^(-(1-2*β)) := by
    rw [← e1, sub_eq_add_neg, Real.rpow_add hw, Real.rpow_one]
  let N (j : ℕ) : Prop := ∃ p ∈ E, Close k p j
  have hnear : ∑ j ∈ (Finset.range k).filter N, bias f ((j:ℝ)/k) (((j:ℝ)+1)/k) ≤
      E.card * (4*C) * (k:ℝ)^(-(1-2*β)) := by
    refine (cover_sum (Q := Close k) (fun j _ => bias_nonneg (edge_lt hk j).le)
      fun j hj => (Finset.mem_filter.mp hj).2).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_
    have h2 : ∀ j ∈ ((Finset.range k).filter N).filter (Close k p),
        bias f ((j:ℝ)/k) (((j:ℝ)+1)/k) ≤ C * (k:ℝ)^(-(1-2*β)) := fun j hj => by
      have hj := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have := bin_above h hβ hβ1 hD (by positivity) (edge_lt hk j) (edge_le hj)
      rwa [show ((j:ℝ)+1)/k - (j:ℝ)/k = 1/k by ring, e1] at this
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul, mul_assoc 4 C]
    have h3 : ((((Finset.range k).filter N).filter (Close k p)).card : ℝ) ≤ 4 := by
      exact_mod_cast close_card hk p _
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hfar := far_sum h hβ hD0 hD hm h0 h1 hk (J := (Finset.range k).filter fun j => ¬ N j)
    (Finset.filter_subset _ _) fun j hj p hp hc => (Finset.mem_filter.mp hj).2 ⟨p, hp, hc⟩
  have e3 : (E.card:ℝ) * (1/k * (D^2 * E.card^2 * (1/(k:ℝ))^(-(2*β)))) =
      E.card * (D^2 * E.card^2) * (k:ℝ)^(-(1-2*β)) := by rw [← e2]; ring
  rw [evenBias, ← Finset.sum_filter_add_sum_filter_not _ N, add_mul]
  rw [e3] at hfar
  exact add_le_add hnear hfar

end OracleCount.PoleRisk

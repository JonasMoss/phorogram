import MenuOrder.Place

/-! # The first place below a barrier

To the right the noise falls continuously. To the left it falls by jumps of one observation. -/

open Set
noncomputable section
namespace OracleCount.MenuOrder

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {c v β k T hi : ℝ}

/-- Somewhere between a point without P and a point with P there is a change within τ. -/
theorem change_near {P : ℝ → Prop} {a b τ : ℝ} (hab : a < b) (ha : ¬ P a) (hb : P b) (hτ : 0 < τ) :
    ∃ x y, a ≤ x ∧ x < y ∧ y ≤ b ∧ y ≤ x+τ ∧ ¬ P x ∧ P y := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ((b-a)/τ)
  have hN0 : (0:ℝ) < N := (div_pos (sub_pos.2 hab) hτ).trans hN
  let u (i : ℕ) := a + i*((b-a)/N)
  have hs : 0 < (b-a)/N := div_pos (sub_pos.2 hab) hN0
  have ex : ∃ i, P (u i) := ⟨N, by
    have : u N = b := by simp only [u]; field_simp; ring
    rwa [this]⟩
  have h1 := Nat.find_spec ex
  have h2 : Nat.find ex ≤ N := Nat.find_min' ex (by
    have : u N = b := by simp only [u]; field_simp; ring
    rwa [this])
  rcases h3 : Nat.find ex with _ | i
  · rw [h3] at h1; simp [u] at h1; exact (ha h1).elim
  · rw [h3] at h1 h2
    have h4 := Nat.find_min ex (m := i) (by omega)
    have e : u (i+1) = u i + (b-a)/N := by simp only [u]; push_cast; ring
    refine ⟨u i, u (i+1), ?_, by linarith, ?_, ?_, h4, h1⟩
    · have : 0 ≤ (i:ℝ)*((b-a)/N) := by positivity
      simp only [u]; linarith
    · have : ((i+1:ℕ):ℝ)*((b-a)/N) ≤ N*((b-a)/N) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hs.le
      have e2 : (N:ℝ)*((b-a)/N) = b-a := by field_simp
      simp only [u]; linarith
    · rw [e]
      have : (b-a)/N ≤ τ := by
        rw [div_le_iff₀ hN0]; rw [div_lt_iff₀ hτ] at hN; linarith
      linarith

/-- Observations are apart. -/
theorem apart (hX : Function.Injective X) : ∃ τ > 0, ∀ i j, i ≠ j → τ < |X i - X j| := by
  classical
  let F := (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2)
  rcases F.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun i j hij => ?_⟩
    have : (i,j) ∈ F := by simp [F, hij]
    rw [h] at this; simp at this
  · obtain ⟨p, hp, hm⟩ := F.exists_min_image (fun p => |X p.1 - X p.2|) h
    have hp' : p.1 ≠ p.2 := by simpa [F] using hp
    have h0 : 0 < |X p.1 - X p.2| := abs_pos.2 (sub_ne_zero.2 (hX.ne hp'))
    exact ⟨|X p.1 - X p.2|/2, by linarith, fun i j hij => by
      have := hm (i,j) (by simp [F, hij])
      simp only at this; linarith⟩

theorem mass_one {τ : ℝ} (h : ∀ i j, i ≠ j → τ < |X i - X j|)
    {a b : ℝ} (hab : b ≤ a+τ) : sampleMass X a b ≤ 1/n := by
  rw [sampleMass_card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  norm_cast
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  by_contra hij
  have h1 := h i j hij
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ico] at hi hj
  have : |X i - X j| ≤ τ := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- The noise of the sample satisfies `Cross`. -/
theorem noise_cross (hD : Dens f g) (hX : Function.Injective X) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hv : 0 < v) (hβ : β ≠ 0) (hk : 0 < k)
    (hup : ∀ s, |s| ≤ 1 → f (c+k*s) ≤ hi) {h : ℝ} (hh : 0 < h) :
    Cross (noise f X T c v β k) h 0 (v^2/|β|/T) := by
  have hb : 0 < |β| := abs_pos.2 hβ
  have hl : 0 < v^2/|β| := by positivity
  obtain ⟨τ, hτ, hap⟩ := apart hX
  have hhi : 0 ≤ hi := (hD.nonneg _).trans (hup 0 (by simp))
  have inc {a b : ℝ} (hab : a ≤ b) : noise f X T c v β k b - noise f X T c v β k a =
      v^2/|β| * (T^2*(sampleMass X (c+k*a) (c+k*b) - (prim f (c+k*b) - prim f (c+k*a)))) := by
    have : c+k*a ≤ c+k*b := by have := mul_le_mul_of_nonneg_left hab hk.le; linarith
    rw [noise, noise, ← mul_sub, ← discr_mass this]; rfl
  have mass_nn (a b : ℝ) : 0 ≤ sampleMass X a b := by
    rw [sampleMass_card]; positivity
  have rate {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      0 ≤ prim f (c+k*b) - prim f (c+k*a) ∧ prim f (c+k*b) - prim f (c+k*a) ≤ hi*(k*(b-a)) := by
    have hle : c+k*a ≤ c+k*b := by have := mul_le_mul_of_nonneg_left hab hk.le; linarith
    refine ⟨sub_nonneg.2 (hD.mono hle), ?_⟩
    rw [prim_sub hD.cont]
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle (hD.cont.intervalIntegrable _ _)
      (intervalIntegrable_const (c := hi)) fun x hx => by
        have e : c+k*((x-c)/k) = x := by field_simp; ring
        rw [← e]
        refine hup _ (abs_le.2 ⟨?_, ?_⟩)
        · rw [le_div_iff₀ hk]
          have := mul_le_mul_of_nonneg_left ha hk.le
          linarith [hx.1]
        · rw [div_le_iff₀ hk]
          have := mul_le_mul_of_nonneg_left hb hk.le
          linarith [hx.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  constructor
  · intro a e ha he hae hdrop
    have ha := abs_le.1 ha
    have he := abs_le.1 he
    let δ := h/(v^2/|β| *T^2*(hi*k)+1)
    have hden : 0 < v^2/|β| *T^2*(hi*k)+1 := by positivity
    have hδ : 0 < δ := by positivity
    obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := change_near
      (P := fun s => h + 10^7*(s-a) ≤ noise f X T c v β k a - noise f X T c v β k s) hae
      (by simp only [sub_self, mul_zero, add_zero, not_le]; exact hh) hdrop hδ
    refine ⟨y, by linarith, h3, h6, ?_⟩
    have i1 := inc h2.le
    have i2 := (rate (by linarith) h2.le (by linarith)).2
    have i3 := mass_nn (c+k*x) (c+k*y)
    have i4 : v^2/|β| * (T^2*(hi*(k*(y-x)))) ≤ h := by
      have : v^2/|β| *T^2*(hi*k)*(y-x) ≤ v^2/|β| *T^2*(hi*k)*δ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e1 : (v^2/|β| *T^2*(hi*k)+1)*δ = h := by simp only [δ]; field_simp
      linarith
    have i5 : -(v^2/|β| * (T^2*(hi*(k*(y-x))))) ≤ v^2/|β| *
        (T^2*(sampleMass X (c+k*x) (c+k*y) - (prim f (c+k*y) - prim f (c+k*x)))) := by
      rw [← mul_neg, ← mul_neg]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        hl.le
    simp only [not_le] at h5
    linarith
  · intro a e ha he hae hdrop
    have ha := abs_le.1 ha
    have he := abs_le.1 he
    obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := change_near (a := -a) (b := -e) (τ := τ/k)
      (P := fun s => h + 10^7*(a-(-s)) ≤ noise f X T c v β k a - noise f X T c v β k (-s))
      (by linarith)
      (by simp only [neg_neg, sub_self, mul_zero, add_zero, not_le]; exact hh)
      (by simpa only [neg_neg] using hdrop) (by positivity)
    refine ⟨-y, by linarith, by linarith, h6, ?_⟩
    have i1 := inc (show -y ≤ -x by linarith)
    have i2 := (rate (show -1 ≤ -y by linarith) (show -y ≤ -x by linarith) (by linarith)).1
    have i3 := mass_one hap (a := c+k*(-y)) (b := c+k*(-x)) (by
      have := mul_le_mul_of_nonneg_left h4 hk.le
      rw [mul_add, mul_div_cancel₀ _ hk.ne'] at this
      linarith)
    have i4 : v^2/|β| * (T^2*(sampleMass X (c+k*(-y)) (c+k*(-x)) -
        (prim f (c+k*(-x)) - prim f (c+k*(-y))))) ≤ v^2/|β| * (T^2*(1/n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hl.le
    have i5 : v^2/|β| * (T^2*(1/n)) = v^2/|β|/T := by rw [hn]; field_simp
    simp only [not_le] at h5
    linarith

end OracleCount.MenuOrder

module

public import PhiFinite.LongMax

/-! # Long bins are rare

Lemma 2a in `oracle/notes/phi-law-finite.md` (`long_bin`). The event is simpler than in the note.
Outside of it, W differs from its value near n by at most ε(mΛ)² at distance at most mΛ, for all
m ≥ 1 (`far`, `far_prob`). So the path is close to the chord of a long bin, for every path at
distance at most 2 from W, and a cut near the middle of the bin saves much (`cut_saving`). -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (gaussLaw_comp)

/-! ### The path at both sides of a point -/

/-- The walk moves by more than t in at most R steps from p, to the right or to the left. -/
def far (p R : ℕ) (t : ℝ) : Set (ℕ → ℝ) :=
  {g | ∃ x, x ≤ p + R ∧ p ≤ x + R ∧ t < |psum g x - psum g p|}

theorem far_measurable (p R : ℕ) (t : ℝ) : MeasurableSet (far p R t) := by
  have e : far p R t = ⋃ x, ⋃ _ : x ≤ p + R, ⋃ _ : p ≤ x + R,
      {g | t < |psum g x - psum g p|} := by
    ext g; simp only [far, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const ((psum_measurable x).sub (psum_measurable p)).norm

theorem max_measurable (R : ℕ) (t : ℝ) :
    MeasurableSet {g : ℕ → ℝ | ∃ d ≤ R, t < |psum g d|} := by
  have e : {g : ℕ → ℝ | ∃ d ≤ R, t < |psum g d|} = ⋃ d, ⋃ _ : d ≤ R, {g | t < |psum g d|} := by
    ext g; simp
  rw [e]
  exact MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (psum_measurable d).norm

/-- The probability of an event for a permuted walk. -/
theorem perm_prob {σ : ℕ → ℕ} (h : Function.Injective σ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    gaussLaw.real {g | (fun l => g (σ l)) ∈ A} = gaussLaw.real A :=
  SharpCount.Mesh.comp_prob h hA

theorem far_prob {t : ℝ} (ht : 0 ≤ t) (p R : ℕ) :
    gaussLaw.real (far p R t) ≤ 8 * Real.exp (-t^2/(2*R)) := by
  classical
  set A : Set (ℕ → ℝ) := {g | ∃ d ≤ R, t < |psum g d|}
  have hA : MeasurableSet A := max_measurable R t
  let σ (l : ℕ) : ℕ := if l < p then p-1-l else l
  have hσ : Function.Injective σ := by
    intro a b h
    simp only [σ] at h
    split_ifs at h <;> omega
  have h1 : far p R t ⊆ {g | (fun l => g (p+l)) ∈ A} ∪ {g | (fun l => g (σ l)) ∈ A} := by
    rintro g ⟨x, hx1, hx2, h⟩
    rcases le_total p x with hp | hp
    · refine .inl ⟨x-p, by omega, ?_⟩
      rw [psum_sub g hp, Finset.sum_Ico_eq_sum_range] at h
      exact h
    · refine .inr ⟨p-x, by omega, ?_⟩
      have e : psum (fun l => g (σ l)) (p-x) = psum g p - psum g x := by
        rw [psum_sub g hp, Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_range] at hl
        have h1 : l < p := by omega
        simp only [σ, ite_eq_left h1]
        congr 1
        omega
      rw [e, abs_sub_comm]; exact h
  have h2 := (measureReal_mono (μ := gaussLaw) h1).trans (measureReal_union_le _ _)
  rw [perm_prob (add_right_injective p) hA, perm_prob hσ hA] at h2
  have h3 := walk_max ht R
  change gaussLaw.real A ≤ _ at h3
  linarith

/-! ### The cut near the middle -/

/-- What the insertion of q saves, by the height y of the path over the chord. -/
theorem saving_eq {δ : ℝ} (hδ : 0 < δ) (h : ℕ → ℝ) {i q j : ℕ} (h1 : i < q) (h2 : q < j) :
    let U := δ * ((q:ℝ) - i)
    let V := δ * ((j:ℝ) - q)
    saving δ h i q j = U*V*(U+V)/4 -
      ((V*(h q - h i) - U*(h j - h q))/(U+V))^2 * ((U+V)/(U*V)) := by
  intro U V
  have hU : 0 < U := mul_pos hδ (len_pos h1)
  have hV : 0 < V := mul_pos hδ (len_pos h2)
  have e1 : δ * ((j:ℝ) - i) = U + V := by simp only [U, V]; ring
  have e2 : h j - h i = (h q - h i) + (h j - h q) := by ring
  simp only [saving]
  rw [e1, e2]
  change (U+V)^3/12 + _ - (U^3/12 + _/U) - (V^3/12 + _/V) = _
  field_simp
  ring

/-- If the path is close to the chord, the cut saves more than 1 + L. -/
theorem cut_saving {U V A B D L : ℝ} (hU : 0 < U) (hV : 0 < V) (hL : L = U + V) (hL1 : 20 ≤ L)
    (hUV : L^2/8 ≤ U*V) (hA : |A| ≤ D) (hB : |B| ≤ D) (hD : D ≤ L^2/50) :
    1 + L < U*V*(U+V)/4 - ((V*A - U*B)/(U+V))^2 * ((U+V)/(U*V)) := by
  rw [← hL]
  have hL0 : 0 < L := by linarith
  have h1 : |(V*A - U*B)/L| ≤ L^2/50 := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    calc |V*A - U*B| ≤ |V*A| + |U*B| := abs_sub _ _
      _ = V*|A| + U*|B| := by rw [abs_mul, abs_mul, abs_of_pos hV, abs_of_pos hU]
      _ ≤ V*(L^2/50) + U*(L^2/50) := by gcongr <;> linarith
      _ = L^2/50*L := by rw [hL]; ring
  have h2 : ((V*A - U*B)/L)^2 ≤ (L^2/50)^2 := by
    rw [← sq_abs]; gcongr
  have h3 : L/(U*V) ≤ 8/L := by
    rw [div_le_div_iff₀ (by positivity) hL0]; linarith
  have h4 : ((V*A - U*B)/L)^2 * (L/(U*V)) ≤ (L^2/50)^2*(8/L) := by gcongr
  have h5 : (L^2/50)^2*(8/L) = 2/625*L^3 := by field_simp; norm_num
  have h6 : L^3/32 ≤ U*V*L/4 := by
    calc L^3/32 = L^2/8*L/4 := by ring
      _ ≤ _ := by gcongr
  have h7 : 400*L ≤ L^3 := by
    calc 400*L = 20^2*L := by norm_num
      _ ≤ L^2*L := by gcongr
      _ = _ := by ring
  linarith

/-- **Lemma 2a.** One event for all paths at distance at most 2 from W, and for all their long bins
that meet [n, n+1]. -/
theorem long_bin : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (Λ δ : ℝ) (M n : ℕ), K ≤ Λ → 0 < δ → δ ≤ 1/K →
    Even M → ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussLaw.real E ≤ K * Real.exp (-c * Λ^3) ∧
      ∀ g ∉ E, ∀ h : ℕ → ℝ, (∀ k ≤ M, |h k - √δ * psum g k| ≤ 2) →
        ∀ i j : ℕ, i < j → j ≤ M → Λ ≤ δ * ((j:ℝ) - i) → δ * i ≤ n + 1 → (n:ℝ) ≤ δ * j →
          ∃ q, Even q ∧ i < q ∧ q < j ∧ 1 + δ * ((j:ℝ) - i) < saving δ h i q j := by
  refine ⟨200, (1/1800)^2/2, by norm_num, by norm_num, fun Λ δ M n hΛ hδ hδ1 _ => ?_⟩
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hrδ : √δ^2 = δ := Real.sq_sqrt hδ.le
  have hΛ0 : 0 < Λ := by linarith
  set c : ℝ := (1/1800)^2/2 with hc
  obtain ⟨p, hp⟩ : ∃ p, p = ⌈n/δ⌉₊ := ⟨_, rfl⟩
  have p1 : (n:ℝ) ≤ δ*p := by
    have := Nat.le_ceil ((n:ℝ)/δ)
    rw [← hp, div_le_iff₀ hδ] at this; linarith
  have p2 : δ*p < n + δ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)/δ by positivity)
    rw [← hp] at this
    have h1 := mul_lt_mul_of_pos_left this hδ
    rwa [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h1
  -- the event at the distance mΛ
  let R (m : ℕ) : ℕ := ⌊m*Λ/δ⌋₊
  let t (m : ℕ) : ℝ := (m*Λ)^2/1800/√δ
  let E : Set (ℕ → ℝ) := ⋃ m : ℕ, far p (R (m+1)) (t (m+1))
  set r := Real.exp (-(c*Λ^3))
  have hx : 1 ≤ c*Λ^3 := by
    calc (1:ℝ) ≤ c*200^3 := by rw [hc]; norm_num
      _ ≤ _ := by gcongr
  have hr2 : r ≤ 1/2 := by
    have h1 : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_neg_one_lt_half]
  have hr0 : 0 < r := Real.exp_pos _
  have one (m : ℕ) : gaussLaw.real (far p (R (m+1)) (t (m+1))) ≤ 8*r*r^m := by
    have ht : 0 ≤ t (m+1) := by positivity
    have hz : 0 < ((m+1:ℕ):ℝ)*Λ := by positivity
    have hz1 : Λ ≤ ((m+1:ℕ):ℝ)*Λ :=
      le_mul_of_one_le_left hΛ0.le (by exact_mod_cast Nat.succ_pos m)
    have hR1 : 1 ≤ R (m+1) := by
      refine Nat.le_floor ?_
      rw [Nat.cast_one, one_le_div hδ]; linarith
    have hR0 : (0:ℝ) < R (m+1) := by exact_mod_cast hR1
    have hR2 : (R (m+1) : ℝ) ≤ ((m+1:ℕ):ℝ)*Λ/δ := Nat.floor_le (by positivity)
    have h1 : c*(((m+1:ℕ):ℝ)*Λ)^3 ≤ t (m+1)^2/(2*R (m+1)) := by
      calc c*(((m+1:ℕ):ℝ)*Λ)^3 = t (m+1)^2/(2*(((m+1:ℕ):ℝ)*Λ/δ)) := by
            simp only [t]
            rw [div_pow _ (√δ), hrδ, hc]; field_simp
        _ ≤ _ := by gcongr
    have h2 : (m+1:ℕ)*(c*Λ^3) ≤ c*(((m+1:ℕ):ℝ)*Λ)^3 := by
      have h3 : ((m+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ)^3 :=
        le_self_pow₀ (by exact_mod_cast Nat.succ_pos m) (by norm_num)
      calc ((m+1:ℕ):ℝ)*(c*Λ^3) ≤ ((m+1:ℕ):ℝ)^3*(c*Λ^3) := by gcongr
        _ = _ := by ring
    refine (far_prob ht p _).trans ?_
    rw [mul_assoc, ← pow_succ', ← Real.exp_natCast_mul, neg_div]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [mul_neg]
    exact neg_le_neg (h2.trans h1)
  refine ⟨E, MeasurableSet.iUnion fun m => far_measurable _ _ _, ?_, ?_⟩
  · have hs : Summable fun m : ℕ => 8*r*r^m :=
      (summable_geometric_of_lt_one hr0.le (by linarith)).mul_left _
    have h1 : gaussLaw E ≤ ENNReal.ofReal (16*r) := by
      calc gaussLaw E ≤ ∑' m, gaussLaw (far p (R (m+1)) (t (m+1))) := measure_iUnion_le _
        _ ≤ ∑' m, ENNReal.ofReal (8*r*r^m) := tsum_le_tsum fun m => by
            rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (one m)
        _ = ENNReal.ofReal (∑' m, 8*r*r^m) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs).symm
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le (by linarith)]
            have h2 : (1-r)⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
            calc 8*r*(1-r)⁻¹ ≤ 8*r*2 := by gcongr
              _ = _ := by ring
    have h2 : gaussLaw.real E ≤ 16*r := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    rw [neg_mul]
    change _ ≤ 200*r
    linarith
  · intro g hg h hh i j hij hjM hL hi hj
    have hn := len_pos hij
    obtain ⟨L, hLe⟩ : ∃ L, L = δ*((j:ℝ) - i) := ⟨_, rfl⟩
    rw [← hLe] at hL ⊢
    have hL0 : 200 ≤ L := hΛ.trans hL
    -- all points of the bin are close to p
    have near (x : ℕ) (hx1 : i ≤ x) (hx2 : x ≤ j) : |√δ*psum g x - √δ*psum g p| ≤ L^2/200 := by
      obtain ⟨m, hm⟩ : ∃ m, m = ⌈2*L/Λ⌉₊ := ⟨_, rfl⟩
      have m1 : 2*L ≤ m*Λ := by
        have := Nat.le_ceil (2*L/Λ)
        rwa [← hm, div_le_iff₀ hΛ0] at this
      have m2 : m*Λ ≤ 3*L := by
        have := (Nat.ceil_lt_add_one (show 0 ≤ 2*L/Λ by positivity)).le
        rw [← hm] at this
        have h1 := mul_le_mul_of_nonneg_right this hΛ0.le
        rw [add_mul, div_mul_cancel₀ _ hΛ0.ne'] at h1; linarith
      have m0 : 0 < m := by
        rw [hm]; exact Nat.ceil_pos.2 (by positivity)
      have hx1' : δ*i ≤ δ*x := mul_le_mul_of_nonneg_left (by exact_mod_cast hx1) hδ.le
      have hx2' : δ*x ≤ δ*j := mul_le_mul_of_nonneg_left (by exact_mod_cast hx2) hδ.le
      have hLe' : L = δ*j - δ*i := by rw [hLe]; ring
      have r1 : x ≤ p + R m := by
        rcases le_total x p with h1 | h1
        · omega
        have h2 : x - p ≤ R m := Nat.le_floor (by
          rw [Nat.cast_sub h1, le_div_iff₀ hδ]; linarith)
        omega
      have r2 : p ≤ x + R m := by
        rcases le_total p x with h1 | h1
        · omega
        have h2 : p - x ≤ R m := Nat.le_floor (by
          rw [Nat.cast_sub h1, le_div_iff₀ hδ]; linarith)
        omega
      have h1 : |psum g x - psum g p| ≤ t m := by
        by_contra! h2
        refine hg (mem_iUnion.2 ⟨m-1, ?_⟩)
        rw [Nat.sub_add_cancel m0]
        exact ⟨x, r1, r2, h2⟩
      rw [← mul_sub, abs_mul, abs_of_pos hr]
      calc √δ*|psum g x - psum g p| ≤ √δ*t m := by gcongr
        _ = (m*Λ)^2/1800 := by simp only [t]; field_simp
        _ ≤ (3*L)^2/1800 := by gcongr
        _ = _ := by ring
    have pair (x y : ℕ) (hx1 : i ≤ x) (hx2 : x ≤ j) (hy1 : i ≤ y) (hy2 : y ≤ j) :
        |h x - h y| ≤ 4 + L^2/100 := by
      have a1 := abs_le.1 (near x hx1 hx2)
      have a2 := abs_le.1 (near y hy1 hy2)
      have a3 := abs_le.1 (hh x (hx2.trans hjM))
      have a4 := abs_le.1 (hh y (hy2.trans hjM))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    -- the number of cells is large
    have hn1 : 200 ≤ (j:ℝ) - i := by
      have h1 : δ*((j:ℝ)-i) ≤ 1/200*((j:ℝ)-i) := mul_le_mul_of_nonneg_right hδ1 hn.le
      linarith
    have hn2 : i + 200 ≤ j := by
      have : (i:ℝ) + 200 ≤ j := by linarith
      exact_mod_cast this
    obtain ⟨q, hq⟩ : ∃ q, q = 2*((i+j)/4) := ⟨_, rfl⟩
    have q1 : i < q := by omega
    have q2 : q < j := by omega
    refine ⟨q, hq ▸ even_two_mul _, q1, q2, ?_⟩
    rw [saving_eq hδ h q1 q2]
    have q3 : ((j:ℝ)-i)/4 ≤ (q:ℝ) - i := by
      have : j + 3*i ≤ 4*q := by omega
      have : (j:ℝ) + 3*i ≤ 4*q := by exact_mod_cast this
      linarith
    have q4 : ((j:ℝ)-i)/2 ≤ (j:ℝ) - q := by
      have : 2*q ≤ i + j := by omega
      have : 2*(q:ℝ) ≤ i + j := by exact_mod_cast this
      linarith
    refine cut_saving (D := 4 + L^2/100) (mul_pos hδ (len_pos q1)) (mul_pos hδ (len_pos q2))
      (by rw [hLe]; ring) (by linarith) ?_ (pair q i q1.le q2.le le_rfl hij.le)
      (pair j q hij.le le_rfl q1.le q2.le) (by nlinarith)
    calc L^2/8 = (δ*(((j:ℝ)-i)/4))*(δ*(((j:ℝ)-i)/2)) := by rw [hLe]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left q3 hδ.le) (mul_le_mul_of_nonneg_left q4 hδ.le)
        (by positivity) (mul_pos hδ (len_pos q1)).le

end OracleCount.PhiFinite

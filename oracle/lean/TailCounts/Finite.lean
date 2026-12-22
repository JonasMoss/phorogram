module

public import TailCounts.Chains

/-! # A bound at fixed sample size -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {n N : ℕ} {f : ℝ → ℝ} {κ ξ x₁ : ℝ}

/-- Integers with pairwise differences at most D number at most D+1. -/
theorem card_le_of_diff {S : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → (j : ℝ) - i ≤ D) : (S.card : ℝ) ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  have hsub : S ⊆ Finset.Icc (S.min' hne) (S.min' hne + ⌊D⌋₊) := by
    intro j hj
    refine Finset.mem_Icc.mpr ⟨S.min'_le j hj, ?_⟩
    rcases (S.min'_le j hj).eq_or_lt with h' | h'
    · omega
    · have := h _ (S.min'_mem hne) j hj h'
      have : j - S.min' hne ≤ ⌊D⌋₊ := Nat.le_floor (by rw [Nat.cast_sub h'.le]; exact this)
      omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  have h2 : (S.card : ℝ) ≤ (⌊D⌋₊ + 1 : ℕ) := by exact_mod_cast (by omega : S.card ≤ ⌊D⌋₊ + 1)
  push_cast at h2
  linarith [Nat.floor_le hD]

/-- A point lies in few of the windows up to expected count R around centres 6K apart. -/
theorem window_overlap (hf : SquareDensity f) {K R : ℝ} (hK : 0 < K) (hR : 0 ≤ R) {q : ℝ → ℝ}
    (hq : IsQuantile f n ξ (6 * K * N) q) {W : ℕ → Set ℝ}
    (hW : ∀ i < N, ∀ y ∈ W i, (q (6 * K * i) ≤ y ∧ n * mass f (q (6 * K * i)) y ≤ R) ∨
      (y < q (6 * K * i) ∧ n * mass f y (q (6 * K * i)) ≤ R)) (y : ℝ) :
    ∑ i ∈ Finset.range N, (W i).indicator (fun _ => (1 : ℝ)) y ≤ R / (3 * K) + 1 := by
  classical
  have e : ∑ i ∈ Finset.range N, (W i).indicator (fun _ => (1 : ℝ)) y =
      (((Finset.range N).filter fun i => y ∈ W i).card : ℝ) := by
    simp [indicator]
  rw [e]
  refine card_le_of_diff (by positivity) fun i hi j hj hij => ?_
  obtain ⟨hiN, hi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjN, hj⟩ := Finset.mem_filter.mp hj
  have hjN' := Finset.mem_range.mp hjN
  have hiR : (i : ℝ) < j := by exact_mod_cast hij
  have hlt : 6 * K * (i : ℝ) < 6 * K * j := mul_lt_mul_of_pos_left hiR (by positivity)
  have hle : 6 * K * (j : ℝ) ≤ 6 * K * N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hjN'.le) (by positivity)
  have hm := hq.mass hf (by positivity) hlt hle
  have hql := hq.lt hf (by positivity) hlt hle
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : n * mass f (q (6 * K * i)) (q (6 * K * j)) ≤ 2 * R := by
    rcases hW i (Finset.mem_range.mp hiN) y hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hW j hjN' y hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := mul_le_mul_of_nonneg_left (hf.mass_mono (le_refl (q (6 * K * i))) h3) hnR
      linarith
    · have := hf.mass_split h1 h3.le
      rw [← this, mul_add]; linarith
    · linarith
    · have := mul_le_mul_of_nonneg_left (hf.mass_mono h1.le (le_refl (q (6 * K * j)))) hnR
      linarith
  rw [hm] at key
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem SquareDensity.exists_quantile (hf : SquareDensity f) (hn : 0 < n) {T : ℝ}
    (hT : T < n * ∫ s in Ici ξ, f s) : ∃ q, IsQuantile f n ξ T q := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have (t : ℝ) (ht : 0 ≤ t) (hT' : t ≤ T) : ∃ r ≥ ξ, n * mass f ξ r = t := by
    obtain ⟨r, hr, he⟩ := hf.exists_right (x := ξ) (t := t / n) (by positivity)
      (by rw [div_lt_iff₀' hnR]; exact hT'.trans_lt hT)
    exact ⟨r, hr, by rw [he]; field_simp⟩
  choose! q h1 h2 using this
  exact ⟨q, fun t h h' => ⟨h1 t h h', h2 t h h'⟩⟩

/-- **Lower bound at fixed n.** N centres 6K apart in expected count, K = 1.01κ, fit into the tail.
Outside an event of small probability every fit within τ of the infimum has at least N/2
occupied bins. The tolerance τ > 0 does not depend on the sample. J is a free truncation level. -/
theorem occupied_prob (hf : SquareDensity f) (hs : TailShape f x₁) (hn : 0 < n) (hN : 0 < N)
    (hκ : 8080000 ≤ κ) (hm0 : 0 < mass f 0 1) (hξ₁ : x₁ ≤ ξ) (hξ : 1 + 20 / mass f 0 1 ^ 4 ≤ ξ)
    (hT : 6 * (101 / 100 * κ) * N < n * ∫ s in Ici ξ, f s)
    (h3 : ∀ x ≥ ξ, n * mass f x (3 * x) < 101 / 100 * κ) :
    ∃ τ > 0, ∀ J : ℕ, sampleLaw n (tailLaw f)
      {X | ∃ B, LineNear f X τ B ∧ (occupied X B : ℝ) < N / 2} ≤
      ENNReal.ofReal (4040000 / scale κ J) +
        ENNReal.ofReal (256 * (scale κ J / (3 * (101 / 100 * κ)) + 1) * J * scale κ J / N) +
        ENNReal.ofReal (1020100 / (n * mass f 0 1)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ0 : 0 < κ := by linarith
  have hprob := hf.prob
  set K := 101 / 100 * κ
  have hK : 0 < K := by positivity
  set m := mass f 0 1 with hm
  have hξ0 : 0 < ξ := by
    have : 0 < 20 / m ^ 4 := by positivity
    linarith
  obtain ⟨q, hq⟩ := hf.exists_quantile hn hT
  have hqi (i : ℕ) (hi : i ≤ N) := hq (6 * K * i) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity))
  choose A hA using fun i : ℕ => hf.exists_isChain hn hκ0 (q (6 * K * i))
  obtain ⟨A₀, hA₀⟩ := hf.exists_isChain hn (show 0 < n * m / (101 / 100) by positivity) 1
  let b : ℕ → ℝ := fun i => min (q (6 * K * i) / 2) (K / (n * (f (q (6 * K * i) / 2) + 1))) *
        f (q (6 * K * i)) ^ 2 / 100
  have hb (i : ℕ) (hi : i ∈ Finset.range N) : 0 < b i := by
    have hi' := Finset.mem_range.mp hi
    have hx := hξ0.trans_le (hqi i hi'.le).1
    have hlt : 6 * K * (i : ℝ) < 6 * K * (i + 1 : ℕ) := by push_cast; linarith
    have hle : 6 * K * ((i + 1 : ℕ) : ℝ) ≤ 6 * K * N :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hi') (by positivity)
    have hmass := hq.mass hf (by positivity) hlt hle
    have hql := hq.lt hf (by positivity) hlt hle
    have hfx : 0 < f (q (6 * K * i)) := by
      by_contra! h0
      have h1 : mass f (q (6 * K * i)) (q (6 * K * (i + 1 : ℕ))) ≤ 0 * _ :=
        mass_le_of_le hf.integrable hql.le fun t ht =>
          (hs.anti hx (hx.trans_le ht.1) ht.1).trans h0
      push_cast at h1 hmass
      nlinarith
    have := hf.nonneg (q (6 * K * i) / 2)
    exact div_pos (mul_pos (lt_min (by linarith) (by positivity)) (by positivity)) (by norm_num)
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range N, τ < b i :=
    (eventually_all_finset _).mpr fun i hi => by
      filter_upwards [Ioo_mem_nhdsGT (hb i hi)] with τ hτ using hτ.2
  obtain ⟨τ, hτb, hτ⟩ := (hev.and (Ioo_mem_nhdsGT (show 0 < m ^ 4 / 20 by positivity))).exists
  refine ⟨τ, hτ.1, fun J => ?_⟩
  have hgood := many_good (n := n) (tailLaw f) hκ (A := A) (fun i => (hA i).meas)
    (fun i => (hA i).mean) J hN (window_overlap hf hK (scale_pos hκ0 J).le hq (fun i _ y hy => by
      simp only [mem_iUnion] at hy
      obtain ⟨j, hj, s, hy⟩ := hy
      have hle := scale_mono hκ0 (Finset.mem_range.mp hj).le
      exact ((hA i).window s j y hy).imp (fun h => ⟨h.1, h.2.trans hle⟩)
        (fun h => ⟨h.1, h.2.trans hle⟩)))
  have hanchor := fails_tail_prob (n := n) (tailLaw f)
    (show 0 < n * m / (101 / 100) by positivity) hA₀.meas hA₀.mean 0
  refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans
    (add_le_add hgood (hanchor.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))))
  · by_contra hn'
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn'
    obtain ⟨hcount, ha⟩ := hn'
    obtain ⟨B, hB, hocc⟩ := hX
    have hacc₁ : Accurate f X (n * m) 1 := by
      have := hA₀.accurate X fun ⟨j, hj⟩ => ha (mem_iUnion.mpr ⟨j, by rwa [zero_add]⟩)
      rwa [show 101 / 100 * (n * m / (101 / 100)) = n * m by ring] at this
    have hacc : ∀ l ≤ 0, |sampleMass X l 1 - mass f l 1| ≤ mass f l 1 / 20 := fun l hl =>
      hacc₁.left l (by linarith) (mul_le_mul_of_nonneg_left (hf.mass_mono hl le_rfl) hnR.le)
    let S := (Finset.range N).filter fun i => X ∉ badCentre (tailLaw f) κ (A i) n
    have hcard : (N : ℝ) ≤ S.card +
        ∑ i ∈ Finset.range N, (badCentre (tailLaw f) κ (A i) n).indicator (fun _ => (1 : ℝ)) X := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range N)
        (fun i => X ∈ badCentre (tailLaw f) κ (A i) n)
      have h2 : ∑ i ∈ Finset.range N, (badCentre (tailLaw f) κ (A i) n).indicator
          (fun _ => (1 : ℝ)) X =
          (((Finset.range N).filter fun i => X ∈ badCentre (tailLaw f) κ (A i) n).card : ℝ) := by
        simp [indicator]
      rw [h2, ← Nat.cast_add, Nat.cast_le]
      rw [Finset.card_range] at h1
      simp only [S]
      omega
    have hle := hB.card_le_occupied hf hs hn hK hm hm0 hacc hξ₁ hξ hq h3 hτ.2.le S fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      exact ⟨Finset.mem_range.mp h1, (hA i).accurate X h2, hτb i h1⟩
    have hle' : (S.card : ℝ) ≤ occupied X B := by exact_mod_cast hle
    linarith
  · simp only [scale, pow_zero, mul_one]
    field_simp; norm_num

end OracleCount

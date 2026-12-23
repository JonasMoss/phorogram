module

public import PhiFinite.ClusterGood
public import PhiFinite.ClusterOpp

/-! # The bad event is rare

Stage 4 of `oracle/notes/phi-law-finite.md`, the event of section 7 outside which few heights have
a cluster.

* `irr_prob`: one coarse cell with an irregular scale.
* `bad_prob`: the probability that a path is not `GoodPath`. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ Y τ d σ κ R Λ μ θ h : ℝ} {X w n m J N M i p q j : ℕ} {b g : ℕ → ℝ}

/-- One cell, one scale. -/
theorem irr_prob : ∃ K : ℝ, 0 < K ∧ ∀ (m u J J₁ J₂ : ℕ) (μ H κ : ℝ), 0 < m → 1 ≤ J → m*J ≤ u →
    0 ≤ μ → μ*√J ≤ 1 → 1 ≤ H → 0 < κ → 1 ≤ J₁ → J₁ ≤ κ*H^2 → 1 ≤ J₂ → H^2/κ ≤ J₂ → 2*J₁ ≤ J →
    2*J₂ ≤ J → gaussLaw.real (Irr m u J J₁ J₂ μ H) ≤ K/J*(√κ^3 + 1/H) := by
  obtain ⟨K₁, hK₁, h1⟩ := cell_big
  obtain ⟨K₂, hK₂, h2⟩ := cell_deep_both
  obtain ⟨K₃, hK₃, h3⟩ := cell_flat_both
  refine ⟨K₁ + 2*K₂ + 1024*K₃, by positivity, fun m u J J₁ J₂ μ H κ hm hJ hu hμ0 hμ hH hκ a1 a2 a3
    a4 a5 a6 => ?_⟩
  have hH0 : 0 < H := by linarith
  have hJ0 : (0:ℝ) < J := Nat.cast_pos.2 (by omega)
  have b1 := h1 m u J μ (-1) (-1) H hm hJ hu hμ0 hμ (.inr rfl) (.inr rfl) hH0.le
  obtain ⟨b2, b3⟩ := h2 m u J J₁ μ (-1) (-1) H hm hJ hu hμ0 hμ (.inr rfl) (.inr rfl) a1 a5 hH0
  obtain ⟨b4, b5⟩ := h3 m u J J₂ μ (-1) (-1) (7*H) hm hJ hu hμ0 hμ (.inr rfl) (.inr rfl) a3 a6
    (by positivity)
  have hs : 0 < √κ := Real.sqrt_pos.2 hκ
  have c1 : √J₁/H ≤ √κ := by
    rw [div_le_iff₀ hH0]
    calc √J₁ ≤ √(κ*H^2) := Real.sqrt_le_sqrt a2
      _ = √κ*H := by rw [Real.sqrt_mul hκ.le, Real.sqrt_sq hH0.le]
  have c2 : (1+7*H)/√J₂ ≤ 8*√κ := by
    have k1 : H/√κ ≤ √J₂ := by
      calc H/√κ = √(H^2/κ) := by rw [Real.sqrt_div (sq_nonneg H), Real.sqrt_sq hH0.le]
        _ ≤ _ := Real.sqrt_le_sqrt a4
    have k2 : 0 < H/√κ := by positivity
    rw [div_le_iff₀ (k2.trans_le k1)]
    calc 1+7*H ≤ 8*H := by linarith
      _ = 8*√κ*(H/√κ) := by field_simp
      _ ≤ _ := by gcongr
  have d1 : K₁/(J*(1+H)) ≤ K₁/J*(1/H) := by
    rw [div_mul_div_comm, mul_one]; gcongr; linarith
  have d2 : (√J₁/H)^3 ≤ √κ^3 := by gcongr
  have d3 : ((1+7*H)/√J₂)^3 ≤ 512*√κ^3 := by
    calc _ ≤ (8*√κ)^3 := by gcongr
      _ = _ := by ring
  have hsub : Irr m u J J₁ J₂ μ H ⊆ (Cell m u J μ (-1) (-1) ∩ {g | H ≤ cellOsc m u g}) ∪
      ((Cell m u J μ (-1) (-1) ∩ {g | H ≤ cellOsc m u g + 1 + μ*J₁ + (-1)*rightW m u g J₁}) ∪
        (Cell m u J μ (-1) (-1) ∩ {g | H ≤ cellOsc m u g + 1 + μ*J₁ + (-1)*leftW m u g J₁})) ∪
      ((Cell m u J μ (-1) (-1) ∩ {g | cellOsc m u g + 1 + μ*J₂ + (-1)*rightW m u g J₂ ≤ 7*H}) ∪
        (Cell m u J μ (-1) (-1) ∩
          {g | cellOsc m u g + 1 + μ*J₂ + (-1)*leftW m u g J₂ ≤ 7*H})) := by
    rw [Irr, inter_union_distrib_left, inter_union_distrib_left, inter_union_distrib_left,
      inter_union_distrib_left]
  have e1 := (measureReal_mono (μ := gaussLaw) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
      (measureReal_union_le _ _)))
  have f1 : K₂/J*((√J₁/H)^3 + 1/H) ≤ K₂/J*(√κ^3 + 1/H) := by gcongr
  have f2 : K₃/J*((1+7*H)/√J₂)^3 ≤ K₃/J*(512*√κ^3) := by gcongr
  have f3 : 0 ≤ K₁/J*√κ^3 := by positivity
  have f4 : 0 ≤ K₃/J*(1/H) := by positivity
  calc _ ≤ _ := e1
    _ ≤ K₁/J*(1/H) + (K₂/J*(√κ^3 + 1/H) + K₂/J*(√κ^3 + 1/H)) +
        (K₃/J*(512*√κ^3) + K₃/J*(512*√κ^3)) := by linarith
    _ ≤ K₁/J*(1/H) + (K₂/J*(√κ^3 + 1/H) + K₂/J*(√κ^3 + 1/H)) +
        (K₃/J*(512*√κ^3) + K₃/J*(512*√κ^3)) + K₁/J*√κ^3 + 1024*(K₃/J*(1/H)) := by linarith
    _ = _ := by ring

/-- The cells next to the middle part. -/
theorem cell_range (hm : 0 < m) (hn : 3*m ≤ n) :
    ∃ k₀, X + n ≤ m*k₀ + 2*m ∧ ∀ k, X + n ≤ m*k + 2*m → m*k + m ≤ X + 2*n →
      k₀ ≤ k ∧ k < k₀ + (n/m + 3) := by
  have h1 := Nat.div_add_mod (X+n-m-1) m
  have h2 := Nat.mod_lt (X+n-m-1) hm
  have h3 := Nat.div_add_mod n m
  have h4 := Nat.mod_lt n hm
  refine ⟨(X+n-m-1)/m, by omega, fun k k1 k2 => ⟨?_, ?_⟩⟩
  · by_contra! hlt
    have : m*(k+1) ≤ m*((X+n-m-1)/m) := Nat.mul_le_mul_left m hlt
    rw [mul_add, mul_one] at this; omega
  · by_contra! hle
    have : m*((X+n-m-1)/m + (n/m+3)) ≤ m*k := Nat.mul_le_mul_left m hle
    rw [mul_add, mul_add] at this; omega

theorem exp_small {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2/x^2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx.le
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
  nlinarith

/-- **The bad event.** -/
theorem bad_prob : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (δ e ρ Y τ d κ R Λ a : ℝ) (X w n m J M : ℕ)
    (S : Finset ℝ) (J₁ J₂ : ℝ → ℕ), Frame δ e ρ Y τ d X w n m J → 2 ≤ J → Even M →
    Y*√(δ*m)*√(2*J) ≤ 1 → K ≤ Λ → δ ≤ 1/K → 0 < R → 0 ≤ a → 0 < κ →
    (∀ h ∈ S, √(δ*m) ≤ h ∧ 1 ≤ J₁ h ∧ J₁ h ≤ κ*(h/√(δ*m))^2 ∧ 1 ≤ J₂ h ∧
      (h/√(δ*m))^2/κ ≤ J₂ h ∧ 2*J₁ h ≤ J ∧ 2*J₂ h ≤ J) →
    gaussLaw.real {g | ¬ GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g} ≤
      192*δ/τ^4 + 8*Real.exp (-R^2/24) +
      K*(((n/m+3 : ℕ):ℝ)/J/(1+a) + (((n/m+3 : ℕ):ℝ)/J+1)*(1+a)^3/Real.log J) +
      K*(((n/m+3 : ℕ):ℝ)/J)*∑ h ∈ S, (√κ^3 + √(δ*m)/h) + K*Real.exp (-c*Λ^3) := by
  obtain ⟨K₁, hK₁, hopp⟩ := opp_rare
  obtain ⟨K₂, hK₂, hirr⟩ := irr_prob
  obtain ⟨K₃, c, hK₃, hc, hlong⟩ := long_bin
  refine ⟨2*K₁ + K₂ + 3*K₃, c, by positivity, hc, fun δ e ρ Y τ d κ R Λ a X w n m J M S J₁ J₂ F hJ
    hM hμ hΛ hδK hR ha hκ hS => ?_⟩
  set K := 2*K₁ + K₂ + 3*K₃ with hK
  have hδ := F.hδ
  have hτ := F.hτ
  have hY := F.hY
  have hm := F.hm
  have hX := F.hX
  have hs0 : 0 < √δ := Real.sqrt_pos.2 hδ
  have hsq : √δ^2 = δ := Real.sq_sqrt hδ.le
  have hsc := scale_pos F
  have hJ0 : (0:ℝ) < J := Nat.cast_pos.2 (by omega)
  have hlog : 0 < Real.log J := Real.log_pos (by exact_mod_cast hJ)
  set N := n/m+3 with hN
  have hN0 : (0:ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos _)
  set μ := Y*√(δ*m) with hμd
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ*√J ≤ 1 := by
    refine le_trans ?_ hμ
    have : √(J:ℝ) ≤ √(2*J) := Real.sqrt_le_sqrt (by linarith)
    gcongr
  have hn0 : 0 < n := by have := F.three; omega
  have hnr : (0:ℝ) < n := Nat.cast_pos.2 hn0
  have hnδ : δ*n ≤ 1 := by
    have : δ*n ≤ δ*(2*n+w+2) := by
      have : (0:ℝ) ≤ w := Nat.cast_nonneg _
      gcongr; linarith
    linarith [F.room, F.hρ1]
  obtain ⟨k₀, r1, r2⟩ := cell_range (X := X) hm F.three
  have hk0 : m*J ≤ m*k₀ := by have := room_left F r1 le_rfl; omega
  -- the parts
  let A₁ : Set (ℕ → ℝ) := ⋃ l ∈ Finset.range (3*n), far (X+l) 1 (τ/√δ)
  let A₂ : Set (ℕ → ℝ) := far X (3*n) (R/2/√δ)
  let A₃ (s t : ℝ) : Set (ℕ → ℝ) := {g | ∃ k, k₀ ≤ k ∧ k < k₀ + N ∧ g ∈ Cell m (m*k) J μ s t}
  let A₄ : Set (ℕ → ℝ) := ⋃ k ∈ Finset.Ico k₀ (k₀+N), ⋃ h ∈ S,
    Irr m (m*k) J (J₁ h) (J₂ h) μ (h/√(δ*m))
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = ⌊δ*((X-w : ℕ):ℝ)⌋₊ := ⟨_, rfl⟩
  choose E hEm hEp hE using fun v : ℕ => hlong Λ δ M v (by linarith) hδ (hδK.trans (by
    gcongr; linarith)) hM
  let A₅ : Set (ℕ → ℝ) := ⋃ v ∈ Finset.range 3, E (n₀+v)
  -- the inclusion
  have hsub : {g | ¬ GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g} ⊆
      ((((A₁ ∪ A₂) ∪ (A₃ (-1) 1 ∪ A₃ 1 (-1))) ∪ A₄) ∪ A₅) := by
    intro g hg
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨⟨⟨g1, g2⟩, g3, g3'⟩, g4⟩, g5⟩ := hcon
    refine hg ⟨fun l h1 h2 => ?_, fun l h1 h2 => ?_, fun k k1 k2 => ?_, fun k k1 k2 h hh => ?_,
      fun f hf i j hij hjM hi hj hL => ?_⟩
    · by_contra! hlt
      refine g1 (mem_biUnion (x := l-X) (by simp only [Finset.coe_range, mem_Iio]; omega) ?_)
      rw [show X+(l-X) = l by omega]
      refine ⟨l+1, le_rfl, by omega, ?_⟩
      rw [psum_succ, add_sub_cancel_left, div_lt_iff₀ hs0]; linarith
    · by_contra! hlt
      refine g2 ⟨l, h2, by omega, ?_⟩
      rw [div_lt_iff₀ hs0]; linarith
    · have hk := r2 k k1 k2
      exact ⟨fun h => g3 ⟨k, hk.1, hk.2, h⟩, fun h => g3' ⟨k, hk.1, hk.2, h⟩⟩
    · have hk := r2 k k1 k2
      exact fun h' => g4 (mem_biUnion (x := k) (by
        rw [Finset.coe_Ico]; exact hk) (mem_biUnion (x := h) hh h'))
    · -- the unit interval
      have x1 : (n₀:ℝ) ≤ δ*((X-w : ℕ):ℝ) := hn₀ ▸ Nat.floor_le (by positivity)
      have x2 : δ*((X-w : ℕ):ℝ) < n₀+1 := hn₀ ▸ Nat.lt_floor_add_one _
      have x3 : δ*i ≤ δ*((X-w : ℕ):ℝ) + 2 := by
        have h1 : (i:ℝ) ≤ ((X-w+2*(2*n+w+2) : ℕ):ℝ) := Nat.cast_le.2 (by omega)
        rw [Nat.cast_add] at h1
        push_cast at h1
        have h2 : δ*i ≤ δ*(((X-w : ℕ):ℝ) + 2*(2*n+w+2)) := by gcongr
        linarith [F.room, F.hρ1]
      have x4 : δ*((X-w : ℕ):ℝ) ≤ δ*j := by gcongr
      have x5 : δ*i ≤ δ*j := by gcongr
      have y1 : (⌊δ*i⌋₊:ℝ) ≤ δ*i := Nat.floor_le (by positivity)
      have y2 : δ*i < ⌊δ*i⌋₊+1 := Nat.lt_floor_add_one _
      obtain ⟨v, hv, v1, v2⟩ : ∃ v < 3, δ*i ≤ ((n₀+v : ℕ):ℝ)+1 ∧ ((n₀+v : ℕ):ℝ) ≤ δ*j := by
        rcases le_total n₀ ⌊δ*i⌋₊ with h | h
        · refine ⟨⌊δ*i⌋₊ - n₀, ?_, ?_, ?_⟩
          · have : ((⌊δ*i⌋₊ : ℕ):ℝ) < ((n₀+3 : ℕ):ℝ) := by push_cast; linarith
            have := Nat.cast_lt.1 this
            omega
          · rw [Nat.add_sub_cancel' h]; exact y2.le
          · rw [Nat.add_sub_cancel' h]; linarith
        · refine ⟨0, by norm_num, ?_, by rw [add_zero]; linarith⟩
          have : ((⌊δ*i⌋₊ : ℕ):ℝ) ≤ n₀ := Nat.cast_le.2 h
          rw [add_zero]; linarith
      exact hE (n₀+v) g (fun h => g5 (mem_biUnion (x := v) (by simpa using hv) h)) f hf i j hij hjM
        hL v1 v2
  -- the probabilities
  have p1 : gaussLaw.real A₁ ≤ 192*δ/τ^4 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _l ∈ Finset.range (3*n), 64*δ^2/τ^4 := by
          refine Finset.sum_le_sum fun l _ => (far_prob (by positivity) _ _).trans ?_
          have h1 : -(τ/√δ)^2/(2*((1:ℕ):ℝ)) = -(τ^2/(2*δ)) := by
            rw [div_pow, hsq]; push_cast; field_simp
          have h2 := exp_small (x := τ^2/(2*δ)) (by positivity)
          rw [h1]
          calc _ ≤ 8*(2/(τ^2/(2*δ))^2) := by gcongr
            _ = _ := by field_simp; ring
      _ = 192*(δ*n)*δ/τ^4 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 192*1*δ/τ^4 := by gcongr
      _ = _ := by ring
  have p2 : gaussLaw.real A₂ ≤ 8*Real.exp (-R^2/24) := by
    refine (far_prob (by positivity) _ _).trans ?_
    gcongr 8*Real.exp ?_
    have h1 : -(R/2/√δ)^2/(2*((3*n : ℕ):ℝ)) = -(R^2/(24*(δ*n))) := by
      rw [div_pow, hsq]; push_cast; field_simp; ring
    rw [h1, neg_div, neg_le_neg_iff]
    have : 0 < δ*n := by positivity
    gcongr; linarith
  have p3 (s t : ℝ) (hst : s = -1 ∧ t = 1 ∨ s = 1 ∧ t = -1) : gaussLaw.real (A₃ s t) ≤
      K₁*((N:ℝ)/J/(1+a) + ((N:ℝ)/J+1)*(1+a)^3/Real.log J) :=
    hopp m J k₀ N μ a s t hm hJ (Nat.le_of_mul_le_mul_left hk0 hm) hμ0 hμ ha hst
  have p4 : gaussLaw.real A₄ ≤ K₂*((N:ℝ)/J)*∑ h ∈ S, (√κ^3 + √(δ*m)/h) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _k ∈ Finset.Ico k₀ (k₀+N), ∑ h ∈ S, K₂/J*(√κ^3 + √(δ*m)/h) := by
          refine Finset.sum_le_sum fun k hk => (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun h hh => ?_)
          obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hS h hh
          have hkk : m*J ≤ m*k :=
            hk0.trans (Nat.mul_le_mul_left m (Finset.mem_Ico.1 hk).1)
          refine (hirr m (m*k) J (J₁ h) (J₂ h) μ (h/√(δ*m)) κ hm (by omega) hkk hμ0 hμ1
            ((one_le_div hsc).2 q1) hκ q2 q3 q4 q5 q6 q7).trans_eq ?_
          rw [one_div_div]
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
  have p5 : gaussLaw.real A₅ ≤ 3*K₃*Real.exp (-c*Λ^3) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.range 3, K₃*Real.exp (-c*Λ^3) :=
          Finset.sum_le_sum fun v _ => hEp _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have t0 := (measureReal_mono (μ := gaussLaw) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))) le_rfl)) le_rfl))
  have t1 := p3 (-1) 1 (.inl ⟨rfl, rfl⟩)
  have t2 := p3 1 (-1) (.inr ⟨rfl, rfl⟩)
  have hsum : 0 ≤ ∑ h ∈ S, (√κ^3 + √(δ*m)/h) := Finset.sum_nonneg fun h hh => by
    have : 0 < h := hsc.trans_le (hS h hh).1
    positivity
  set U := (N:ℝ)/J/(1+a) + ((N:ℝ)/J+1)*(1+a)^3/Real.log J with hU
  have hU0 : 0 ≤ U := by positivity
  have u1 : 2*K₁*U ≤ K*U := by gcongr; linarith
  have u2 : K₂*((N:ℝ)/J)*∑ h ∈ S, (√κ^3 + √(δ*m)/h) ≤
      K*((N:ℝ)/J)*∑ h ∈ S, (√κ^3 + √(δ*m)/h) := by gcongr; linarith
  have u3 : 3*K₃*Real.exp (-c*Λ^3) ≤ K*Real.exp (-c*Λ^3) := by gcongr; linarith
  linarith

end OracleCount.PhiFinite

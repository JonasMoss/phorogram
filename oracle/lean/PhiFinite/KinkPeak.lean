module

public import PhiFinite.KinkReal
public import PhiFinite.ClusterHere

/-! # Peaks at isolated clusters

Part A of stage 5 in `oracle/notes/phi-law-finite.md`: (5.3) and (5.5)(i), for every path.

* `peak_of_cluster`: the path has nearly a local maximum at a cluster with a positive net kink.
* `twin_of_cluster`: the first and the last knot of a cluster are twins. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {b : ℕ → ℝ} {g : ℕ → ℝ} {i j k m M : ℕ}

/-! ### Tools -/

/-- The rise in a bin is the slope times the length. -/
theorem rise_eq (hδ : 0 < δ) (g : ℕ → ℝ) (h : i < j) : √δ * (psum g j - psum g i) =
    MeshExcess.slope g i j / √δ * (δ * ((j:ℝ) - i)) := by
  have h1 := len_pos h
  have h2 : 0 < √δ := Real.sqrt_pos.2 hδ
  have h3 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  unfold MeshExcess.slope
  calc √δ * (psum g j - psum g i) = (√δ * √δ) * (psum g j - psum g i) / √δ := by field_simp
    _ = _ := by rw [h3]; field_simp

theorem lt_of_len (hδ : 0 < δ) (h : 0 < δ * ((j:ℝ) - i)) : i < j := by
  have := (mul_pos_iff_of_pos_left hδ).1 h
  exact_mod_cast sub_pos.1 this

theorem Calm.minus {s : ℝ} {p : ℕ} (h : Calm δ s g p) : Calm δ s (fun l => -g l) p := by
  intro k hk; rw [abs_neg]; exact h k hk

/-- The rise from p to q, if the bin on the left of p has a slope of at most Y. -/
theorem run_rise {Y L : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hb : Site b) (g : ℕ → ℝ)
    {i p q : ℕ} (h1 : Next (pts (finCost δ e b g) M) i p) (hq : q ∈ pts (finCost δ e b g) M)
    (hpq : p ≤ q) (hs : |MeshExcess.slope g i p| ≤ Y * √δ) (hL : δ * ((q:ℝ) - i) ≤ L) :
    √δ * |psum g q - psum g p| ≤ (Y + 3*L) * (δ * ((q:ℝ) - p)) := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have h2 : (0:ℝ) ≤ (q:ℝ) - p := sub_nonneg.2 (Nat.cast_le.2 hpq)
  have h3 := chord_slope (g := g) (s := MeshExcess.slope g i p) (C := 3 * L * √δ) h1.2.1 hq hpq
    fun a c h4 h5 h6 => by
      refine (bins_slope hδ he he1 hb g h1 h4 (h1.2.2.1.le.trans h5)).trans ?_
      have h7 : (c:ℝ) ≤ q := Nat.cast_le.2 h6
      calc 3 * (δ * √δ) * ((c:ℝ) - i) ≤ 3 * (δ * √δ) * ((q:ℝ) - i) := by gcongr
        _ = 3 * (δ * ((q:ℝ) - i)) * √δ := by ring
        _ ≤ _ := by gcongr
  have h4 := abs_add_le (psum g q - psum g p - MeshExcess.slope g i p * ((q:ℝ) - p))
    (MeshExcess.slope g i p * ((q:ℝ) - p))
  rw [sub_add_cancel, abs_mul, abs_of_nonneg h2] at h4
  have h5 := mul_le_mul_of_nonneg_right hs h2
  calc √δ * |psum g q - psum g p| ≤ √δ * ((3*L*√δ) * ((q:ℝ) - p) + Y*√δ*((q:ℝ) - p)) := by
        gcongr; linarith
    _ = (Y + 3*L) * ((√δ*√δ) * ((q:ℝ) - p)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hδ.le]

/-- Penalty and tax are of order √δ. -/
theorem fee_le {D D' L Z Z' L' : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1)
    (hZ : 0 < Z) (hZ' : 0 < Z') (hD : Z * √δ ≤ D) (hD' : Z' * √δ ≤ D') (hL : L ≤ L')
    (hL' : 0 ≤ L') :
    e * δ / D + e * δ / D' + 2 * √(e * δ) * L ≤ (1/Z + 1/Z' + 2*L') * √δ := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have h1 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have h3 : e * δ ≤ √δ * √δ := by rw [h1]; nlinarith
  have h4 : √(e*δ) ≤ √δ := Real.sqrt_le_sqrt (by nlinarith)
  have h5 {D Z : ℝ} (hZ : 0 < Z) (hD : Z * √δ ≤ D) : e*δ/D ≤ 1/Z*√δ := by
    calc e*δ/D ≤ (√δ*√δ)/(Z*√δ) := by gcongr
      _ = _ := by field_simp
  have h7 : 2*√(e*δ)*L ≤ 2*√δ*L' :=
    (mul_le_mul_of_nonneg_left hL (by positivity)).trans (by gcongr)
  linarith [h5 hZ hD, h5 hZ' hD']

/-! ### The peak -/

/-- **(5.3), the peak.** An isolated cluster with net kink at least τ, first knot p and last knot q
(p = q is allowed). Its inner bins need no condition. -/
theorem peak_of_cluster : ∀ e Y τ ρ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ →
    ∃ K w s d₁ δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < d₁ ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p q j : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) q j → p ≤ q →
        δ * ((q:ℝ) - p) ≤ d₁ → ρ ≤ δ * ((p:ℝ) - i) → δ * ((p:ℝ) - i) ≤ Y →
        ρ ≤ δ * ((j:ℝ) - q) → δ * ((j:ℝ) - q) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g q j| ≤ Y * √δ →
        τ * √δ ≤ MeshExcess.slope g q j - MeshExcess.slope g i p → Calm δ s g p →
          ∀ t : ℕ, Even t → δ * |(t:ℝ) - p| ≤ w →
            √δ * (psum g t - psum g p) ≤ K * (δ * ((q:ℝ) - p) + √δ + δ * |(t:ℝ) - p|) := by
  intro e Y τ ρ he he1 hY hτ hρ
  obtain ⟨V, hV⟩ : ∃ V, V = Y + 3*(Y+ρ) := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hV]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 2*Y*V + 4*Y^2 + 2*(V+Y)^2 := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 1/(ρ/2) + 1/(ρ/2) + 2*(2*Y+ρ) := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 < K₂ := by rw [hK₂]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = τ*ρ/16 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  set K := (K₁+K₂)/τ with hKd
  have hK0 : 0 < K := by positivity
  obtain ⟨θ, hθ0, hθ1, hθ2, hθ3⟩ := exists_range hK0 hc0 (show 0 < ρ/4 by positivity)
  refine ⟨K, θ, c/4, θ, θ^2, hK0, hθ0, by positivity, hθ0, by positivity, ?_⟩
  intro δ M b g i p q j hδ hδ₀ hb h1 h2 hpq hd hn hnY hn' hnY' hs hs' hκ hcalm
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hrθ : √δ ≤ θ := by rw [Real.sqrt_le_left hθ0.le]; exact hδ₀
  have hpq' : (0:ℝ) ≤ (q:ℝ) - p := sub_nonneg.2 (Nat.cast_le.2 hpq)
  have hv := run_rise (L := Y+ρ) hδ he he1 hb g h1 h2.1 hpq hs (by linarith)
  rw [← hV] at hv
  have E1 := rise_eq hδ g h1.2.2.1
  have E2 := rise_eq hδ g h2.2.2.1
  have S1 : |MeshExcess.slope g i p / √δ| ≤ Y := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact hs
  have S2 : |MeshExcess.slope g q j / √δ| ≤ Y := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact hs'
  have S3 : τ ≤ MeshExcess.slope g q j / √δ - MeshExcess.slope g i p / √δ := by
    rw [← sub_div, le_div_iff₀ hr]; exact hκ
  have hd0 : 0 ≤ δ * ((q:ℝ) - p) := by positivity
  -- the estimate below the gap
  refine walk_bound hδ hK0 hc0 hθ0 hθ1 hθ3 hd hrθ hcalm fun t ht htw hyc => ?_
  rcases le_total (√δ * (psum g t - psum g p)) 0 with hy | hy
  · exact hy.trans (by positivity)
  have hu : |δ * ((t:ℝ) - p)| = δ * |(t:ℝ) - p| := by rw [abs_mul, abs_of_pos hδ]
  rw [← hu] at htw ⊢
  have L1 : δ * ((t:ℝ) - i) = δ * ((p:ℝ) - i) + δ * ((t:ℝ) - p) := by ring
  have L2 : δ * ((j:ℝ) - t) = δ * ((j:ℝ) - q) + (δ * ((q:ℝ) - p) - δ * ((t:ℝ) - p)) := by ring
  have L3 : δ * ((j:ℝ) - i) = δ * ((p:ℝ) - i) + δ * ((q:ℝ) - p) + δ * ((j:ℝ) - q) := by ring
  obtain ⟨u1, u2⟩ := abs_le.1 htw
  have D1 : ρ/2 ≤ δ * ((t:ℝ) - i) := by linarith
  have D2 : ρ/2 ≤ δ * ((j:ℝ) - t) := by linarith
  have ex := exchange hδ he he1 hb g h1 le_rfl h1.2.1 hpq h2.1 le_rfl h2
    (lt_of_len hδ (by linarith : 0 < δ * ((t:ℝ) - i)))
    (lt_of_len hδ (by linarith : 0 < δ * ((j:ℝ) - t))) ht
  have E3 : √δ * (psum g t - psum g i) = MeshExcess.slope g i p / √δ * (δ * ((p:ℝ) - i)) +
      √δ * (psum g t - psum g p) := by rw [← E1]; ring
  have E4 : √δ * (psum g j - psum g t) = MeshExcess.slope g q j / √δ * (δ * ((j:ℝ) - q)) +
      (√δ * (psum g q - psum g p) - √δ * (psum g t - psum g p)) := by rw [← E2]; ring
  have hr1 : √δ ≤ 1 := hrθ.trans hθ1
  have hρr : ρ/2 * √δ ≤ ρ/2 := mul_le_of_le_one_right (by positivity) hr1
  have fee := fee_le (L := δ * ((j:ℝ) - i)) (L' := 2*Y+ρ) hδ he he1 (half_pos hρ) (half_pos hρ)
    (hρr.trans D1) (hρr.trans D2) (by linarith) (by positivity)
  rw [← hK₂] at fee
  rw [add_assoc _ (_ + _) (2 * √(e*δ) * _), E1, E2, E3, E4] at ex
  rw [L1, L2] at ex fee
  have core := peak_core hρ hn hnY hn' hnY' S1 S2 S3 hd0 (hd.trans hθ2) (htw.trans hθ2) hV0.le
    (by rw [abs_mul, abs_of_pos hr]; exact hv) hy (hyc.trans hc.le) ex
  rw [← hK₁] at core
  rw [hKd, div_mul_eq_mul_div, le_div_iff₀ hτ, mul_comm _ τ]
  have h3 : 0 ≤ K₁ * √δ := by positivity
  have h4 : 0 ≤ K₂ * (δ * ((q:ℝ) - p) + |δ * ((t:ℝ) - p)|) := by positivity
  linarith

/-! ### The twins -/

/-- **(5.5)(i).** An isolated cluster with at least two knots and net kink at least τ in absolute
value. -/
theorem twin_of_cluster : ∀ e Y τ ρ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ →
    ∃ K w s d₁ δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < d₁ ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p q j : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) q j → p < q →
        δ * ((q:ℝ) - p) ≤ d₁ → ρ ≤ δ * ((p:ℝ) - i) → δ * ((p:ℝ) - i) ≤ Y →
        ρ ≤ δ * ((j:ℝ) - q) → δ * ((j:ℝ) - q) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g q j| ≤ Y * √δ →
        τ * √δ ≤ |MeshExcess.slope g q j - MeshExcess.slope g i p| → Calm δ s g p →
          Twins δ K w g p q := by
  intro e Y τ ρ he he1 hY hτ hρ
  obtain ⟨K, w, s, d₁, δ₀, hK, hw, hs0, hd₁, hδ₀, H⟩ := peak_of_cluster e Y τ ρ he he1 hY hτ hρ
  have hse : 0 < √e := Real.sqrt_pos.2 he
  obtain ⟨V, hV⟩ : ∃ V, V = Y + 3*(Y+ρ) := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hV]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = √e/(2*Y) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨K*(1+1/c) + V, min w ρ, s, min d₁ ρ, δ₀, by positivity, lt_min hw hρ, hs0,
    lt_min hd₁ hρ, hδ₀, ?_⟩
  -- a positive net kink
  have pos (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p q j : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ δ₀) (hb : Site b)
      (h1 : Next (pts (finCost δ e b g) M) i p) (h2 : Next (pts (finCost δ e b g) M) q j)
      (hpq : p < q) (hd : δ * ((q:ℝ) - p) ≤ min d₁ ρ) (hn : ρ ≤ δ * ((p:ℝ) - i))
      (hnY : δ * ((p:ℝ) - i) ≤ Y) (hn' : ρ ≤ δ * ((j:ℝ) - q)) (hnY' : δ * ((j:ℝ) - q) ≤ Y)
      (hs : |MeshExcess.slope g i p| ≤ Y * √δ) (hs' : |MeshExcess.slope g q j| ≤ Y * √δ)
      (hκ : τ * √δ ≤ MeshExcess.slope g q j - MeshExcess.slope g i p) (hcalm : Calm δ s g p) :
      Twin δ (K*(1+1/c) + V) (min w ρ) g p q := by
    have hq0 := len_pos hpq
    have hd0 : 0 ≤ δ * ((q:ℝ) - p) := by positivity
    have hp0 : 0 ≤ δ * (i:ℝ) := by positivity
    have hdc : √δ ≤ 1/c * (δ * ((q:ℝ) - p)) := by
      obtain ⟨x, hx, h3⟩ := exists_right h1.2.1 h2.1 hpq
      have h4 := bin_ge_right hδ he he1 hb g h1 h3 hnY
      have h5 : (x:ℝ) ≤ q := Nat.cast_le.2 hx
      rw [← hc] at h4
      have h6 : c * √δ ≤ δ * ((q:ℝ) - p) := h4.trans (by gcongr)
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc0]; linarith
    refine ⟨hpq, (min_le_right _ _).trans (hn.trans ?_), ?_, fun t ht htw => ?_⟩
    · linarith
    · refine (run_rise (L := Y+ρ) hδ he he1 hb g h1 h2.1 hpq.le hs ?_).trans ?_
      · have := hd.trans (min_le_right _ _); linarith
      · rw [← hV]; gcongr
        have : 0 < K*(1+1/c) := by positivity
        linarith
    · refine (H δ M b g i p q j hδ hδ' hb h1 h2 hpq.le (hd.trans (min_le_left _ _)) hn hnY hn' hnY'
        hs hs' hκ hcalm t ht (htw.trans (min_le_left _ _))).trans ?_
      have hu : 0 ≤ δ * |(t:ℝ) - p| := by positivity
      calc _ ≤ K * (δ * ((q:ℝ) - p) + 1/c * (δ * ((q:ℝ) - p)) + δ * |(t:ℝ) - p|) := by gcongr
        _ ≤ _ := by
          have h3 : 0 ≤ K * (1/c) * (δ * |(t:ℝ) - p|) := by positivity
          have h4 : 0 ≤ V * (δ * ((q:ℝ) - p) + δ * |(t:ℝ) - p|) := by positivity
          linarith
  intro δ M b g i p q j hδ hδ' hb h1 h2 hpq hd hn hnY hn' hnY' hs hs' hκ hcalm
  rcases le_abs.1 hκ with hκ | hκ
  · exact .inl (pos δ M b g i p q j hδ hδ' hb h1 h2 hpq hd hn hnY hn' hnY' hs hs' hκ hcalm)
  · refine .inr (pos δ M b _ i p q j hδ hδ' hb ?_ ?_ hpq hd hn hnY hn' hnY' ?_ ?_ ?_ hcalm.minus)
    · rwa [fin_minus]
    · rwa [fin_minus]
    · rwa [slope_minus, abs_neg]
    · rwa [slope_minus, abs_neg]
    · rw [slope_minus, slope_minus]; linarith

end OracleCount.PhiFinite

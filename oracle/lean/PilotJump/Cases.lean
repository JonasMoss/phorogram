import PilotJump.Jump

/-! # Two partitions

`case_noise`: bins much longer than b, with a cut at every jump. They are closer to the kernel
estimate than f is by a multiple of 1/(nb).
`case_jump`: bins of length about b, and one bin across a jump. They are closer by a multiple of b,
but they lose a multiple of 1/(nb). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {b L M θ u v : ℝ} {f ψ : ℝ → ℝ} {Θ S : Finset ℝ} {B : Bins}

/-- The noise term of `risk_drop`. -/
def noise (f : ℝ → ℝ) (b M : ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, (4*M*b - ∫ x, ind e x * f x ∂unitVol) * (e.2-e.1)⁻¹

theorem Nice.one_le (h : Nice f ψ Θ M) : 1 ≤ M := by
  have := unitVol_isProb
  have h1 := integral_mono h.f_int (integrable_const M) h.le
  have h2 := h.mass
  rw [unit_int] at h2
  rw [h2] at h1; simpa using h1

theorem Nice.noise_le (h : Nice f ψ Θ M) (hb : 0 < b) (hB : Tile 0 1 L S B) (hL : 0 < L) :
    noise f b M B ≤ (2/L) * (4*M*b*(2/L)) - 1/L := by
  have h1 : noise f b M B ≤ ∑ e ∈ B, (4*M*b*(2/L) - (∫ x, ind e x * f x ∂unitVol) * (1/L)) := by
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨l1, l2⟩ := hB.len e he
    have w0 : 0 < e.2 - e.1 := by linarith
    have i1 : (e.2-e.1)⁻¹ ≤ 2/L := by rw [inv_eq_one_div, div_le_div_iff₀ w0 hL]; linarith
    have i2 : 1/L ≤ (e.2-e.1)⁻¹ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le w0 l2
    have p0 : 0 ≤ ∫ x, ind e x * f x ∂unitVol := integral_nonneg fun x => mul_nonneg (ind_mem e x).1 (h.nonneg x)
    have := h.M_nonneg
    rw [sub_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left i1 (by positivity)) (mul_le_mul_of_nonneg_left i2 p0)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, int_bins hB.partition h.f_int] at h1
  have h2 := h.mass
  rw [unit_int] at h2
  rw [h2, one_mul] at h1
  have := h.M_nonneg
  have h3 := mul_le_mul_of_nonneg_right (hB.card hL) (show 0 ≤ 4*M*b*(2/L) by positivity)
  linarith

theorem gap_exists (S : Finset ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, ∀ q ∈ S, p < q → δ ≤ q - p := by
  let D := (S ×ˢ S).filter fun p => p.1 < p.2
  by_cases hD : D.Nonempty
  · obtain ⟨p, hp, hm⟩ := Finset.exists_min_image D (fun p => p.2 - p.1) hD
    refine ⟨p.2 - p.1, sub_pos.2 (Finset.mem_filter.1 hp).2, fun x hx y hy hxy => ?_⟩
    exact hm (x,y) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩)
  · exact ⟨1, one_pos, fun x hx y hy hxy => (hD ⟨(x,y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩⟩).elim⟩

/-- The remainder on the bins without a jump is of smaller order than b. -/
theorem smooth_small (k Q c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), (k*b)^2*Q + 2*√(k*b*Q)*(c*b) ≤ ε*b := by
  have h1 : Continuous fun b : ℝ => k^2*Q*b + 2*√(k*b*Q)*c := by fun_prop
  have h2 : ∀ᶠ b in 𝓝[>] (0:ℝ), k^2*Q*b + 2*√(k*b*Q)*c < ε := by
    refine (h1.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const ?_
    simpa using hε
  filter_upwards [h2, self_mem_nhdsWithin] with b hb hb0
  have := mul_le_mul_of_nonneg_right hb.le (le_of_lt hb0)
  nlinarith

theorem small_ev {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ b in 𝓝[>] (0:ℝ), b < δ :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)

/-- **Long bins.** -/
theorem Nice.case_noise (h : Nice f ψ Θ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ B, FreePartition B ∧ noise f b M B ≤ -(1/(64*M*b)) ∧ biasGap f b B ≤ ε*b := by
  have hM := h.one_le
  obtain ⟨δ, hδ, hgap⟩ := gap_exists (insert 0 (insert 1 Θ))
  filter_upwards [self_mem_nhdsWithin, small_ev (show 0 < δ/(32*M) by positivity),
    smooth_small (32*M) (∫ x, ψ x ^ 2) h.cS hε] with b hb0 hb1 hb2
  have hb : (0:ℝ) < b := hb0
  rw [lt_div_iff₀ (by positivity)] at hb1
  have hL : 0 < 32*M*b := by positivity
  obtain ⟨B, hB⟩ := tile_exists (a := 0) (c := 1) hL (fun p hp q hq hpq => by linarith [hgap p hp q hq hpq])
    (by simp) (by simp) zero_lt_one
  refine ⟨B, hB.partition, (h.noise_le hb hB hL).trans (le_of_eq ?_), ?_⟩
  · field_simp; ring
  · rw [h.gap_sum hB.partition]
    exact (h.gap_smooth hb hB.partition subset_rfl (fun e he => (hB.len e he).2) fun e he θ hθ =>
      hB.free e he θ (by simp [hθ])).trans hb2

/-- **One bin across a jump.** -/
theorem Nice.case_jump (h : Nice f ψ Θ M) (hΘ : ∀ θ ∈ Θ, θ ∈ Ioo (0:ℝ) 1) (hθ : θ ∈ Θ) (huv : u ≠ v)
    (hd : |v - u| ≤ M) (hs : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ Step f θ ρ η u v) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ B, FreePartition B ∧ noise f b M B ≤ 4*M/b ∧ biasGap f b B ≤ -((v-u)^2/20)*b := by
  have hM := h.one_le
  have d0 : 0 < (v-u)^2 := by have := sub_ne_zero.2 huv.symm; positivity
  set D := (v-u)^2 with hD
  obtain ⟨ρ, hρ, hst⟩ := hs (D/(480*M)) (by positivity)
  obtain ⟨δ, hδ, hgap⟩ := gap_exists (insert 0 (insert 1 Θ))
  filter_upwards [self_mem_nhdsWithin, small_ev (show 0 < δ/3 by positivity), small_ev (show 0 < ρ/2 by positivity),
    small_ev (show 0 < D/80*(ρ/2)/M^2 by positivity),
    smooth_small 2 (∫ x, ψ x ^ 2) h.cS (show 0 < D/80 by positivity)] with b hb0 hb1 hb2 hb3 hb4
  have hb : (0:ℝ) < b := hb0
  rw [lt_div_iff₀ (by positivity)] at hb3
  have hL : 0 < 2*b := by linarith
  obtain ⟨t0, t1⟩ := hΘ θ hθ
  have g0 : δ ≤ θ - 0 := hgap 0 (by simp) θ (by simp [hθ]) t0
  have g1 : δ ≤ 1 - θ := hgap θ (by simp [hθ]) 1 (by simp) t1
  -- the cuts
  let S : Finset ℝ := insert (θ-b) (insert (θ+b) ((insert 0 (insert 1 Θ)).erase θ))
  have far (p : ℝ) (hp : p ∈ (insert 0 (insert 1 Θ)).erase θ) : p ≤ θ - 3*b ∨ θ + 3*b ≤ p := by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hp
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · left; linarith [hgap p h2 θ (by simp [hθ]) h3]
    · right; linarith [hgap θ (by simp [hθ]) p h2 h3]
  have hS : ∀ p ∈ S, ∀ q ∈ S, p < q → 2*b ≤ q - p := by
    intro p hp q hq hpq
    simp only [S, Finset.mem_insert (a := p), Finset.mem_insert (a := q) (b := θ-b), Finset.mem_insert (a := q) (b := θ+b)] at hp hq
    have cl (p : ℝ) (hp : p = θ - b ∨ p = θ + b ∨ p ∈ (insert 0 (insert 1 Θ)).erase θ) :
        p = θ - b ∨ p = θ + b ∨ p ∈ (insert 0 (insert 1 Θ)).erase θ ∧ (p ≤ θ - 3*b ∨ θ + 3*b ≤ p) :=
      hp.imp_right fun h => h.imp_right fun h => ⟨h, far p h⟩
    rcases cl p hp with rfl | rfl | ⟨p1, p2⟩ <;> rcases cl q hq with rfl | rfl | ⟨q1, q2⟩
    · linarith
    · linarith
    · rcases q2 with q2 | q2 <;> linarith
    · linarith
    · linarith
    · rcases q2 with q2 | q2 <;> linarith
    · rcases p2 with p2 | p2 <;> linarith
    · rcases p2 with p2 | p2 <;> linarith
    · linarith [hgap p (Finset.mem_of_mem_erase p1) q (Finset.mem_of_mem_erase q1) hpq]
  have m0 : (0:ℝ) ∈ S := by simp [S, t0.ne]
  have m1 : (1:ℝ) ∈ S := by simp [S, t1.ne']
  obtain ⟨B₁, hB₁⟩ := tile_exists hL hS m0 (show θ - b ∈ S by simp [S]) (by linarith)
  obtain ⟨B₂, hB₂⟩ := tile_exists hL hS (show θ + b ∈ S by simp [S]) m1 (by linarith)
  have hmid : Tile (θ-b) (θ+b) (2*b) S {(θ-b, θ+b)} := Tile.one (by linarith) (by ring) fun s hs h1 => by
    simp only [S, Finset.mem_insert (a := s) (b := θ-b), Finset.mem_insert (a := s) (b := θ+b)] at hs
    rcases hs with rfl | rfl | hs
    · exact lt_irrefl _ h1.1
    · exact lt_irrefl _ h1.2
    · rcases far s hs with h2 | h2 <;> linarith [h1.1, h1.2]
  have hB := (hB₁.union hmid (by linarith) (by linarith)).union hB₂ (by linarith) (by linarith)
  set B := B₁ ∪ {(θ-b, θ+b)} ∪ B₂ with hBd
  have hP := hB.partition
  have hmem : (θ-b, θ+b) ∈ B := by simp [hBd]
  refine ⟨B, hP, (h.noise_le hb hB hL).trans ?_, ?_⟩
  · have e : (2/(2*b)) * (4*M*b*(2/(2*b))) = 4*M/b := by field_simp
    rw [e]
    have : 0 < 1/(2*b) := by positivity
    linarith
  · rw [h.gap_sum hP, ← Finset.add_sum_erase _ _ hmem]
    have r1 := h.gap_smooth (L := 2*b) hb hP (Finset.erase_subset (θ-b,θ+b) B)
      (fun e he => (hB.len e (Finset.mem_of_mem_erase he)).2) fun e he s hs h1 => by
        obtain ⟨e1, e2⟩ := Finset.mem_erase.1 he
        by_cases hsθ : s = θ
        · subst hsθ
          rcases (hP.sep e e2 _ hmem).resolve_left e1 with h2 | h2
          · simp only at h2; linarith [h1.2]
          · simp only at h2; linarith [h1.1]
        · exact hB.free e e2 s (by simp [S, hs, hsθ]) h1
    have r2 := h.gap_jump hst (by positivity) hd hb (by linarith)
    have r3 : M^2*(b/(ρ-b)) ≤ D/80 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      have : D/80*(ρ/2) ≤ D/80*(ρ-b) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have r4 : 12*(D/(480*M))*M = D/40 := by field_simp; ring
    rw [r4] at r2
    have r5 : b * (-D/10 + D/40 + M^2*(b/(ρ-b))) ≤ b * (-D/10 + D/40 + D/80) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.le
    linarith

end OracleCount.PilotJump

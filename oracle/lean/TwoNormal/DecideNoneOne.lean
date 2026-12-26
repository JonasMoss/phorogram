module

public import TwoNormal.DecideCtx
public import TwoNormal.DecideNoneReal
import Mathlib.Tactic

/-!
# A flat interval without a knot in the zone

If a best core has no knot in the zone, then putting the best chain of the zone in cannot pay. So
the relief is at most `4 * tilt ^ 2` up to the small error `phiN` (`none_one`). The chain and its
costs are in `none_chain` and `none_alg`; here we bound all errors by the constants of `Ctx`.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (dv at' num' smp Err Padded)

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {s : List Knot}
  {c α β p zL zR half F₀ Bm rel ti : ℝ} {m : ℕ} {R ε₁ g ε₀ δ : ℝ}

/-- The tilt `kap` of the chord is a count error over the length. -/
theorem none_kap (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ) :
    kap n X c α β * (β - α) = dv f n (at' X α) (at' X β) ∧
      |kap n X c α β| * (β - α) ≤ R * √n := by
  have hl := C.lt
  have h1 := C.half_le
  have h2 := C.half_pos
  have fα : flow f n c α = F₀ :=
    C.const α ⟨le_rfl, hl.le⟩ (Or.inl (by rw [C.zL_eq]; linarith))
  have fβ : flow f n c β = F₀ :=
    C.const β ⟨hl.le, le_rfl⟩ (Or.inr (by rw [C.zR_eq]; linarith))
  have a := lev_sub (n := n) (c := c) C.hf (at' X α) (at' X β)
  have b := lev_kdev (n := n) (c := c) (X := X) (α := α) (β := β) (at' X α) (at' X β)
  rw [kdev_left, kdev_right hl, a] at b
  simp only [at'] at b ⊢
  rw [fα, fβ] at b
  have e : kap n X c α β * (β - α) = dv f n (α, below X α) (β, below X β) := by linarith
  refine ⟨e, ?_⟩
  have := C.glob _ (TameBins.FlatPiece.at_mem (X := X) ⟨C.α0, hl.le.trans C.β1⟩) _
    (TameBins.FlatPiece.at_mem (X := X) ⟨C.α0.trans hl.le, C.β1⟩) hl
  simp only [at'] at this
  rw [← e, abs_mul, abs_of_pos (sub_pos.2 hl)] at this
  exact this

/-- The deviation at the left end of the zone is at most `2 R √n`. -/
theorem none_dev (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ) :
    |kdev X α β (at' X zL)| ≤ 2 * (R * √n) := by
  have hl := C.lt
  have h1 := C.half_le
  have h2 := C.half_pos
  have hz : α < zL := by rw [C.zL_eq]; linarith
  have hz' : zL < β := by rw [C.zL_eq]; linarith
  have fα : flow f n c α = F₀ :=
    C.const α ⟨le_rfl, hl.le⟩ (Or.inl (by linarith))
  have fz : flow f n c zL = F₀ := C.const zL ⟨hz.le, hz'.le⟩ (Or.inl (by linarith))
  have b := kdev_sub (c := c) (X := X) (α := α) (β := β) C.hf (at' X α) (at' X zL)
  have k := C.glob _ (TameBins.FlatPiece.at_mem (X := X) ⟨C.α0, hl.le.trans C.β1⟩) _
    (TameBins.FlatPiece.at_mem (X := X) ⟨C.α0.trans hz.le, hz'.le.trans C.β1⟩) hz
  rw [kdev_left] at b
  simp only [at'] at b k ⊢
  rw [fα, fz, sub_zero, sub_self, add_zero] at b
  rw [b]
  have t := abs_sub (dv f n (α, below X α) (zL, below X zL)) (kap n X c α β * (zL - α))
  rw [abs_mul, abs_of_pos (sub_pos.2 hz)] at t
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right hz'.le α) (abs_nonneg (kap n X c α β))
  linarith [(none_kap C).2]

/-- `kdev` in the zone is close to its value at the left end. -/
theorem none_zone (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ) {z : Knot}
    (hz : z ∈ knots (Icc 0 1) X) (hZ : z.1 ∈ Icc zL zR) :
    |kdev X α β z - kdev X α β (at' X zL)| ≤ 4 * (ε₀ * √n) := by
  have hl := C.lt
  have h1 := C.half_le
  have h2 := C.half_pos
  have u0 := Real.sqrt_nonneg (n : ℝ)
  have e0 : 0 ≤ ε₀ * √n := mul_nonneg C.ε₀0.le u0
  have hzL : α < zL := by rw [C.zL_eq]; linarith
  have hzR : zR < β := by rw [C.zR_eq]; linarith
  have hLR : zR - zL = 2 * half := by rw [C.zL_eq, C.zR_eq]; ring
  have fz : flow f n c zL = F₀ :=
    C.const zL ⟨hzL.le, by linarith⟩ (Or.inl (by linarith))
  have b := kdev_close (c := c) (α := α) (β := β) C.hf (fun i => (C.no i).2.1) hz
    (x := zL) ⟨C.α0.trans hzL.le, by linarith [C.β1]⟩ C.zone hZ.1 hZ.2 le_rfl (by linarith) e0
  rw [fz] at b
  have k1 := C.flow_le z.1 ⟨hzL.le.trans hZ.1, hZ.2.trans hzR.le⟩
  have k2 : Bm ≤ ε₀ * √n := by
    refine C.Bm_le.trans (mul_le_of_le_one_right e0 ?_)
    linarith [C.β1, C.α0]
  have k3 : |kap n X c α β| * |z.1 - zL| ≤ ε₀ * √n := by
    rw [abs_of_nonneg (sub_nonneg.2 hZ.1)]
    refine (mul_le_mul_of_nonneg_left (by linarith [hZ.2] : z.1 - zL ≤ 2 * half)
      (abs_nonneg _)).trans ?_
    refine le_of_mul_le_mul_right ?_ (sub_pos.2 hl)
    have a1 := mul_le_mul_of_nonneg_right (none_kap C).2 (by linarith : (0 : ℝ) ≤ 2 * half)
    have a2 := mul_le_mul_of_nonneg_right C.narrow u0
    linarith
  linarith

/-- Two knots in the zone have almost the same level. -/
theorem none_rise (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ) {z z' : Knot}
    (hz : z ∈ knots (Icc 0 1) X) (hZ : z.1 ∈ Icc zL zR) (hz' : z' ∈ knots (Icc 0 1) X)
    (hZ' : z'.1 ∈ Icc zL zR) (h : z.1 < z'.1) :
    |lev n c z' - lev n c z| ≤ 2 * (ε₀ * √n) := by
  have hl := C.lt
  have h1 := C.half_le
  have h2 := C.half_pos
  have e0 : 0 ≤ ε₀ * √n := mul_nonneg C.ε₀0.le (Real.sqrt_nonneg _)
  have hzL : α < zL := by rw [C.zL_eq]; linarith
  have hzR : zR < β := by rw [C.zR_eq]; linarith
  have k1 := C.flow_le z.1 ⟨hzL.le.trans hZ.1, hZ.2.trans hzR.le⟩
  have k2 := C.flow_le z'.1 ⟨hzL.le.trans hZ'.1, hZ'.2.trans hzR.le⟩
  have k3 : Bm ≤ ε₀ * √n * (1 / 2) := by
    refine C.Bm_le.trans (mul_le_mul_of_nonneg_left ?_ e0)
    linarith [C.β1, C.α0]
  have k := C.zone z hz z' hz' hZ.1 h hZ'.2
  rw [lev_sub C.hf]
  have := abs_add_le (dv f n z z') (flow f n c z'.1 - flow f n c z.1)
  have := abs_sub_le (flow f n c z'.1) F₀ (flow f n c z.1)
  rw [abs_sub_comm F₀] at this
  linarith

/-- The number of observations in units of `n`. -/
theorem none_count (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ) :
    (m : ℝ) / n ≤ p + R / √n ∧ p / 2 ≤ (m : ℝ) / n ∧ 2 * R ^ 2 * (R / √n) ≤ ε₀ * p := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast C.hn
  have u0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have uu : √(n : ℝ) * √n = n := Real.mul_self_sqrt n0.le
  have p0 : 0 < p := by
    rw [C.p_eq]; exact mul_pos (by linarith [C.c_lo]) (sub_pos.2 C.lt)
  have hm : |(m : ℝ) - n * p| ≤ R * √n := by
    have k := none_kap C
    have : (m : ℝ) - n * p = kap n X c α β * (β - α) := by
      rw [k.1, ← C.m_eq, C.p_eq]; ring
    rw [this, abs_mul, abs_of_pos (sub_pos.2 C.lt)]
    exact k.2
  have e : R * √n = n * (R / √n) := by
    field_simp; rw [sq, uu]
  have h3 : 2 * R ^ 2 * (R / √n) ≤ ε₀ * p := by
    refine le_of_mul_le_mul_left ?_ n0
    calc (n : ℝ) * (2 * R ^ 2 * (R / √n)) = 2 * R ^ 2 * (n * (R / √n)) := by ring
      _ = 2 * R ^ 3 * √n := by rw [← e]; ring
      _ ≤ _ := by linarith [C.many]
  have h4 : R / √n ≤ p / 2 := by
    have r0 : 0 ≤ R / √n := div_nonneg (by linarith [C.R1]) u0.le
    have : 1 ≤ R ^ 2 := one_le_pow₀ C.R1
    nlinarith [C.ε₀1]
  rw [e] at hm
  obtain ⟨a, b⟩ := abs_le.1 hm
  refine ⟨?_, ?_, h3⟩
  · rw [div_le_iff₀ n0]; linarith
  · rw [le_div_iff₀ n0]
    have := mul_le_mul_of_nonneg_left h4 n0.le
    linarith

/-- `kdev` close to an end of the interval, where it is `0`. -/
theorem none_end (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ) {x E : ℝ}
    {z : Knot} (hx : x ∈ Icc α β) (h0 : kdev X α β (at' X x) = 0) (hX : ∀ i, X i ≠ x)
    (hE : Err f n (Icc 0 1) X (x - g) (x + g) (ε₁ * √n)) (fx : flow f n c x = F₀)
    (hz : z ∈ knots (Icc 0 1) X) (h : |z.1 - x| ≤ g) (hF : |flow f n c z.1 - F₀| ≤ E) :
    |kdev X α β z| ≤ ε₁ * √n + E + R * g / (β - α) * √n := by
  have hl := sub_pos.2 C.lt
  have g0 := C.g0
  obtain ⟨a, b⟩ := abs_le.1 h
  have k := kdev_close (c := c) (α := α) (β := β) C.hf hX hz ⟨C.α0.trans hx.1, hx.2.trans C.β1⟩ hE
    (by linarith) (by linarith) (by linarith) (by linarith)
    (mul_nonneg C.ε₁0.le (Real.sqrt_nonneg _))
  rw [h0, sub_zero, fx] at k
  have k3 : |kap n X c α β| * |z.1 - x| ≤ R * g / (β - α) * √n := by
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    have := mul_le_mul_of_nonneg_right (none_kap C).2 g0.le
    linarith
  linarith

/-- The gain of a chain in the zone, before it is put in units of `√n`. -/
theorem none_gain (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ)
    (hT : ¬ ∃ z ∈ s, z.1 ∈ Icc zL zR) {Rl : ℝ} {r : List Knot} (hr : r ≠ [])
    (hrR : r.Pairwise Rel) (hrK : ∀ z ∈ r, z ∈ knots (Icc 0 1) X ∧ z.1 ∈ Icc zL zR)
    (hb : bins (tau f n c) r ≤ -Rl) :
    Rl ≤ 2 * (|kdev X α β (at' X zL)| + 4 * (ε₀ * √n) +
          (ε₁ * √n + 4 * (ε₀ * √n) + R * g / (β - α) * √n)) ^ 2 / ((β - α) / 2 - half - g) +
        (3 * (R * √n)) ^ 2 * (2 * half) / ((β - α) / 2) ^ 2 +
        2 * (3 * (R * √n)) * (2 * (ε₀ * √n)) / ((β - α) / 2) +
        98 * (R * √n) * (ε₀ * √n / g) := by
  have hl := C.lt
  have hh := C.half_le
  have hh0 := C.half_pos
  have g0 := C.g0
  have g8 := C.g8
  have hδ := C.δg
  have δ0 := C.δ0
  have ezL := C.zL_eq
  have ezR := C.zR_eq
  have α0 := C.α0
  have β1 := C.β1
  set U := √(n : ℝ)
  have U0 : 0 ≤ U := Real.sqrt_nonneg _
  have e0 : 0 ≤ ε₀ * U := mul_nonneg C.ε₀0.le U0
  have r0 : 0 ≤ R * U := mul_nonneg (by linarith [C.R1]) U0
  have er : 10 * (ε₀ * U) ≤ R * U := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [C.R1, C.ε₀1]) U0
  have hBm : 16 * Bm ≤ ε₀ * U := by
    have := mul_le_mul_of_nonneg_left (by linarith : half / 2 ≤ 1 / 16) e0
    linarith [C.Bm_le]
  have hc1 : ∀ t ∈ Icc α (α + g), flow f n c t = F₀ := fun t ht =>
    C.const t ⟨ht.1, by linarith [ht.2]⟩ (Or.inl (by linarith [ht.2]))
  have hc2 : ∀ t ∈ Icc (β - g) β, flow f n c t = F₀ := fun t ht =>
    C.const t ⟨by linarith [ht.1], ht.2⟩ (Or.inr (by linarith [ht.1]))
  obtain ⟨u, P, mm, Q, v, hF⟩ := frame C.hf C.hn C.hs ⟨α0, by linarith⟩ ⟨by linarith, β1⟩ g0 δ0
    (by linarith) (by linarith) C.near.1 C.near.2 hc1 hc2 C.flow_le C.Bm0 C.glob e0 C.left₀ C.right₀
  set E := 2 * (ε₀ * U + δ / g * (R * U + Bm)) with hEd
  have E0 : 0 ≤ E := by have := C.Bm0; positivity
  have E4 : E ≤ 4 * (ε₀ * U) := by
    have k1 : δ / g * (R * U + Bm) ≤ δ / g * ((R + 1) * U) := by
      have := mul_le_mul_of_nonneg_right C.ε₀1 U0
      gcongr; linarith
    have k2 : δ / g * ((R + 1) * U) ≤ ε₀ * U := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ U0
      rw [div_mul_eq_mul_div, div_le_iff₀ g0]; exact C.δε
    linarith
  obtain ⟨hPw, hPk⟩ := hF.pairwise C.hs.1
  have hPQ : P.1 < Q.1 := by linarith [hF.P_hi, hF.Q_lo]
  have hP := hPk P (by simp)
  have hQ := hPk Q (by simp)
  obtain ⟨r₀, rt, h0⟩ := List.exists_cons_of_ne_nil hr
  obtain ⟨rt', r₁, h1⟩ := (TameBins.FlatPiece.snoc_cases r).resolve_left hr
  have hT' : ∀ z ∈ mm, z.1 ∉ Icc zL zR := fun z hz hz' =>
    hT ⟨z, by rw [hF.eq]; simp [hz], hz'⟩
  have key := none_chain C.hf C.hn C.hs hF g0 E0 C.Bm0 (by linarith) (by linarith) (by linarith)
    (fun t ht h => C.const t ht (h.imp (by intro h; linarith) (by intro h; linarith)))
    C.flow_le C.glob hT' h0 h1 hrR hrK
  obtain ⟨k0, z0⟩ := hrK r₀ (by simp [h0])
  obtain ⟨k1, z1⟩ := hrK r₁ (by simp [h1])
  have h01 : r₀ = r₁ ∨ r₀.1 < r₁.1 := by
    have m1 : r₁ ∈ r₀ :: rt := by rw [← h0, h1]; simp
    rcases List.mem_cons.1 m1 with h | h
    · exact Or.inl h.symm
    · rw [h0] at hrR
      exact Or.inr ((List.pairwise_cons.1 hrR).1 _ h).1
  have hz : |lev n c r₁ - lev n c r₀| ≤ 2 * (ε₀ * U) := by
    rcases h01 with h | h
    · rw [h, sub_self, abs_zero]; positivity
    · exact none_rise C k0 z0 k1 z1 h
  have hZ : r₀.1 ≤ r₁.1 := h01.elim (fun h => h ▸ le_rfl) le_of_lt
  have hKp := none_end C ⟨le_rfl, hl.le⟩ kdev_left (fun i => (C.no i).1) C.left₁
    (hc1 α ⟨le_rfl, by linarith⟩) hP
    (abs_le.2 ⟨by linarith [hF.P_lo], by linarith [hF.P_hi]⟩) (hF.P_flow.trans E4)
  have hKq := none_end C ⟨hl.le, le_rfl⟩ (kdev_right hl) (fun i => (C.no i).2.2.2) C.right₁
    (hc2 β ⟨by linarith, le_rfl⟩) hQ
    (abs_le.2 ⟨by linarith [hF.Q_lo], by linarith [hF.Q_hi]⟩) (hF.Q_flow.trans E4)
  have hW := lev_le C.hf C.glob hP hQ hPQ hF.P_flow hF.Q_flow
  have hab : |(lev n c r₀ - lev n c P) + (lev n c Q - lev n c r₁)| ≤ 3 * (R * U) := by
    have e : (lev n c r₀ - lev n c P) + (lev n c Q - lev n c r₁) =
      (lev n c Q - lev n c P) - (lev n c r₁ - lev n c r₀) := by ring
    rw [e]
    have := abs_sub (lev n c Q - lev n c P) (lev n c r₁ - lev n c r₀)
    linarith
  have hTT : 8 * (R * U + 2 * (E + Bm)) * (E / g) + 4 * (R * U + 2 * (E + Bm)) * ((E + Bm) / g) ≤
      98 * (R * U) * (ε₀ * U / g) := by
    have w1 : R * U + 2 * (E + Bm) ≤ 2 * (R * U) := by linarith
    have w2 : 8 * E + 4 * (E + Bm) ≤ 49 * (ε₀ * U) := by linarith
    have w3 := C.Bm0
    calc _ = (R * U + 2 * (E + Bm)) * ((8 * E + 4 * (E + Bm)) / g) := by ring
      _ ≤ 2 * (R * U) * (49 * (ε₀ * U) / g) := by gcongr
      _ = _ := by ring
  refine none_alg (ΔL := r₀.1 - P.1) (ΔR := Q.1 - r₁.1) (ΔZ := r₁.1 - r₀.1)
    (by linarith) (by linarith [z0.1, hF.P_hi]) (by linarith [z1.2, hF.Q_lo]) (by linarith)
    (by linarith [z0.1, z1.2]) (by linarith)
    (by linarith [z0.1, hF.P_hi, z1.2, hF.Q_lo])
    (lev_kdev P r₀) (lev_kdev r₁ Q) (none_zone C k0 z0) (none_zone C k1 z1) hKp hKq hz hab ?_
  have e1 : lev n c r₀ - lev n c P + (lev n c r₁ - lev n c r₀) + (lev n c Q - lev n c r₁) =
    lev n c Q - lev n c P := by ring
  have e2 : r₀.1 - P.1 + (r₁.1 - r₀.1) + (Q.1 - r₁.1) = Q.1 - P.1 := by ring
  rw [e1, e2]
  linarith

/-- **No knot in the zone.** Then the relief is at most `4 * ti ^ 2`, up to `phiN`. -/
theorem none_one (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ)
    (hT : ¬ ∃ z ∈ s, z.1 ∈ Icc zL zR) :
    rel ≤ 4 * ti ^ 2 + phiN R ε₁ g ε₀ δ (β - α) p := by
  have hl := sub_pos.2 C.lt
  have n0 : (0 : ℝ) < n := by exact_mod_cast C.hn
  have U0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have uu : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  have R0 : 0 ≤ R := by linarith [C.R1]
  have p0 : 0 < p := by rw [C.p_eq]; exact mul_pos (by linarith [C.c_lo]) hl
  refine le_of_forall_pos_le_add fun η hη => ?_
  rcases C.row η hη with h | ⟨r, hr, hrR, hrK, hb⟩
  · have := phiN_nonneg (δ := δ) R0 C.ε₁0.le C.g0.le C.ε₀0.le hl.le p0.le
    nlinarith [sq_nonneg ti]
  have key := none_gain C hT hr hrR hrK hb
  obtain ⟨m1, m2, m3⟩ := none_count C
  set U := √(n : ℝ)
  set K := kdev X α β (at' X zL)
  have hd : |K / U| ≤ 2 * R := by
    rw [abs_div, abs_of_pos U0, div_le_iff₀ U0]
    linarith [none_dev C]
  have hti : ti ^ 2 = (K / U) ^ 2 / (m / n) := by
    rw [C.tilt_eq, div_pow, uu, div_div_div_cancel_right₀ n0.ne']
  have H := none_real (δ := δ) (r := rel - η) (T := 98 * R * ε₀ / g) R0 hd hl C.c_lo C.c_hi C.p_eq
    rfl (by linarith [C.half_le, C.g8]) C.half_pos.le C.g0 (div_nonneg R0 U0.le) m1 m2 m3 C.narrow₂
    C.ε₀0.le C.ε₁0.le rfl le_rfl (by
      refine le_of_mul_le_mul_left ?_ n0
      refine (by linarith : (n : ℝ) * (c * (rel - η)) ≤ _).trans (key.trans_eq ?_)
      have a : |K| = U * |K / U| := by
        rw [abs_div, abs_of_pos U0]; field_simp
      rw [a, ← uu]
      ring)
  rw [hti]
  linarith

end TwoNormal.Decide

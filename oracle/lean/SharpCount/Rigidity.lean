module

public import SharpCount.BlockMean

/-! # Rigidity

Lemma 13 of the note: `rigidity`. The file puts the constants together, sums the blocks for one
path (`chain_blocks`), and takes the mean (`block_mean`). -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
namespace Mesh
open GeneralPilot SharpRisk

/-- The second difference of the tilted risk is the mean of the pathwise one. -/
theorem risk_gap {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (η : ℝ) (m : ℕ) :
    Integrable (fun g => gp a δ η (path δ g) 0 m) gaussLaw ∧
    2 * modelRisk 1 1 δ m - tiltRisk a 1 1 δ η m - tiltRisk a 1 1 δ (-η) m =
      ∫ g, gp a δ η (path δ g) 0 m ∂gaussLaw := by
  have i0 := (best_cst_integrable hδ 0 m).const_mul 2
  have i1 := best_til_integrable ha hδ η (Nat.zero_le m)
  have i2 := best_til_integrable ha hδ (-η) (Nat.zero_le m)
  have e (g : ℕ → ℝ) : gp a δ η (path δ g) 0 m = 2*best (cst δ (path δ g)) 0 m -
      best (til a δ η (path δ g)) 0 m - best (til a δ (-η) (path δ g)) 0 m := rfl
  simp only [e]
  refine ⟨(i0.sub i1).sub i2, ?_⟩
  rw [modelRisk_eq hδ, tiltRisk_eq hδ, tiltRisk_eq hδ, ← integral_const_mul]
  exact ((integral_sub (i0.sub i1) i2).trans (congrArg (· - _) (integral_sub i0 i1))).symm

/-- The bookkeeping for one block. l is its length. -/
theorem block_total {a ϑ x γ η l S w κ K : ℝ} {N Nw : ℕ} (ha : 0 < a) (hϑ : 0 < ϑ) (hη : 0 < η)
    (hγ : γ ≤ ϑ*a*x/576) (hl : l = 4*N*S + Nw*w) (hS : 0 ≤ S) (hw : K ≤ w) (hK : 0 ≤ K)
    (hκ : κ ≤ ϑ/8*K) (h1 : a*x ≤ 3*(η*l)) (h2 : 32/a ≤ ϑ/8*(Nw*K)) (h3 : 4*N*S/a ≤ ϑ/8*(Nw*K)) :
    2*(12*γ + 16*(η/a)) + η*(4*N*S/a) + η*(Nw*κ) + Nw*(η*(w/a)*(2*(a*ϑ/16))) +
      2*(η*(l/a)*(a*ϑ/16)) ≤ 7*(ϑ/8)*(η*l) := by
  have hw0 : 0 ≤ w := hK.trans hw
  have k1 : Nw*K ≤ l := by
    have : (Nw:ℝ)*K ≤ Nw*w := by gcongr
    have : 0 ≤ 4*(N:ℝ)*S := by positivity
    linarith
  have k2 : ϑ/8*(Nw*K) ≤ ϑ/8*l := by gcongr
  have t1 : 24*γ ≤ ϑ/8*(η*l) := by
    have : ϑ*(a*x) ≤ ϑ*(3*(η*l)) := by gcongr
    linarith
  have t2 : 32*(η/a) ≤ ϑ/8*(η*l) := by
    calc _ = η*(32/a) := by ring
      _ ≤ η*(ϑ/8*l) := by gcongr; exact h2.trans k2
      _ = _ := by ring
  have t3 : η*(4*N*S/a) ≤ ϑ/8*(η*l) := by
    calc _ ≤ η*(ϑ/8*l) := by gcongr; exact h3.trans k2
      _ = _ := by ring
  have t4 : η*(Nw*κ) ≤ ϑ/8*(η*l) := by
    calc _ ≤ η*(Nw*(ϑ/8*K)) := by gcongr
      _ = η*(ϑ/8*(Nw*K)) := by ring
      _ ≤ η*(ϑ/8*l) := by gcongr
      _ = _ := by ring
  have t5 : Nw*(η*(w/a)*(2*(a*ϑ/16))) ≤ ϑ/8*(η*l) := by
    calc _ = ϑ/8*(η*(Nw*w)) := by field_simp; ring
      _ ≤ ϑ/8*(η*l) := by
        gcongr
        have : 0 ≤ 4*(N:ℝ)*S := by positivity
        linarith
  have t6 : 2*(η*(l/a)*(a*ϑ/16)) = ϑ/8*(η*l) := by field_simp; ring
  have hl0 : 0 ≤ l := le_trans (by positivity) k1
  have t7 : 0 ≤ ϑ/8*(η*l) := by positivity
  rw [t6]
  generalize η*(4*N*S/a) = A at *
  generalize Nw*(η*(w/a)*(2*(a*ϑ/16))) = A' at *
  linarith

end Mesh

open GeneralPilot SharpRisk Mesh

/-- **Rigidity** (Lemma 13). The tilted risk is almost linear in η near zero, with an error that is
small compared with η times the length of the chain. The constants do not depend on the mesh. -/
theorem rigidity {a ϑ : ℝ} (ha : 0 < a) (hϑ : 0 < ϑ) : ∃ η L δ₀ : ℝ, 0 < η ∧ 0 < L ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      2 * modelRisk 1 1 δ m - tiltRisk a 1 1 δ η m - tiltRisk a 1 1 δ (-η) m ≤
        ϑ * η * (m*δ) := by
  have hϑ' : 0 < a*ϑ/16 := by positivity
  obtain ⟨Y, K, s, σ, r, ρ, t, x, κ, n, hY, hK, hs0, hr, hr1, hρ, hρ1, ht, hx, hx1, hxt, hκ0, hκ,
    hκ1, hwin⟩ := window_constants ha hϑ' (show 0 < ϑ/8 by positivity)
  set γ := min (1/64) (ϑ*a*x/576)
  have hγ : 0 < γ := by positivity
  have hγ1 : γ ≤ 1/64 := min_le_left _ _
  have hγ2 : γ ≤ ϑ*a*x/576 := min_le_right _ _
  obtain ⟨N, L, δ₁, hN, hL, hδ₁, hδ₁', hpin⟩ := pin_constants hγ hγ1 hϑ'
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set Nw := ⌈(64*N*L+256)/(a*ϑ)/K⌉₊
  have hNw : (64*N*L+256)/(a*ϑ) ≤ Nw*K := (div_le_iff₀ (by linarith)).1 (Nat.le_ceil _)
  set R := 8*N*L + Nw*(3*K) with hR
  have hNL : 2 ≤ N*L := by nlinarith
  have hNwK : (0:ℝ) ≤ Nw*K := by positivity
  have hR16 : 16 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  set η := a*x/R with hη
  have hη0 : 0 < η := by positivity
  have hηR : η*R = a*x := by rw [hη]; field_simp
  refine ⟨η, 8*R/(a*ϑ), min (min δ₁ (1/64)) (min (γ/2) (r/2)), hη0, by positivity, by positivity,
    fun δ m hδ hδ0 hm => ?_⟩
  have d1 : δ ≤ δ₁ := hδ0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ ≤ 1/64 := hδ0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ ≤ γ/2 := hδ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : δ ≤ r/2 := hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the cell length and the length of the neighbourhoods, in mesh cells
  obtain ⟨H, hH1, hH2⟩ : ∃ H : ℕ, r/2 ≤ H*δ ∧ H*δ ≤ r := by
    have e1 := Nat.floor_le (show 0 ≤ r/δ by positivity)
    have e2 := (Nat.lt_floor_add_one (r/δ)).le
    rw [le_div_iff₀ hδ] at e1
    rw [div_le_iff₀ hδ] at e2
    exact ⟨⌊r/δ⌋₊, by linarith, e1⟩
  obtain ⟨Λ, hΛ1, hΛ2⟩ : ∃ Λ : ℕ, L ≤ Λ*δ ∧ Λ*δ ≤ 2*L := by
    have e1 := (div_le_iff₀ hδ).1 (Nat.le_ceil (L/δ))
    have e2 := (Nat.ceil_lt_add_one (show 0 ≤ L/δ by positivity)).le
    refine ⟨⌈L/δ⌉₊, e1, ?_⟩
    calc _ ≤ (L/δ+1)*δ := by gcongr
      _ = L + δ := by field_simp
      _ ≤ _ := by linarith
  have hH : 0 < H := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hH1; linarith
  obtain ⟨w1, w2, w3, w4⟩ := hwin δ H hδ (by linarith) hH hH1 hH2
  set B := 4*N*Λ + Nw*(2*n*H) with hB
  set l := (B:ℝ)*δ with hl
  have hl' : l = 4*N*(Λ*δ) + Nw*(2*n*(H*δ)) := by rw [hl, hB]; push_cast; ring
  have hlR : l ≤ R := by
    have e1 : 4*N*(Λ*δ) ≤ 4*N*(2*L) := by gcongr
    have e2 : Nw*(2*n*(H*δ)) ≤ Nw*(3*K) := by gcongr
    rw [hl', hR]; linarith
  have hRl : R ≤ 3*l := by
    have e1 : 4*N*L ≤ 4*N*(Λ*δ) := by gcongr
    have e2 : Nw*K ≤ Nw*(2*n*(H*δ)) := by gcongr
    rw [hl', hR]; linarith
  have hl0 : 0 < l := by linarith
  have hB0 : 0 < B := Nat.pos_of_ne_zero fun h => by
    rw [hl, h, Nat.cast_zero, zero_mul] at hl0; exact lt_irrefl _ hl0
  have hend (b : ℕ) : coreEnd b Λ N n H Nw + 2*N*Λ = b + B := by
    unfold coreEnd wst; rw [hB]; ring
  have hlen (b : ℕ) : len a δ η b (b+B) = η*(l/a) := by
    unfold len wid; push_cast; rw [hl]; ring
  have hj (j : ℕ) : (j+1)*B = j*B+B := by ring
  set M := m/B
  have hM : M*B ≤ m := Nat.div_mul_le_self m B
  have hM' : m ≤ M*B + B := (Nat.lt_div_mul_add hB0).le
  set Z := fun j => blockBound a δ γ t ρ Y σ η κ m (j*B) Λ N n H Nw
  -- the mean over one block
  have hmean : ∀ j < M, Integrable (Z j) gaussLaw ∧
      ∫ g, Z j g ∂gaussLaw ≤ 7*(ϑ/8)*(η*l) := by
    intro j hjM
    have hjm : j*B + B ≤ m := by rw [← hj]; exact (Nat.mul_le_mul_right B hjM).trans hM
    have hend' := hend (j*B)
    obtain ⟨i1, i2⟩ := block_mean (a := a) (κ := κ) (t := t) (ρ := ρ) (Y := Y) (σ := σ) (m := m)
      (b := j*B) (Λ := Λ) (N := N) (n := n) (H := H) (Nw := Nw) hη0.le ha hδ (fun i hi => by
        have a1 : wst (j*B+2*N*Λ) n H i + 2*n*H ≤ coreEnd (j*B) Λ N n H Nw := by
          have : wst (j*B+2*N*Λ) n H i + 2*n*H = j*B+2*N*Λ + (i+1)*(2*n*H) := by unfold wst; ring
          rw [this]; unfold coreEnd wst; gcongr; omega
        have a2 : j*B+2*N*Λ ≤ wst (j*B+2*N*Λ) n H i := Nat.le_add_right _ _
        refine w4 (wst (j*B+2*N*Λ) n H i) m _ _ (pick_measurable _ _ _ _ _)
          (pick_measurable _ _ _ _ _) (fun g => ?_) (fun g => ?_) (fun g => ?_)
          (fun k _ g θ => pick_shift hN θ (.inl (a2.trans (Nat.le_add_right _ _))) g)
          (fun k hk g θ => pick_shift hN θ (.inr ?_) g)
        · have := pick_le (δ := δ) (γ := γ) (Λ := Λ) (b := j*B) hN g; omega
        · have := pick_ge (δ := δ) (γ := γ) (Λ := Λ) (N := N) (b := coreEnd (j*B) Λ N n H Nw) g
          omega
        · have := pick_le (δ := δ) (γ := γ) (Λ := Λ) (b := coreEnd (j*B) Λ N n H Nw) hN g
          omega
        · have : k*H+H ≤ 2*n*H := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right H hk
          omega) (fun c => hpin δ Λ c m hδ d1 hΛ1)
    refine ⟨i1, i2.trans ?_⟩
    rw [hend', hlen]
    refine block_total (x := x) (K := K) ha hϑ hη0 hγ2 hl' (by positivity) w1 (by linarith) hκ
      ?_ ?_ ?_
    · rw [← hηR]
      calc η*R ≤ η*(3*l) := by gcongr
        _ = _ := by ring
    · have : 32/a = ϑ/8*(256/(a*ϑ)) := by field_simp; norm_num
      rw [this]
      gcongr
      refine le_trans ?_ hNw
      gcongr; nlinarith
    · calc 4*N*(Λ*δ)/a ≤ 4*N*(2*L)/a := by gcongr
        _ = ϑ/8*(64*N*L/(a*ϑ)) := by field_simp; ring
        _ ≤ _ := by
          gcongr
          refine le_trans ?_ hNw
          gcongr; linarith
  -- all blocks, for one path
  obtain ⟨g1, g2⟩ := risk_gap ha hδ η m
  have hpath (g : ℕ → ℝ) : gp a δ η (path δ g) 0 m ≤
      ∑ j ∈ Finset.range M, Z j g + len a δ η (M*B) m := by
    refine chain_blocks (Z := fun j => Z j g) ha hδ hη0.le hM fun j hjM => ?_
    have hjm : j*B + B ≤ m := by rw [← hj]; exact (Nat.mul_le_mul_right B hjM).trans hM
    have hηa : η/a = x/R := by rw [hη]; field_simp
    have h := block_case (a := a) (m := m) (b := j*B) (Nw := Nw) (κ := κ) (K := 3*K) ha hδ d2 hγ
      hγ1 d3 hη0.le
      (by rw [hηa, div_le_iff₀ hR0]; linarith) hY hH hN (hL.trans hΛ1) (by rw [hend]; exact hjm)
      (by linarith) w2 hx.le hx1 (by
        rw [hend, hlen, ← mul_div_assoc, div_le_iff₀ ha]
        calc η*l ≤ η*R := by gcongr
          _ = _ := by rw [hηR]; ring) hρ.le hρ1 ht hxt hs0 hκ0 w3 hκ1 g
    rwa [hend, ← hj] at h
  have hint : Integrable (fun g => ∑ j ∈ Finset.range M, Z j g + len a δ η (M*B) m) gaussLaw :=
    (integrable_finsetSum _ fun j hjM => (hmean j (Finset.mem_range.1 hjM)).1).add
      (integrable_const _)
  rw [g2]
  refine (integral_mono g1 hint hpath).trans ?_
  rw [integral_add (integrable_finsetSum _ fun j hjM => (hmean j (Finset.mem_range.1 hjM)).1)
    (integrable_const _), integral_finsetSum _ fun j hjM => (hmean j (Finset.mem_range.1 hjM)).1,
    integral_const, probReal_univ, one_smul]
  have s1 : ∑ j ∈ Finset.range M, ∫ g, Z j g ∂gaussLaw ≤ M*(7*(ϑ/8)*(η*l)) := by
    refine (Finset.sum_le_sum fun j hjM => (hmean j (Finset.mem_range.1 hjM)).2).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have s2 : M*l ≤ m*δ := by
    rw [hl, ← mul_assoc]; gcongr; exact_mod_cast hM
  have s3 : len a δ η (M*B) m ≤ ϑ/8*(η*(m*δ)) := by
    have e1 : wid δ (M*B) m ≤ R := by
      have : ((m:ℕ):ℝ) ≤ ((M*B+B : ℕ):ℝ) := Nat.cast_le.2 hM'
      refine le_trans ?_ hlR
      unfold wid
      rw [hl]; gcongr; push_cast at this ⊢; linarith
    have e2 : R/a ≤ ϑ/8*(m*δ) := by
      rw [div_le_iff₀ (by positivity)] at hm
      rw [div_le_iff₀ ha]; linarith
    calc _ ≤ η*(R/a) := by unfold len; gcongr
      _ ≤ η*(ϑ/8*(m*δ)) := by gcongr
      _ = _ := by ring
  have s4 : 7*(ϑ/8)*η*(M*l) ≤ 7*(ϑ/8)*η*(m*δ) := by gcongr
  linarith

end OracleCount.SharpCount

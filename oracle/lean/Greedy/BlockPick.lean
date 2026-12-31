import Greedy.BlockClass
import Greedy.FewTheorem

/-!
# Blocks with a slope that is not small

The numbers in `steep` can be chosen once for all blocks with chord slope at least κ (`sharp_env`). In
units of n^(-1/3) the block has width A. Apart from the cost of the mesh, the loss is then at most
(1+slope²)(θA+H) with θ as small as we like and H independent of A.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval Topology
noncomputable section
namespace GreedyBlock

open GreedyStuck GreedyStarts

/-- Choice of the spacing s, the number D of sites per cell and the number R. -/
theorem pick_params {L C1 r d₀ T₀ θ M : ℝ} (hL : 0 ≤ L) (hd : 0 < d₀) (hT : 0 < T₀) (hθ : 0 < θ)
    (hM : 0 ≤ M) : ∃ s : ℝ, ∃ D R : ℕ, 1 ≤ s ∧ d₀ ≤ 2*s ∧ 2 ≤ D ∧ 32*s ≤ D*d₀ ∧ 0 < R ∧
      √(√(M*(C1*(r/s)^16))) ≤ 1 ∧ L*(4*√(√(M*(C1*(r/s)^16)))/T₀) ≤ θ/2 ∧ L*(6*M*(D:ℝ)^2/(s*R)) ≤ θ/2 := by
  have h0 : Tendsto (fun s : ℝ => √(√(M*(C1*(r/s)^16)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => r/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (((h1.pow 16).const_mul C1).const_mul M).sqrt.sqrt
    simpa using h2
  have h1 : Tendsto (fun s : ℝ => L*(4*√(√(M*(C1*(r/s)^16)))/T₀)) atTop (𝓝 0) := by
    simpa using ((h0.const_mul 4).div_const T₀).const_mul L
  obtain ⟨s, s1, s2, s3, s4⟩ := ((h0.eventually_le_const one_pos).and ((h1.eventually_le_const (half_pos hθ)).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop (d₀/2))))).exists
  obtain ⟨D, hD⟩ := exists_nat_ge (max 2 (32*s/d₀))
  have h2 : Tendsto (fun R : ℕ => L*(6*M*(D:ℝ)^2/(s*R))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := 6*M*(D:ℝ)^2)).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by linarith : 0 < s))
    simpa using this.const_mul L
  obtain ⟨R, r1, r2⟩ := ((h2.eventually_le_const (half_pos hθ)).and (eventually_gt_atTop 0)).exists
  refine ⟨s, D, R, s3, by linarith, by exact_mod_cast (le_max_left _ _).trans hD, ?_, r2, s1, s2, r1⟩
  have := (le_max_right _ _).trans hD
  rwa [div_le_iff₀ hd] at this

/-- The mean cost of a mesh block, with all errors of the mesh. -/
def meshCost (A : ℝ) (f g : ℝ → ℝ) (n N m : ℕ) (d ε : ℝ) (J : ℕ) : ℝ :=
  (1+ε)*(1+3*ε)*(∫ X, SharpRisk.blockOpt f X N m J ∂iidLaw (densLaw f) n) + meshMean A g n N m d ε J

theorem cube_root {n : ℕ} : ((n:ℝ)^(1/3:ℝ))^3 = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

/-- The cost apart from the mesh. Here y is the bias in the units of the mesh and Z the ratio in the chance
to miss a place. -/
theorem extra_cost {C C1 v b₀ b T₀ m d₀ s W y w B D R θ q Z : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (hv0 : 0 < v)
    (hb₀0 : 0 < b₀) (hT' : 0 < T₀) (hm : 0 ≤ m) (hd₀ : 0 < d₀) (hs0 : 0 < s) (hR0 : 0 < R) (hW0 : 0 < W)
    (hB : 0 ≤ B) (hw : 0 ≤ w) (b1 : B ≤ W/s) (y1 : b₀^2*T₀^3/64 ≤ y) (y2 : y ≤ b^2*T₀^3) (hq : b^2 ≤ q)
    (k3 : w ≤ 4*W/T₀) (hz : b₀^2*(s*d₀^2) ≤ Z)
    (g1 : √(√((m+1)*(C1*(v/(b₀^2*d₀^2)/s)^16))) ≤ 1)
    (g2 : C*(1+(64*v/(b₀^2*T₀^3))^4)*(T₀^3+v)*(4*√(√((m+1)*(C1*(v/(b₀^2*d₀^2)/s)^16)))/T₀) ≤ θ/2)
    (g3 : C*(1+(64*v/(b₀^2*T₀^3))^4)*(T₀^3+v)*(6*(m+1)*D^2/(s*R)) ≤ θ/2) :
    C*(1+(v/y)^4)*(y+v)*(9 + 2*((m+1)*(3*D^2*B/R)) + (w+1)*√(√((m+1)*(C1*(v/Z)^16)))) ≤
      (1+q)*(θ*W + 10*(C*(1+(64*v/(b₀^2*T₀^3))^4)*(T₀^3+v))) := by
  set L := C*(1+(64*v/(b₀^2*T₀^3))^4)*(T₀^3+v) with hL
  set γ := √(√((m+1)*(C1*(v/(b₀^2*d₀^2)/s)^16))) with hγ
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) y1
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hq0 : 0 ≤ q := (sq_nonneg b).trans hq
  have k1 : C*(1+(v/y)^4)*(y+v) ≤ L*(1+q) := by
    have h3 : v/y ≤ 64*v/(b₀^2*T₀^3) := by
      calc v/y ≤ v/(b₀^2*T₀^3/64) := div_le_div_of_nonneg_left hv0.le (by positivity) y1
        _ = _ := by field_simp
    have h4 : y+v ≤ (T₀^3+v)*(1+q) := by
      have h5 : b^2*T₀^3 ≤ q*T₀^3 := mul_le_mul_of_nonneg_right hq (by positivity)
      have h6 : 0 ≤ v*q := by positivity
      have h7 : 0 ≤ T₀^3 := by positivity
      linarith
    calc _ ≤ C*(1+(64*v/(b₀^2*T₀^3))^4)*((T₀^3+v)*(1+q)) := by gcongr
      _ = _ := by rw [hL]; ring
  have k2 : √(√((m+1)*(C1*(v/Z)^16))) ≤ γ := by
    have h3 : v/Z ≤ v/(b₀^2*d₀^2)/s := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hv0.le (by positivity) (le_trans (by linarith) hz)
    have h4 : (v/Z)^16 ≤ (v/(b₀^2*d₀^2)/s)^16 := pow_le_pow_left₀ (by positivity) h3 16
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hC1) (by positivity)))
  have k4 : 9 + 2*((m+1)*(3*D^2*B/R)) + (w+1)*√(√((m+1)*(C1*(v/Z)^16)))
      ≤ 10 + W*(6*(m+1)*D^2/(s*R)) + W*(4*γ/T₀) := by
    have h3 : 2*((m+1)*(3*D^2*B/R)) ≤ W*(6*(m+1)*D^2/(s*R)) := by
      calc _ ≤ 2*((m+1)*(3*D^2*(W/s)/R)) := by gcongr
        _ = _ := by field_simp; ring
    have h4 := mul_le_mul (add_le_add_left k3 1) k2 (Real.sqrt_nonneg _) (by positivity : 0 ≤ 4*W/T₀+1)
    have h5 : (4*W/T₀+1)*γ = W*(4*γ/T₀)+γ := by ring
    linarith
  calc _ ≤ L*(1+q)*(10 + W*(6*(m+1)*D^2/(s*R)) + W*(4*γ/T₀)) := mul_le_mul k1 k4 (by positivity) (by positivity)
    _ = (1+q)*(W*(L*(6*(m+1)*D^2/(s*R)) + L*(4*γ/T₀)) + 10*L) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
        rw [mul_comm θ W]; exact mul_le_mul_of_nonneg_left (by linarith) hW0.le

set_option maxHeartbeats 1600000 in
/-- **A block with a steep chord**, with the numbers chosen once for all n and all blocks. -/
theorem sharp_env : ∃ A : ℝ, 0 < A ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (v κ θ d₀ ε : ℝ) (T₀ m : ℕ), 1 ≤ v → 0 < κ → 0 < θ →
    0 < d₀ → 0 < T₀ → 0 < m → 0 < ε → ε ≤ 1/3 → d₀ ≤ ε*T₀/(2*m) →
    ∃ A₀ H τ : ℝ, ∃ K₀ : ℕ, 1 ≤ A₀ ∧ 0 ≤ H ∧ 0 < τ ∧ ∀ᶠ n : ℕ in atTop, ∀ (P Q t : ℝ) (js : List ℕ),
      1 ∈ js → 0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) →
      (∀ j ∈ js, 0 < j ∧ A₀*j ≤ (Q-P)*(n:ℝ)^(1/3:ℝ)) → K₀ ≤ GreedyFew.oddCount js →
      κ ≤ |chord f P Q| → 4*v ≤ n*(chord f P Q)^2*(Q-P)^3 → n*t ≤ τ →
      (Q-P)^2*(∫ x in P..Q, (g x - chord f P Q)^2) ≤ t →
      ∃ Js : Finset ℕ, (∀ J ∈ Js, J < SharpRisk.blocks T₀ n ∧ P ≤ (J:ℝ)/SharpRisk.blocks T₀ n ∧
        ((J:ℝ)+1)/SharpRisk.blocks T₀ n ≤ Q) ∧
      ∃ c : (Fin n → ℝ) → ℝ, Integrable c (iidLaw (densLaw f) n) ∧ (∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ c X) ∧
        n*∫ X, c X ∂iidLaw (densLaw f) n ≤
          ∑ J ∈ Js, meshCost A f g n (SharpRisk.blocks T₀ n) m (d₀/(n:ℝ)^(1/3:ℝ)) ε J +
            (1+(chord f P Q)^2)*(θ*((Q-P)*(n:ℝ)^(1/3:ℝ))+H) ∧
        Covers f n P Q js (Close f P Q t) c := by
  obtain ⟨A, C, C1, hA, hC, hC1, HS⟩ := steep
  refine ⟨A, hA, fun f g hD v κ θ d₀ ε T₀ m hv1 hκ hθ hd₀ hT₀ hm hε hε1 hdε => ?_⟩
  have hT' : (0:ℝ) < T₀ := by exact_mod_cast hT₀
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 < v := by linarith
  set b₀ := κ/2 with hb₀
  have hb₀0 : 0 < b₀ := by positivity
  set L := C*(1+(64*v/(b₀^2*T₀^3))^4)*((T₀:ℝ)^3+v) with hL
  have hL0 : 0 ≤ L := by positivity
  obtain ⟨s, D, R, s1, s2, D1, D2, R1, g1, g2, g3⟩ := pick_params (C1 := C1) (r := v/(b₀^2*d₀^2)) hL0 hd₀ hT' hθ
    (by positivity : 0 ≤ (m:ℝ)+1)
  have hs0 : 0 < s := by linarith
  have hR0 : (0:ℝ) < R := by exact_mod_cast R1
  set γ := √(√(((m:ℝ)+1)*(C1*(v/(b₀^2*d₀^2)/s)^16))) with hγ
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  set τ := min (v/3276800) (min (b₀^2*T₀^3/64/3276800) (b₀^2*(s*d₀^2)/1638400)) with hτ
  refine ⟨2*s+T₀, 10*L, τ, R^3, by linarith, by positivity, by positivity, ?_⟩
  have hN2 := (SharpRisk.blocks_mul_tendsto hT₀).eventually_le_const (by norm_num : (1:ℝ) < 2)
  have hTT := SharpRisk.cbrt_tendsto
  filter_upwards [hN2, eventually_ge_atTop 2, hTT.eventually_ge_atTop (max 4 (2*((2+∫ x in (0:ℝ)..1, g x^2)*d₀)))] with n e1 hn e2
  intro P Q t js h1 hP hPQ hQ hv hjs hK hκc hs ht hr
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT4 : 4 ≤ T := (le_max_left _ _).trans e2
  have hT0 : 0 < T := by linarith
  have hT3 : T^3 = n := cube_root
  have hTn := le_max_right _ _ |>.trans e2
  set N := SharpRisk.blocks T₀ n with hN
  have hN0 : 0 < N := SharpRisk.blocks_pos hT₀ (by omega)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have n1 : T ≤ N*T₀ := SharpRisk.blocks_mul_ge hT₀ n
  have n2 : N*T₀ ≤ 2*T := by
    rw [Real.rpow_neg hn'.le, ← hT, ← div_eq_mul_inv, div_le_iff₀ hT0] at e1; exact e1
  have hw : 0 < Q-P := sub_pos.mpr hPQ
  set W := (Q-P)*T with hW
  have hWA : 2*s+T₀ ≤ W := by have := (hjs 1 h1).2; simpa using this
  -- the number of nominal cells
  set B := ⌊W/s⌋₊ with hB
  have b1 : (B:ℝ) ≤ W/s := Nat.floor_le (by positivity)
  have b2 : W/(2*s) ≤ B := by
    have h3 := Nat.lt_floor_add_one (W/s)
    have h4 : 1 ≤ W/(2*s) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h5 : W/s = W/(2*s)+W/(2*s) := by field_simp; ring
    rw [← hB] at h3; linarith
  have hB' : (0:ℝ) < B := lt_of_lt_of_le (by positivity) b2
  have hB0 : 0 < B := by exact_mod_cast hB'
  have b3 : s/T ≤ (Q-P)/B := by
    rw [div_le_div_iff₀ hT0 hB', ← hW]; rw [le_div_iff₀ hs0] at b1; linarith
  have b4 : (Q-P)/B ≤ 2*s/T := by
    rw [div_le_div_iff₀ hB' hT0, ← hW]; rw [div_le_iff₀ (by positivity)] at b2; linarith
  have hjB : ∀ j ∈ js, 0 < j ∧ j ≤ B := fun j hj => ⟨(hjs j hj).1, Nat.le_floor (by
    rw [le_div_iff₀ hs0]
    have h3 := (hjs j hj).2
    have h4 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have h5 : (j:ℝ)*s ≤ (2*s+T₀)*j := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) h4
    exact h5.trans h3)⟩
  -- the slope
  set b := |chord f P Q|/2 with hb
  have hcb : |chord f P Q| = 2*b := by rw [hb]; ring
  have hc2 : (chord f P Q)^2 = 4*b^2 := by rw [← sq_abs, hcb]; ring
  have hbb : b₀ ≤ b := by rw [hb, hb₀]; linarith
  have hb0 : 0 < b := by linarith
  have hbb2 : b₀^2 ≤ b^2 := pow_le_pow_left₀ hb₀0.le hbb 2
  rw [hc2] at hs
  -- the threshold
  have ht0 : 0 ≤ t := (mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg hPQ.le fun x _ => sq_nonneg _)).trans hr
  have t1 : t ≤ v/3276800/n := by rw [le_div_iff₀ hn', mul_comm]; exact ht.trans (min_le_left _ _)
  have t2 : t ≤ b₀^2*T₀^3/64/3276800/n := by
    rw [le_div_iff₀ hn', mul_comm]; exact ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t3 : t ≤ b₀^2*(s*d₀^2)/1638400/n := by
    rw [le_div_iff₀ hn', mul_comm]; exact ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the unit of the mesh
  have u1 : (T₀:ℝ)^3/64/n ≤ (1/(2*N))^3 := by
    have h3 : T₀/(4*T) ≤ 1/(2*(N:ℝ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc (T₀:ℝ)^3/64/n = (T₀/(4*T))^3 := by rw [div_pow, mul_pow, hT3]; field_simp; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 3
  have u2 : (1/(2*(N:ℝ)))^3 ≤ (T₀:ℝ)^3/n := by
    have h3 : 1/(2*(N:ℝ)) ≤ T₀/T := by
      have h4 : 0 ≤ (N:ℝ)*T₀ := by positivity
      rw [div_le_div_iff₀ (by positivity) hT0]; linarith
    calc (1/(2*(N:ℝ)))^3 ≤ (T₀/T)^3 := pow_le_pow_left₀ (by positivity) h3 3
      _ = _ := by rw [div_pow, hT3]
  set y := n*b^2*(1/(2*(N:ℝ)))^3 with hy
  have y1 : b₀^2*T₀^3/64 ≤ y := by
    calc b₀^2*T₀^3/64 = n*b₀^2*((T₀:ℝ)^3/64/n) := by field_simp
      _ ≤ y := by rw [hy]; gcongr
  have y2 : y ≤ b^2*T₀^3 := by
    calc y ≤ n*b^2*((T₀:ℝ)^3/n) := by rw [hy]; gcongr
      _ = _ := by field_simp
  have hdm : d₀/T ≤ ε*(1/((N:ℝ)*m)) := by
    rw [div_le_iff₀ hT0]
    refine hdε.trans ?_
    rw [show ε*(1/((N:ℝ)*m))*T = ε*T/(N*m) by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ε*T₀*(N*m) = ε*m*(N*T₀) := by ring
      _ ≤ ε*m*(2*T) := by gcongr
      _ = _ := by ring
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  have hz : s*d₀^2 ≤ n*((Q-P)/B)*(d₀/T)^2 := by
    calc s*d₀^2 = n*(s/T)*(d₀/T)^2 := by rw [← hT3]; field_simp
      _ ≤ _ := by gcongr
  obtain ⟨Js, J1, c, c1, c2, c3, c4⟩ := HS f g hD n N m D B R P Q v b (d₀/T) ε t js hn hN0 hm h1 hP hPQ hQ hv hb0
    (by positivity) (by rw [mul_div_assoc', div_le_iff₀ hT0]; linarith) hε hε1 hdm
    (by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      have h3 : 2*(N:ℝ) ≤ 4*T := by
        have h5 : (1:ℝ) ≤ T₀ := by exact_mod_cast hT₀
        have h6 := le_mul_of_one_le_right hN'.le h5
        linarith
      have h4 : 4*T ≤ T^3 := by
        have h5 := mul_le_mul_of_nonneg_right (mul_le_mul hT4 (by linarith : (1:ℝ) ≤ T) zero_le_one hT0.le) hT0.le
        calc 4*T = 4*1*T := by ring
          _ ≤ T*T*T := h5
          _ = _ := by ring
      have h7 : (n:ℝ) ≤ n*v := le_mul_of_one_le_right hn'.le hv1
      rw [hT3] at h4; linarith)
    (by
      rw [div_le_iff₀ (by positivity)]
      have h3 : (T₀:ℝ) ≤ W := by linarith
      by_contra hc
      rw [not_le] at hc
      have h4 : (Q-P)*(2*N)*T₀ < T₀ := by
        have := mul_lt_mul_of_pos_right hc hT'; rwa [one_mul] at this
      have h5 : (Q-P)*(2*T) ≤ (Q-P)*(2*N)*T₀ := by
        have := mul_le_mul_of_nonneg_left n1 hw.le; linarith
      have h6 : (Q-P)*(2*T) = 2*W := by rw [hW]; ring
      linarith)
    (by
      have h3 : b₀^2*(T₀^3/64/n) ≤ b^2*(1/(2*(N:ℝ)))^3 := by gcongr
      have h4 : 3276800*(b₀^2*T₀^3/64/3276800/n) = b₀^2*(T₀^3/64/n) := by field_simp
      linarith)
    D1 hB0 hjB R1 (by
      refine hK.trans ?_
      unfold GreedyFew.oddCount
      refine le_trans (Finset.card_le_card fun x hx => ?_) (List.toFinset_card_le _)
      rw [List.mem_toFinset] at hx ⊢; exact List.mem_eraseDups.mpr hx)
    (by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left b3 zero_le_two)
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hT0]; exact s2)
    (by
      refine (mul_le_mul_of_nonneg_left b4 (by norm_num)).trans ?_
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hT0]; linarith)
    (by
      have h3 : 1 ≤ n*v*(s/T) := by
        rw [← hT3, show T^3*v*(s/T) = T^2*(v*s) by field_simp]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_mul_of_one_le_of_one_le hv1 s1)
      exact h3.trans (by gcongr))
    (by
      have h3 : b₀^2*(s*d₀^2/n) ≤ b^2*((Q-P)/B)*(d₀/T)^2 := by
        have h4 : s*d₀^2/n ≤ ((Q-P)/B)*(d₀/T)^2 := by rw [div_le_iff₀ hn']; linarith
        rw [mul_assoc]; gcongr
      have h4 : 1638400*(b₀^2*(s*d₀^2)/1638400/n) = b₀^2*(s*d₀^2/n) := by field_simp
      linarith)
  have hW0 : 0 < W := by positivity
  have hBn : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hwN : 0 ≤ (Q-P)*(2*N) := by positivity
  have hq2 : b^2 ≤ (chord f P Q)^2 := by rw [hc2]; linarith [sq_nonneg b]
  have hden : b₀^2*(s*d₀^2) ≤ n*b^2*((Q-P)/B)*(d₀/T)^2 := by
    calc _ ≤ b^2*(n*((Q-P)/B)*(d₀/T)^2) := mul_le_mul hbb2 hz (by positivity) (sq_nonneg b)
      _ = _ := by ring
  have k3 : (Q-P)*(2*N) ≤ 4*W/T₀ := by
    rw [le_div_iff₀ hT']
    have := mul_le_mul_of_nonneg_left n2 hw.le
    rw [hW]; linarith
  refine ⟨Js, J1, c, c1, c2, c3.trans (add_le_add_right ?_ _), c4.mono fun a β hl => ?_⟩
  · exact extra_cost hC hC1 hv0 hb₀0 hT' hm'.le hd₀ hs0 hR0 hW0 hBn hwN b1 y1 y2 hq2 k3 hden g1 g2 g3
  · have h3 : v/n ≤ b^2*(Q-P)^3 := by rw [div_le_iff₀ hn']; linarith
    have h5 : 48*(v/3276800/n) ≤ v/n := by
      rw [div_right_comm]
      have : 0 < v/n := by positivity
      linarith
    have h4 := slope_range hD hPQ hb0.le (by linarith) hr hl
    obtain ⟨h6, h7⟩ := slope_between hcb hb0.le h4
    exact ⟨h6, h7, hl⟩

end GreedyBlock

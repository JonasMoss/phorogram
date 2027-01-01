module

public import VarRough.RoughCount
public import CountClt.LimitChain
import Mathlib.Tactic

/-! # A best partition for a rough target is nearly optimal for the smooth density

The costs for the targets F and φ differ by a small part, for all partitions of a window at once.
So a best partition for F is optimal for φ up to a small error (`rough_fit`), and the comparison
with the mesh still holds (`winFit_chain_near`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure OracleCount.CLT

variable {f g F G φ γ : ℝ → ℝ} {n k : ℕ} {X : Fin n → ℝ} {B P : Bins} {u v e τ : ℝ}

/-- The squared errors for two targets. -/
theorem sqErr_change (hF : Continuous F) (hφ : Continuous φ) (X : Fin n → ℝ) (hB : FreePartition B)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hτ : 0 < τ) {d : ℝ}
    (hd : ∀ x ∈ Icc u v, |F x - φ x| ≤ d) :
    sqErr F X B u v ≤ (1+τ)*sqErr φ X B u v + (1+1/τ)*(d^2*(v-u)) := by
  have i1 := hist_err_int hF X hB hu huv hv
  have i2 := hist_err_int hφ X hB hu huv hv
  have e : (1+1/τ)*(d^2*(v-u)) = ∫ _ in u..v, (1+1/τ)*d^2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [sqErr, sqErr, e, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i2.const_mul _) intervalIntegrable_const]
  refine intervalIntegral.integral_mono_on huv i1
    ((i2.const_mul _).add intervalIntegrable_const) fun x hx => ?_
  have h1 : (F x - φ x)^2 ≤ d^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd x hx) 2
  have h2 : (1+1/τ)*(F x - φ x)^2 ≤ (1+1/τ)*d^2 := by gcongr
  refine le_trans ?_ (add_le_add_right h2 _)
  have h3 : 0 ≤ (τ*(histogram X B x - φ x) + (F x - φ x))^2/τ := by positivity
  have e3 : (1+τ)*(histogram X B x - φ x)^2 + (1+1/τ)*(F x - φ x)^2 -
      (histogram X B x - F x)^2 = (τ*(histogram X B x - φ x) + (F x - φ x))^2/τ := by
    field_simp; ring
  linarith

/-- **A best partition for F is nearly optimal for φ.** -/
theorem rough_fit {L Λ ε : ℝ} {u v : ℕ → ℝ} (hR : RoughOn F G φ γ u v) (h : Smooth φ γ)
    (hs : WinSeq φ γ L u v) (hL : 0 < L) (hΛ : 0 < Λ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ∀ (X : Fin n → ℝ) B, binCost φ n (draw n X) (u n, v n) ≤ Λ*φ (u n) →
        WinFit F X (u n) (v n) ((n:ℝ)⁻¹^3) B → WinFit φ X (u n) (v n) (ε*φ (u n)) B ∧
          n*sqErr F X B (u n) (v n) ≤ (2*Λ+3*ε)*φ (u n) := by
  obtain ⟨σ, c, C, hσ, hc, hC, hb⟩ := h.bounds
  let τ := min 1 (ε/(6*Λ))
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτε : 3*τ*Λ ≤ ε/2 := by
    have h1 : τ ≤ ε/(6*Λ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  -- the total change in units of f
  let A := (2*L)^3*C/c^2
  have hA : 0 < A := by positivity
  let κ := √(ε*c/(16*(1+1/τ)*A))
  have hκ : 0 < κ := by positivity
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)⁻¹^3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
  filter_upwards [hR.near κ hκ, hs.len.eventually_lt_const (show L < 2*L by linarith),
    hsmall.eventually_lt_const (show 0 < ε*c/16 by positivity), eventually_gt_atTop 0]
    with n hn hl hsm hn0 X B hc0 hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hu := hs.mem_left n
  have huv := hs.lt n
  have hw := sub_pos.mpr huv
  obtain ⟨b1, b2, b3, b4⟩ := hb _ hu
  have hℓ := h.unitLen_pos hn0 hu
  rw [div_lt_iff₀ hℓ] at hl
  let q := (1+1/τ)*((κ*(v n - u n))^2*(v n - u n))
  have hq0 : 0 ≤ q := by positivity
  have hnq : n*q ≤ ε*c/16 := by
    have h1 : n*(v n - u n)^3 ≤ A := by
      have h2 : (v n - u n)^3 ≤ (2*L*unitLen φ γ n (u n))^3 := by gcongr
      have h3 := h.unit_cube hn0 hu
      have h4 : c^2 ≤ γ (u n)^2 := by
        have : γ (u n)^2 = (σ*γ (u n))^2 := by rcases hσ with rfl | rfl <;> ring
        rw [this]; gcongr
      have h5 : unitLen φ γ n (u n)^3*n*c^2 ≤ C := by
        calc _ ≤ unitLen φ γ n (u n)^3*n*γ (u n)^2 := by gcongr
          _ = φ (u n) := by rw [← h3]; ring
          _ ≤ C := b2
      calc _ ≤ n*(2*L*unitLen φ γ n (u n))^3 := by gcongr
        _ = (2*L)^3*(unitLen φ γ n (u n)^3*n*c^2)/c^2 := by field_simp
        _ ≤ (2*L)^3*C/c^2 := by gcongr
    have h2 : κ^2 = ε*c/(16*(1+1/τ)*A) := Real.sq_sqrt (by positivity)
    calc n*q = (1+1/τ)*κ^2*(n*(v n - u n)^3) := by unfold q; ring
      _ ≤ (1+1/τ)*κ^2*A := by gcongr
      _ = _ := by rw [h2]; field_simp
  have hq {B : Bins} (hB : FreePartition B) :
      n*sqErr F X B (u n) (v n) ≤ (1+τ)*(n*sqErr φ X B (u n) (v n)) + n*q ∧
      n*sqErr φ X B (u n) (v n) ≤ (1+τ)*(n*sqErr F X B (u n) (v n)) + n*q := by
    have h1 := sqErr_change hR.cont h.cont X hB (hs.low n) huv.le (hs.high n) hτ hn
    have h2 := sqErr_change h.cont hR.cont X hB (hs.low n) huv.le (hs.high n) hτ
      (fun x hx => by rw [abs_sub_comm]; exact hn x hx)
    have h3 := mul_le_mul_of_nonneg_left h1 hn'.le
    have h4 := mul_le_mul_of_nonneg_left h2 hn'.le
    constructor
    · refine h3.trans (le_of_eq ?_); simp only [q]; ring
    · refine h4.trans (le_of_eq ?_); simp only [q]; ring
  have hεc : ε*c ≤ ε*φ (u n) := by gcongr
  -- against a partition with cost at most Λ φ(u)
  have key {Q : Bins} (hQ : PartOn (u n) (v n) Q)
      (hQc : winCost φ n (draw n X) Q ≤ Λ*φ (u n)) :
      n*sqErr φ X B (u n) (v n) ≤ winCost φ n (draw n X) Q + ε*φ (u n) := by
    obtain ⟨B', hB', k1, k2, rfl⟩ := exists_extend hQ (hs.low n) huv (hs.high n)
    have h1 := hB.near _ hQ
    rw [winCost_part hR.cont hB' k1 k2 huv.le] at h1
    rw [winCost_part h.cont hB' k1 k2 huv.le] at hQc ⊢
    have h2 := (hq hB').1
    have h3 := (hq hB.part).2
    set a := n*sqErr φ X B' (u n) (v n)
    have h4 : (1+τ)*(n*sqErr F X B (u n) (v n)) ≤ (1+τ)*((1+τ)*a + n*q + (n:ℝ)⁻¹^3) := by
      gcongr; linarith
    have h5 : (1+τ)*(n*q + (n:ℝ)⁻¹^3) ≤ 2*(n*q + (n:ℝ)⁻¹^3) := by gcongr; linarith
    have h6 : (2*τ+τ^2)*a ≤ 3*τ*(Λ*φ (u n)) := by
      have h7 : 0 ≤ a := mul_nonneg hn'.le (sqErr_nonneg huv.le)
      have h8 : 2*τ+τ^2 ≤ 3*τ := by nlinarith
      gcongr
    have h7 : 3*τ*(Λ*φ (u n)) ≤ ε/2*φ (u n) := by
      have := mul_le_mul_of_nonneg_right hτε (hc.le.trans b1); linarith
    nlinarith
  have h0 : winCost φ n (draw n X) {(u n, v n)} ≤ Λ*φ (u n) := by simpa [winCost] using hc0
  have h0' := key (.single huv) h0
  refine ⟨⟨hB.part, hB.left, hB.right, fun Q hQ => ?_⟩, ?_⟩
  swap
  · have h1 := (hq hB.part).1
    have h2 : 0 ≤ n*sqErr φ X B (u n) (v n) := mul_nonneg hn'.le (sqErr_nonneg huv.le)
    have h3 : (1+τ)*(n*sqErr φ X B (u n) (v n)) ≤ 2*(n*sqErr φ X B (u n) (v n)) := by
      gcongr; linarith
    have h4 : 0 < ε*c := by positivity
    linarith
  rcases le_total (winCost φ n (draw n X) Q) (Λ*φ (u n)) with h1 | h1
  · exact key hQ h1
  · linarith

/-- `winFit_chain` for partitions that are optimal up to a small part of the cost. -/
theorem winFit_chain_near {L a η z ϑ : ℝ} (hL : 0 < L) (ha : 0 < a) (hz : 0 < z)
    (hϑ : 0 < ϑ) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop, ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ,
    WinSeq f g L u v → ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ),
      (iidLaw (densLaw f) n).real Eᶜ ≤ ϑ ∧
      ∀ X ∈ E, ∀ B, WinFit f X (u n) (v n) (ε*f (u n)) B → ∀ η', |η'| ≤ η →
        let W := path (L/k) (winNoise f g n (u n) (v n) k (draw n X))
        best (til a (L/k) η' W) 0 k ≤ best (cst (L/k) W) 0 k + η'*
          ((∫ x in (u n)..(v n), tri a (gap X B x/√(unitMass f g n (u n))))/
            unitLen f g n (u n)) + z := by
  obtain ⟨Λ, hΛ, hcost⟩ := winFit_cost hL (half_pos hϑ)
  obtain ⟨τ, hτ, hτ1, hτL, hR⟩ := chainErr_small (L := L) (a := a) (η := η) (Λ := Λ) hL hz
  refine ⟨τ, hτ, ?_⟩
  have hkL : ∀ᶠ k : ℕ in atTop, (L+1)/τ^2 ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [cell_event hL hτ (half_pos hϑ), hkL, eventually_gt_atTop 0]
    with k hcell hkL hk f g h u v hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkL' : (L+1)/k ≤ τ^2 := by
    rw [div_le_iff₀ (by positivity)] at hkL ⊢; linarith
  obtain ⟨s, c, C, hss, hc, hC, hb⟩ := h.bounds
  filter_upwards [hcell f g h u v hs, hcost f g h u v hs, mesh_cost h hs hL hk hτ (by linarith),
    mesh_gap h hs hL hk hτ (show 0 ≤ k*τ^2 by positivity),
    Metric.tendsto_nhds.mp hs.len τ hτ, hs.near_deriv h hc,
    eventually_gt_atTop 0]
    with n hcell hcost hmc hmg hlen hg hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  have hm := hs.mem_left n
  obtain ⟨b1, -, b3, -⟩ := hb _ hm
  have hf0 := h.pos hm
  have hD : 0 < (v n - u n)/k := div_pos (sub_pos.mpr huv) hk'
  have hga : c ≤ |g (u n)| := b3.trans ((le_abs_self _).trans_eq (by
    rcases hss with rfl | rfl <;> simp))
  have := h.prob
  let P : Set (Fin n → ℝ) := {X | ∀ i, X i ∈ Ioo (0:ℝ) 1}
  let G : Set (Fin n → ℝ) := {X | ∀ i < k,
    ∀ y ∈ Icc (pt (u n) ((v n - u n)/k) i) (pt (u n) ((v n - u n)/k) (i+1)),
      |n*massErr f X (pt (u n) ((v n - u n)/k) i) y| ≤ τ^2*√(unitMass f g n (u n))}
  let H : Set (Fin n → ℝ) := {X | binCost f n (draw n X) (u n, v n) ≤ Λ*f (u n)}
  refine ⟨P ∩ (G ∩ H), ?_, ?_⟩
  · have hP : (iidLaw (densLaw f) n).real Pᶜ = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      exact (h.obs n 0).mono fun X hX => hX.1
    have hH : (iidLaw (densLaw f) n).real Hᶜ ≤ ϑ/2 := by
      refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hcost
      intro X hX
      change ¬ _ ≤ _ at hX
      exact not_le.mp hX
    rw [compl_inter, compl_inter]
    have h1 := measureReal_union_le (μ := iidLaw (densLaw f) n) Pᶜ (Gᶜ ∪ Hᶜ)
    have h2 := measureReal_union_le (μ := iidLaw (densLaw f) n) Gᶜ Hᶜ
    have h3 : (iidLaw (densLaw f) n).real Gᶜ ≤ ϑ/2 := hcell
    linarith
  · rintro X ⟨hXP, hXG, hXH⟩ B hB η' hη' W
    have hcell' : ∀ i < k, ∀ y ∈ Icc (pt (u n) ((v n - u n)/k) i)
        (pt (u n) ((v n - u n)/k) (i+1)), |n*massErr f X (pt (u n) ((v n - u n)/k) i) y| ≤
          τ^2*√(unitMass f g n (u n)) := hXG
    have hH : binCost f n (draw n X) (u n, v n) ≤ Λ*f (u n) := hXH
    have hKB : n*sqErr f X B (u n) (v n) ≤ (Λ+1)*f (u n) := by
      have h1 := hB.single huv
      have h2 : τ*f (u n) ≤ 1*f (u n) := by gcongr; linarith
      linarith
    have hpath : ∀ i ≤ k, |n*massErr f X (u n) (pt (u n) ((v n - u n)/k) i)| ≤
        k*τ^2*√(unitMass f g n (u n)) := fun i hi => by
      refine (path_bound hD hcell' i hi).trans ?_
      rw [mul_assoc]
      have : (i:ℝ) ≤ k := by exact_mod_cast hi
      gcongr
    have main := chain_sample h hn hL hk (hs.low n) huv (hs.high n) ha hτ hτ1 hΛ
      (fun i => (hXP i).1.le) hB.part hB.left hB.right (by rw [← Real.dist_eq]; exact hlen.le)
      hτL hkL' (fun x hx => by
        have h1 := hg x hx
        have h2 := abs_sub_abs_le_abs_sub (g x) (g (u n))
        linarith) hcell' (fun i j hij hj => (hmc X i j hij hj).1)
      (fun i l j h1 h2 h3 => hmg X hpath i l j h1 h2 h3) hKB hη'
    -- the least total of the mesh
    set V := best (cst (L/k) W) 0 k
    obtain ⟨Q, hQ, hQ'⟩ := mesh_partition f hn X (u := u n) hD k
    have hvk : pt (u n) ((v n - u n)/k) k = v n := by simp only [pt]; field_simp; ring
    rw [hvk] at hQ
    have hVe : V = opt (stepOf (cst (L/k) W)) k := best_zero _ _
    have h1 : opt (cellCost f X (u n) ((v n - u n)/k)) k ≤ f (u n)*(1+τ)*V := by
      rw [hVe]
      refine opt_scale k fun i j hij hj => ?_
      have := (hmc X i j hij hj).2
      rw [div_le_iff₀ hf0] at this
      linarith
    have hK : n*sqErr f X B (u n) (v n)/f (u n) ≤ (1+τ)*V + τ := by
      rw [div_le_iff₀ hf0]
      have h2 := hB.near Q hQ
      rw [hQ'] at h2
      linarith
    have hV : V ≤ 2*Λ := by
      have h2 := opt_le (stepOf (cst (L/k) W)) hk
      rw [opt_zero, zero_add, ← hVe] at h2
      have h3 := (hmc X 0 k hk le_rfl).1
      have h4 : cellCost f X (u n) ((v n - u n)/k) 0 k = binCost f n (draw n X) (u n, v n) := by
        rw [cellCost, hvk, binCost_draw hn]; simp [pt]
      rw [h4] at h3
      have h5 : binCost f n (draw n X) (u n, v n)/f (u n) ≤ Λ := (div_le_iff₀ hf0).mpr hH
      have h6 : (1+τ)*(binCost f n (draw n X) (u n, v n)/f (u n)) ≤ (1+τ)*Λ := by gcongr
      have h7 : (1+τ)*Λ ≤ 2*Λ := by gcongr; linarith
      exact h2.trans (h3.trans (h6.trans h7))
    have e1 : (1+τ)*((1+3*τ)*(n*sqErr f X B (u n) (v n)/f (u n)) + 8*τ*(L+1) + 12*τ*(L+1)^2) ≤
        (1+τ)*((1+3*τ)*((1+τ)*V + τ) + 8*τ*(L+1) + 12*τ*(L+1)^2) := by gcongr
    have e2 : ((1+τ)*(1+3*τ)*(1+τ) - 1)*V ≤ ((1+τ)*(1+3*τ)*(1+τ) - 1)*(2*Λ) := by
      have : 0 ≤ (1+τ)*(1+3*τ)*(1+τ) - 1 := by nlinarith [mul_pos hτ hτ, pow_pos hτ 3]
      gcongr
    change _ ≤ V + η'*OracleCount.CLT.tubeMass f g a X B (u n) (u n) (v n) + z
    unfold chainErr at hR
    linarith

end OracleCount.VarRough

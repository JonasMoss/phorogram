import BiasShare.Weighted
import SharpRisk.LowerParts
import Mathlib.Tactic

/-! # The block comparison with weights, summed over the blocks

The comparison without weights holds for every sample. Here it is used for samples of size m → ∞
whose count errors for q f + 1 - q tend to t times those of X. The limit is the comparison for q²
times the bias plus t² times the noise. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.BiasShare
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {q t : ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- The least total cost depends continuously on the costs of the forward steps. -/
theorem opt_tendsto {c : ℕ → ℕ → ℕ → ℝ} {c' : ℕ → ℕ → ℝ} {m : ℕ}
    (h : ∀ i j, i < j → j ≤ m → Tendsto (fun r => c r i j) atTop (𝓝 (c' i j))) :
    Tendsto (fun r => opt (c r) m) atTop (𝓝 (opt c' m)) := by
  let u (r i j : ℕ) : ℝ := if i < j ∧ j ≤ m then c r i j else 0
  let u' (i j : ℕ) : ℝ := if i < j ∧ j ≤ m then c' i j else 0
  have h1 : Tendsto u atTop (𝓝 u') := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    by_cases hij : i < j ∧ j ≤ m
    · simpa only [u, u', ite_eq_left hij] using h i j hij.1 hij.2
    · simp only [u, u', ite_eq_right hij]; exact tendsto_const_nhds
  have h2 := ((opt_continuous (c := fun c : ℕ → ℕ → ℝ => c) (fun i j => by fun_prop) m).tendsto
    u').comp h1
  rw [opt_congr (c := c') (c' := u') fun i j a b => (ite_eq_left ⟨a, b⟩).symm]
  exact h2.congr fun r => opt_congr fun i j a b => ite_eq_left ⟨a, b⟩

theorem err_le (hD : Dens f g) (hn : 0 < n) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    |massErr f X l r| ≤ 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : 0 ≤ sampleMass X l r := by unfold sampleMass; positivity
  have h2 : sampleMass X l r ≤ 1 := by
    rw [sampleMass, div_le_one hn']
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans (by simp)
    split_ifs <;> norm_num
  have h3 := hD.mono hl
  have h4 := hD.mono hlr
  have h5 := hD.mono hr
  rw [prim_zero] at h3
  rw [hD.prim_one] at h5
  rw [massErr, abs_le]; constructor <;> linarith

theorem block_right {N J : ℕ} (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  rw [div_le_one hN]; exact_mod_cast hJ

theorem node_le_one {N m J i : ℕ} (hJ : J < N) (hm : 0 < m) (hi : i ≤ m) : node N m J i ≤ 1 :=
  (node_mono N m J hi).trans (by rw [node_end _ _ hm]; exact block_right hJ)

/-- **Weighted comparison.** Every partition B has weighted loss at least the sum of the least
weighted losses of the blocks, up to the errors of the comparison without weights. -/
theorem compare_weighted (hD : Dens f g) (h : Allowed f q t) (t1 : t ≤ 1) {ς δ : ℝ}
    (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς)
    (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {N T k : ℕ} (hN : 0 < N)
    (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (hk : 0 < k) {ω R : ℕ → ℝ}
    (hb : ∀ J < N, BlockBounds f X N T k J (ω J) (R J)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) (hB : FreePartition B) :
    ∑ J ∈ Finset.range N, n * optW q t f X N (T*k) J ≤
      (1+3*ε) * (n * lossW q t f X B) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) +
      (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * (2*ς) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  have hF := flat_dens hD h.q0 h.q1
  have q2 : q^2 ≤ 1 := pow_le_one₀ h.q0 h.q1
  have t2 : t^2 ≤ 1 := pow_le_one₀ h.t0 t1
  have hS (r : ℕ) := exists_mixed hD hX hn h r.succ_pos
  choose Y hY0 hY using hS
  have h2m : Tendsto (fun r : ℕ => 2/((r+1:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  -- the squares of the errors of Y are at most those of X, up to 8/m
  have hsq (r : ℕ) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
      massErr (flat q f) (Y r) l u ^ 2 ≤ massErr f X l u ^ 2 + 8/((r+1:ℕ):ℝ) := by
    have a1 := hY r l u hl hlu hu
    have a2 := err_le (X := X) hD hn hl hlu hu
    set e := massErr f X l u
    set d : ℝ := 2/((r+1:ℕ):ℝ)
    have hr : (1:ℝ) ≤ ((r+1:ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    have d2 : d ≤ 2 := by simp only [d]; rw [div_le_iff₀ (by linarith)]; linarith
    have d0 : 0 ≤ d := by positivity
    have a3 : |massErr (flat q f) (Y r) l u| ≤ |e| + d := by
      have b1 := abs_sub_abs_le_abs_sub (massErr (flat q f) (Y r) l u) (t*e)
      have b2 : |t*e| ≤ |e| := by
        rw [abs_mul, abs_of_nonneg h.t0]; exact mul_le_of_le_one_left (abs_nonneg _) t1
      linarith
    have a4 := pow_le_pow_left₀ (abs_nonneg _) a3 2
    rw [sq_abs] at a4
    have a5 : 8/((r+1:ℕ):ℝ) = 4*d := by simp only [d]; ring
    have := sq_abs e
    have := abs_nonneg e
    rw [a5]; nlinarith
  -- the costs converge
  have hc {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) :
      Tendsto (fun r => binLossOf (flat q f) (Y r) l u) atTop (𝓝 (cell q t f X l u)) := by
    have a1 : Tendsto (fun r => massErr (flat q f) (Y r) l u) atTop (𝓝 (t*massErr f X l u)) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun r => hY r l u hl hlu.le hu) h2m)
    have a2 := ((a1.pow 2).div_const (u-l)).const_add (bias (flat q f) l u)
    have e : bias (flat q f) l u + (t*massErr f X l u)^2/(u-l) = cell q t f X l u := by
      rw [flat_bias hD.cont hlu, cell]; ring
    rw [e] at a2
    exact a2.congr fun r => (binLossOf_bias hF.cont (Y r) hlu).symm
  have hopt (J : ℕ) (hJ : J < N) : Tendsto (fun r => opt (fun i j => binLossOf (flat q f) (Y r)
      (node N (T*k) J i) (node N (T*k) J j)) (T*k)) atTop (𝓝 (optW q t f X N (T*k) J)) :=
    opt_tendsto fun i j hij hj => hc (node_nonneg _ _ _ _) (node_strict hN hm J hij)
      (node_le_one hJ hm hj)
  have hloss : Tendsto (fun r => histLoss (flat q f) (Y r) B) atTop (𝓝 (lossW q t f X B)) := by
    simp only [hB.histLoss_cont _ hF.cont]
    exact tendsto_finsetSum _ fun e he => hc (hB.proper e he).1 (hB.proper e he).2.1
      (hB.proper e he).2.2
  have hwin : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, (q*g x) ^ 2 ≤ ς := fun N a w hw a1 a2 a3 => by
    refine (Finset.sum_le_sum fun J _ => ?_).trans (hδ N a w hw a1 a2 a3)
    refine intervalIntegral.integral_mono_on (by linarith) (hF.sq _ _) (hD.sq _ _) fun x _ => ?_
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) q2
  let c := 8*((N:ℝ)*T)
  have hbY (r : ℕ) (J : ℕ) (hJ : J < N) : BlockBounds (flat q f) (Y r) N T k J
      (((r+1:ℕ):ℝ)/n * ω J + c) (((r+1:ℕ):ℝ)/n * R J + 4*c*k) := by
    have hr : (0:ℝ) < ((r+1:ℕ):ℝ) := by positivity
    have hq {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
        (((r+1:ℕ):ℝ) * massErr (flat q f) (Y r) l u)^2 * (N*T) / ((r+1:ℕ):ℝ) ≤
          ((r+1:ℕ):ℝ)/n * ((n * massErr f X l u)^2 * (N*T) / n) + c := by
      have a := mul_le_mul_of_nonneg_left (hsq r hl hlu hu)
        (show 0 ≤ ((r+1:ℕ):ℝ)*((N:ℝ)*T) by positivity)
      refine (Eq.trans_le ?_ a).trans_eq ?_
      · field_simp
      · simp only [c]; field_simp
    refine ⟨fun i hi y hy => ?_, fun b hb' i hi j hj hij hik => ?_⟩
    · refine (hq (node_nonneg _ _ _ _) hy.1 (hy.2.trans (node_le_one hJ hm hi))).trans ?_
      gcongr
      exact (hb J hJ).cell i hi y hy
    · have h1 := (hb J hJ).base b hb' i hi j hj hij hik
      have hij' : (k:ℝ) ≤ (j:ℝ)-i := by
        have : ((i+k:ℕ):ℝ) ≤ j := by exact_mod_cast hik
        push_cast at this; linarith
      have hw : 0 < (j:ℝ)-i := hk'.trans_le hij'
      have h2 := hq (node_nonneg N (T*k) J i) (node_mono N (T*k) J (show i ≤ j by omega))
        (node_le_one hJ hm hj)
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (k:ℝ)/((j:ℝ)-i) by positivity)
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((r+1:ℕ):ℝ)/n by positivity)
      have h5 : c * ((k:ℝ)/((j:ℝ)-i)) ≤ c*k := by
        have : (k:ℝ)/((j:ℝ)-i) ≤ 1 := (div_le_one hw).2 hij'
        have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
        have : 0 ≤ c := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
      calc _ = (((r+1:ℕ):ℝ) * massErr (flat q f) (Y r) (node N (T*k) J i) (node N (T*k) J j))^2 *
            (N*T) / ((r+1:ℕ):ℝ) * ((k:ℝ)/((j:ℝ)-i)) := by field_simp
        _ ≤ _ := h3
        _ = ((r+1:ℕ):ℝ)/n * ((n * massErr f X (node N (T*k) J i) (node N (T*k) J j))^2 *
            (N*T) * k / (n * ((j:ℝ)-i))) + c * ((k:ℝ)/((j:ℝ)-i)) := by field_simp
        _ ≤ _ := by linarith
  -- the comparison for Y, times n/m
  have hcmp (r : ℕ) : ∑ J ∈ Finset.range N, n * opt (fun i j => binLossOf (flat q f) (Y r)
        (node N (T*k) J i) (node N (T*k) J j)) (T*k) ≤
      (1+3*ε) * (n * histLoss (flat q f) (Y r) B) +
      8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) + (∑ J ∈ Finset.range N, R J) +
      2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς) +
      (8*T/(ε*η^2) * (N*c) + N*(4*c*k)) * n/2 * (2/((r+1:ℕ):ℝ)) := by
    have hr : (0:ℝ) < ((r+1:ℕ):ℝ) := by positivity
    have a := compare_sum hF hwin r.succ_pos (hY0 r) hN hT hTδ hk (hbY r) hε hε1 hη hkη hB
    have e1 : ∑ J ∈ Finset.range N, blockOpt (flat q f) (Y r) N (T*k) J =
        ((r+1:ℕ):ℝ) * ∑ J ∈ Finset.range N, opt (fun i j => binLossOf (flat q f) (Y r)
          (node N (T*k) J i) (node N (T*k) J j)) (T*k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ => opt_smul _ hr.le _
    have e2 : ∫ x in (0:ℝ)..1, (q*g x)^2 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one (hF.sq _ _) (hD.sq _ _) fun x _ => ?_
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) q2
    have e3 := mul_le_mul_of_nonneg_left e2
      (show 0 ≤ 2*η*((r+1:ℕ):ℝ)/((N:ℝ)^2*T) by positivity)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at a
    rw [e1] at a
    have a2 := mul_le_mul_of_nonneg_left (a.trans (add_le_add_left (add_le_add_right e3 _) _))
      (show 0 ≤ (n:ℝ)/((r+1:ℕ):ℝ) by positivity)
    rw [← Finset.mul_sum]
    refine (Eq.trans_le ?_ a2).trans_eq ?_
    · field_simp
    · field_simp
      ring
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun J hJ =>
    (hopt J (Finset.mem_range.1 hJ)).const_mul (n:ℝ)) ?_ (Eventually.of_forall hcmp)
  have h1 := (((((hloss.const_mul (n:ℝ)).const_mul (1+3*ε)).add_const
    (8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J))).add_const (∑ J ∈ Finset.range N, R J)).add_const
    (2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2))).add_const (9*n/((N:ℝ)*T)^2 * (2*ς))
  have h2 := h1.add (h2m.const_mul ((8*T/(ε*η^2) * (N*c) + N*(4*c*k)) * n/2))
  rwa [mul_zero, add_zero] at h2

end OracleCount.BiasShare

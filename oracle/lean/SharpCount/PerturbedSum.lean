module

public import SharpCount.PerturbedBlock
public import SharpRisk.LowerParts

/-! # The perturbed comparison summed over the blocks

The blocks inside the intervals of an atlas get the tilted cost, and all other blocks the plain
cost. The sum of the block optima is bounded for every partition and every θ at once. The errors
depend on the sample only, once the loss of the partition is bounded. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-! ### Atlases -/

/-- Finitely many intervals (l,r) with numbers α, |α| ≥ c, such that f' is close to α on (l,r). -/
structure Atlas (g : ℝ → ℝ) (c ς : ℝ) (I : Finset (ℝ × ℝ × ℝ)) : Prop where
  proper : ∀ e ∈ I, e.1 ≤ e.2.1
  slope : ∀ e ∈ I, c ≤ |e.2.2|
  small : ∑ e ∈ I, ∫ x in e.1..e.2.1, |g x - e.2.2| ≤ ς

/-- Block J of N blocks lies in one interval of the family. -/
def Inside (I : Finset (ℝ × ℝ × ℝ)) (N J : ℕ) : Prop :=
  ∃ e ∈ I, e.1 ≤ (J:ℝ)/N ∧ ((J:ℝ)+1)/N ≤ e.2.1

/-- One calm set for all intervals. -/
theorem Atlas.calm {c ς : ℝ} {I : Finset (ℝ × ℝ × ℝ)} (h : Atlas g c ς I) (hD : Dens f g)
    (hc : 0 < c) : ∃ O, MeasurableSet O ∧ volume O ≤ ENNReal.ofReal (32/c*ς) ∧
      ∀ e ∈ I, Calm g e.2.2 e.1 e.2.1 O := by
  have H : ∀ e ∈ I, ∃ O, MeasurableSet O ∧ Calm g e.2.2 e.1 e.2.1 O ∧
      volume O ≤ ENNReal.ofReal (32/|e.2.2| * ∫ x in e.1..e.2.1, |g x - e.2.2|) := fun e he =>
    hD.exists_calm (abs_pos.mp (hc.trans_le (h.slope e he))) (h.proper e he)
  choose! O h1 h2 h3 using H
  refine ⟨⋃ e ∈ I, O e, Finset.measurableSet_biUnion _ h1, ?_, fun e he y hy =>
    h2 e he y fun hO => hy (mem_iUnion₂.mpr ⟨e, he, hO⟩)⟩
  have h0 (e) (he : e ∈ I) : 0 ≤ ∫ x in e.1..e.2.1, |g x - e.2.2| :=
    intervalIntegral.integral_nonneg_of_forall (h.proper e he) fun _ => abs_nonneg _
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h3).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun e he => mul_nonneg (by positivity) (h0 e he)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.small (by positivity : 0 ≤ 32/c))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right ?_ (h0 e he)
  exact div_le_div_of_nonneg_left (by norm_num) hc (h.slope e he)

/-- The parts of a set in the blocks. -/
theorem sum_parts {O : Set ℝ} (hO : MeasurableSet O) (hv : volume O ≠ ⊤) (N : ℕ) :
    ∑ J ∈ Finset.range N, volume.real (O ∩ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N)) ≤ volume.real O := by
  have h1 (J : ℕ) : volume.real (O ∩ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N)) =
      volume.real (O ∩ Ioc ((J:ℝ)/N) (((J:ℝ)+1)/N)) :=
    measureReal_congr (Filter.EventuallyEqSet.inter (by rfl) Ioc_ae_eq_Icc.symm)
  simp only [h1]
  rw [← measureReal_biUnion_finset ?_ (fun J _ => hO.inter measurableSet_Ioc)
    (fun J _ => ((measure_mono inter_subset_left).trans_lt hv.lt_top).ne)]
  · exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_left) hv
  · intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have key (a b : ℕ) (hab : a < b) (ha : x ≤ ((a:ℝ)+1)/N) (hb : (b:ℝ)/N < x) : False := by
      have : ((a:ℝ)+1)/N ≤ (b:ℝ)/N := by gcongr; exact_mod_cast hab
      linarith
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h hx.2.2 hy.2.1
    · exact key j i h hy.2.2 hx.2.1

/-! ### One block in the coordinates of [0,1] -/

/-- The hypotheses of the local comparison for block J. -/
theorem block_setting (hD : Dens f g) (hn : 0 < n) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B)
    {N T k J : ℕ} (hT : 5 ≤ T) (hk : 0 < k) (hJ : J < N) {ω R ε η : ℝ}
    (hb : BlockBounds f X N T k J ω R) (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hη : η ≤ 1)
    (hkη : 1 ≤ ε*η*k) :
    Setting f g X B T k ((J:ℝ)/N) (1/((N:ℝ)*(T*k:ℕ))) (1/((N:ℝ)*T)) ε η ω R := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have he : (J:ℝ)/N + T*(1/((N:ℝ)*T)) = ((J:ℝ)+1)/N := by field_simp
  exact
    { dens := hD, n_pos := hn, obs := hX, part := hB, k_pos := hk, five := hT
      D_pos := by push_cast; positivity
      unit := by push_cast; field_simp
      left := by positivity
      right := by rw [he, div_le_one hN]; exact_mod_cast hJ
      ε_pos := hε, ε_le := hε1, η_le := hη, fine := hkη
      cell := fun i hi y hy => by
        have h := hb.cell i hi y (by rwa [node_pt, node_pt])
        rw [node_pt, div_le_iff₀ hn', ← le_div_iff₀ (by positivity)] at h
        exact h.trans_eq (by ring)
      base := fun i j hj hij h => by
        have hik : i ≤ T*k := by omega
        have h1 : ∃ b ∈ ({0, k, T*k-k, T*k} : Finset ℕ), i = b ∨ j = b := by
          rcases hij with h | h | h | h
          · exact ⟨_, by simp, Or.inl h⟩
          · exact ⟨k, by simp, Or.inl h⟩
          · exact ⟨T*k-k, by simp, Or.inr h⟩
          · exact ⟨T*k, by simp, Or.inr h⟩
        obtain ⟨b, hbm, h1⟩ := h1
        have h2 := hb.base b hbm i hik j hj h1 h
        have h3 : (0:ℝ) < (j:ℝ)-i := by
          rw [sub_pos]; exact_mod_cast (show i < j by omega)
        rw [node_pt, node_pt] at h2
        refine le_of_eq_of_le ?_ h2
        push_cast
        field_simp }

/-- The right side of `block_compare`. -/
def blockBound (f g : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (N T J : ℕ) (ε η ω R : ℝ) : ℝ :=
  (1+3*ε) * (n * ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2) +
      8*T/(ε*η^2)*ω + R + 2*η*n/((N:ℝ)^2*T) * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * ((∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), g x ^ 2) +
        ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, g x ^ 2)

/-- `tilt_block` in the coordinates of [0,1]. -/
theorem tilt_block_compare (hD : Dens f g) (hn : 0 < n) (hX : ∀ i, 0 ≤ X i)
    (hB : FreePartition B) {N T k J : ℕ} (hT : 5 ≤ T) (hk : 0 < k) (hJ : J < N)
    {ω R ε η a hi Q ς c : ℝ} (hb : BlockBounds f X N T k J ω R) (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) (ha : 0 < a) (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi)
    (hNT : (n:ℝ)^(1/3:ℝ) ≤ N*T) (hQ : 0 < Q) (hς : 0 < ς) (hς1 : ς ≤ 1/2) (hc : 0 < c)
    {O : Set ℝ} {I : Finset (ℝ × ℝ × ℝ)} (hI : ∀ e ∈ I, c ≤ |e.2.2|)
    (hO : ∀ e ∈ I, Calm g e.2.2 e.1 e.2.1 O) (hin : Inside I N J) (θ : ℝ) :
    tiltOpt a θ f X N (T*k) J ≤ blockBound f g X B N T J ε η ω R +
      θ*histTube a f X B ((J:ℝ)/N) (((J:ℝ)+1)/N) +
      |θ| * blockErr a hi g O n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η ω Q ς c
        (n * sqErr f X B ((J:ℝ)/N) (((J:ℝ)+1)/N)) := by
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have he : (J:ℝ)/N + T*(1/((N:ℝ)*T)) = ((J:ℝ)+1)/N := by field_simp
  obtain ⟨e, heI, h1, h2⟩ := hin
  have h := tilt_block (block_setting hD hn hX hB hT hk hJ hb hε hε1 hη hkη) ha hhi
    (by rw [mul_one_div]; exact div_le_one_of_le₀ hNT (by positivity)) hQ hς hς1 hc (hI e heI)
    (hO e heI) h1 (by rw [he]; exact h2) θ
  rw [he] at h
  have e0 : tiltOpt a θ f X N (T*k) J =
      opt (tiltCost a θ f X ((J:ℝ)/N) (1/((N:ℝ)*(T*k:ℕ)))) (T*k) := by
    unfold tiltOpt tiltCost
    simp only [blockCost_pt, blockTube_pt]
  have e1 : 2*η*n*(1/((N:ℝ)*T))*(T*(1/((N:ℝ)*T))) = 2*η*n/((N:ℝ)^2*T) := by field_simp
  have e2 : 9*(n:ℝ)*(1/((N:ℝ)*T))^2 = 9*n/((N:ℝ)*T)^2 := by field_simp
  have e3 : 3*(1/((N:ℝ)*T)) = 3/((N:ℝ)*T) := by ring
  have e4 : compareBound f g X B T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η ω R =
      blockBound f g X B N T J ε η ω R := by
    unfold compareBound blockBound
    rw [he, e1, e2, e3]
    rfl
  rw [e0, ← e4]
  exact h

/-! ### Sums -/

/-- The bounds of `block_compare` summed over all blocks. -/
theorem sum_blockBound (hD : Dens f g) {ς δ : ℝ} (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς)
    (hB : FreePartition B) {N T : ℕ} (hN : 0 < N) (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (ω R : ℕ → ℝ)
    (ε η : ℝ) :
    ∑ J ∈ Finset.range N, blockBound f g X B N T J ε η (ω J) (R J) ≤
      (1+3*ε) * (n * histLoss f X B) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) +
      (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * (2*ς) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hw : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
    refine le_of_eq_of_le ?_ hTδ; field_simp
  have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := block_end_le hJ
  have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast hij
  have h1 := hδ N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by positivity, by
      have := hcell J hJ; rw [add_div] at this; linarith⟩)
    (fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith)
  have h2 := hδ N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                     rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
  simp only [sub_add_cancel] at h2
  have h4 := sum_blocks hN (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl)
  have h5 := sum_blocks hN (hD.sq 0 1)
  simp only [blockBound, Finset.sum_add_distrib, ← Finset.mul_sum, h4, h5]
  have h6 : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h6
  change _ ≤ (1+3*ε) * (n * ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) + _ + _ + _ + _
  linarith

/-- A bound for the sum of the block errors. H is the scaled loss of the partition, V the measure
of the calm set, Ω the sum of the cell errors and γ the energy of f. -/
def totalErr (a hi : ℝ) (n N T : ℕ) (ε η Q ς c δ H V Ω γ : ℝ) : ℝ :=
  (n:ℝ)^(1/3:ℝ)*(hi/N) * (1/a * (H/Q + V*(N/ς) + H*(40*(N:ℝ)^3/(n*(c^2*ς^3))))) +
    (n:ℝ)^(1/3:ℝ)*(hi/N) * (1/a^2 * (N*δ + Ω/δ + 3/2*√(2*η)*(N*(1+2*Q) + 8*T/(ε*η^2)*Ω +
      2*η*n/((N:ℝ)^2*T)*γ))) + 2*((n:ℝ)^(1/3:ℝ)*(hi*(ς+3/T))*(1/a))

theorem sqrt_le_mean {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) : 2*√x ≤ δ + x/δ := by
  have h1 : 0 ≤ (√x-δ)^2/δ := by positivity
  have h2 : (√x-δ)^2/δ = x/δ - 2*√x + δ := by
    rw [sub_sq, Real.sq_sqrt hx]; field_simp
  linarith

/-- The sum of the block errors. -/
theorem sum_blockErr (hD : Dens f g) (hn : 0 < n) (hB : FreePartition B) {N T : ℕ} (hN : 0 < N)
    (hT : 0 < T) {a hi ε η Q ς c δ : ℝ} {ω : ℕ → ℝ} (hω : ∀ J < N, 0 ≤ ω J) (ha : 0 < a)
    (hhi : 0 ≤ hi) (hε : 0 < ε) (hη : 0 < η) (hQ : 0 < Q) (hς : 0 < ς) (hδ : 0 < δ)
    {O : Set ℝ} (hO : MeasurableSet O) (hv : volume O ≠ ⊤) :
    ∑ J ∈ Finset.range N, blockErr a hi g O n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η (ω J) Q ς c
        (n * sqErr f X B ((J:ℝ)/N) (((J:ℝ)+1)/N)) ≤
      totalErr a hi n N T ε η Q ς c δ (n*histLoss f X B) (volume.real O)
        (∑ J ∈ Finset.range N, ω J) (∫ x in (0:ℝ)..1, g x ^ 2) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hTU : (T:ℝ)*(1/((N:ℝ)*T)) = 1/N := by field_simp
  have he (J : ℕ) : (J:ℝ)/N + 1/N = ((J:ℝ)+1)/N := by ring
  set t := (n:ℝ)^(1/3:ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  have hsq := sum_blocks hN (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl)
  have hen := sum_blocks hN (hD.sq 0 1)
  let q (J : ℕ) : ℝ := n * sqErr f X B ((J:ℝ)/N) (((J:ℝ)+1)/N)
  let G (J : ℕ) : ℝ := en g ((J:ℝ)/N) (((J:ℝ)+1)/N)
  let v (J : ℕ) : ℝ := volume.real (O ∩ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N))
  have hG (J : ℕ) : 0 ≤ G J := en_nonneg (by gcongr; linarith)
  -- one block
  have one (J) (hJ : J ∈ Finset.range N) :
      blockErr a hi g O n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η (ω J) Q ς c (q J) ≤
      t*(hi/N) * (1/a * (q J/Q + v J*(N/ς) + q J*(40*(N:ℝ)^3/(n*(c^2*ς^3))))) +
      t*(hi/N) * (1/a^2 * (δ + ω J/δ + 3/2*√(2*η)*((1+2*Q) + 8*T/(ε*η^2)*ω J +
        2*η*n/((N:ℝ)^2*T)*G J))) + 2*(t*(hi*((ς+3/T)/N))*(1/a)) := by
    have h0 := hω J (Finset.mem_range.mp hJ)
    have b1 := sqrt_le_mean h0 hδ
    have e1 : costCap g n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η (ω J) Q =
        2*Q + 8*T/(ε*η^2)*ω J + 2*η*n/((N:ℝ)^2*T)*G J := by
      unfold costCap
      rw [mul_assoc (2*η*n), hTU, he]
      have : 2*η*(n:ℝ)*(1/((N:ℝ)*T)*(1/N)) = 2*η*n/((N:ℝ)^2*T) := by field_simp
      rw [this]
    have hc0 : 0 ≤ costCap g n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η (ω J) Q := by
      rw [e1]; have := hG J; positivity
    have b2 := sqrt_le_mean hc0 one_pos
    have b3 : √(2*η*costCap g n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η (ω J) Q) ≤
        1/2*√(2*η)*(1 + costCap g n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η (ω J) Q) := by
      rw [Real.sqrt_mul (by positivity)]
      have := mul_le_mul_of_nonneg_left b2 (Real.sqrt_nonneg (2*η))
      rw [div_one] at this
      linarith
    have b4 : innerErr a g n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η (ω J) Q ≤
        1/a^2 * (δ + ω J/δ + 3/2*√(2*η)*((1+2*Q) + 8*T/(ε*η^2)*ω J +
          2*η*n/((N:ℝ)^2*T)*G J)) := by
      unfold innerErr
      rw [div_eq_mul_one_div _ (a^2), mul_comm _ (1/a^2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [e1] at b3 ⊢
      linarith
    have b5 := mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ t*(hi/N))
    unfold blockErr
    rw [hTU, he]
    have e2 : ς*(1/(N:ℝ)) + 3*(1/((N:ℝ)*T)) = (ς+3/T)/N := by field_simp
    have e3 : 40/((n:ℝ)*(c^2*(ς*(1/N))^3)) = 40*(N:ℝ)^3/(n*(c^2*ς^3)) := by
      by_cases hc : c = 0
      · simp [hc]
      · field_simp
    have e4 : v J/(ς*(1/(N:ℝ))) = v J*(N/ς) := by field_simp
    rw [e2, e3]
    change t*(hi*(1/N)) * (1/a*(q J/Q + v J/(ς*(1/N)) + q J*(40*(N:ℝ)^3/(n*(c^2*ς^3))))) +
      (innerErr a g n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η (ω J) Q * (t*(hi*(1/N))) +
        2*(t*(hi*((ς+3/T)/N))*(1/a))) ≤ _
    rw [e4, mul_one_div hi]
    linarith
  refine (Finset.sum_le_sum one).trans ?_
  have hqs : ∑ J ∈ Finset.range N, q J = n*histLoss f X B := by
    unfold q; rw [← Finset.mul_sum]; exact congrArg _ hsq
  have hGs : ∑ J ∈ Finset.range N, G J = ∫ x in (0:ℝ)..1, g x ^ 2 := hen
  have hvs : ∑ J ∈ Finset.range N, v J ≤ volume.real O := sum_parts hO hv N
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hqs, hGs]
  unfold totalErr
  rw [← ht]
  have e5 : 2*(t*(hi*((ς+3/T)/N))*(N*1/a)) = 2*(t*(hi*(ς+3/T))*(1/a)) := by field_simp
  have e6 : (N:ℝ)*1 + 2*(N*Q) = N*(1+2*Q) := by ring
  rw [e5, e6]
  gcongr

/-- **Deterministic perturbed comparison.** 𝒥 is a set of blocks inside the atlas. The first line of
the bound is that of `block_compare` and involves neither θ nor a. -/
theorem tilt_sum (hD : Dens f g) {ς' δ' : ℝ} (hδ' : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ' → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς')
    (hn : 0 < n) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B) {N T k : ℕ} (hN : 0 < N) (hT : 5 ≤ T)
    (hTδ : 3/T ≤ δ') (hk : 0 < k) {ω R : ℕ → ℝ} (hω : ∀ J < N, 0 ≤ ω J)
    (hb : ∀ J < N, BlockBounds f X N T k J (ω J) (R J)) {ε η a hi Q ς c δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/3) (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) (ha : 0 < a)
    (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi) (hNT : (n:ℝ)^(1/3:ℝ) ≤ N*T) (hQ : 0 < Q) (hς : 0 < ς)
    (hς1 : ς ≤ 1/2) (hc : 0 < c) (hδ : 0 < δ) {O : Set ℝ} (hOm : MeasurableSet O)
    (hv : volume O ≠ ⊤) {I : Finset (ℝ × ℝ × ℝ)} (hI : ∀ e ∈ I, c ≤ |e.2.2|)
    (hO : ∀ e ∈ I, Calm g e.2.2 e.1 e.2.1 O) {𝒥 : Finset ℕ}
    (hJ : ∀ J ∈ 𝒥, J < N ∧ Inside I N J) (θ : ℝ) :
    ∑ J ∈ Finset.range N \ 𝒥, blockOpt f X N (T*k) J + ∑ J ∈ 𝒥, tiltOpt a θ f X N (T*k) J ≤
      (1+3*ε) * (n * histLoss f X B) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) +
        (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((N:ℝ)*T)^2 * (2*ς') +
      θ * ∑ J ∈ 𝒥, histTube a f X B ((J:ℝ)/N) (((J:ℝ)+1)/N) +
      |θ| * totalErr a hi n N T ε η Q ς c δ (n*histLoss f X B) (volume.real O)
        (∑ J ∈ Finset.range N, ω J) (∫ x in (0:ℝ)..1, g x ^ 2) := by
  have hhi0 : 0 ≤ hi := (hD.nonneg 0).trans (hhi 0 ⟨le_rfl, zero_le_one⟩)
  have hsub : 𝒥 ⊆ Finset.range N := fun J h => Finset.mem_range.mpr (hJ J h).1
  let F (J : ℕ) : ℝ := blockErr a hi g O n T ((J:ℝ)/N) (1/((N:ℝ)*T)) ε η (ω J) Q ς c
        (n * sqErr f X B ((J:ℝ)/N) (((J:ℝ)+1)/N))
  have hF (J : ℕ) : 0 ≤ F J := by
    have : 0 ≤ sqErr f X B ((J:ℝ)/N) (((J:ℝ)+1)/N) := sqErr_nonneg (by gcongr; linarith)
    unfold F blockErr innerErr; positivity
  have h1 : ∑ J ∈ Finset.range N \ 𝒥, blockOpt f X N (T*k) J ≤
      ∑ J ∈ Finset.range N \ 𝒥, blockBound f g X B N T J ε η (ω J) (R J) :=
    Finset.sum_le_sum fun J h => by
      have h := Finset.mem_range.mp (Finset.mem_sdiff.mp h).1
      exact block_compare hD hn hX hB hT hk h (hb J h) hε hε1 hη hkη
  have h2 := Finset.sum_le_sum fun J (h : J ∈ 𝒥) =>
    tilt_block_compare hD hn hX hB hT hk (hJ J h).1 (hb J (hJ J h).1) hε hε1 hη hkη ha hhi hNT hQ
      hς hς1 hc hI hO (hJ J h).2 θ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have h3 := Finset.sum_sdiff (f := fun J => blockBound f g X B N T J ε η (ω J) (R J)) hsub
  have h4 := sum_blockBound (X := X) hD hδ' hB hN hT hTδ ω R ε η
  have h5 : ∑ J ∈ 𝒥, F J ≤ ∑ J ∈ Finset.range N, F J :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun J _ _ => hF J
  have h6 := mul_le_mul_of_nonneg_left (h5.trans (sum_blockErr (X := X) (a := a) (c := c) hD hn hB
    hN (by omega) hω ha hhi0 hε hη0 hQ hς hδ hOm hv)) (abs_nonneg θ)
  linarith

end OracleCount.SharpCount

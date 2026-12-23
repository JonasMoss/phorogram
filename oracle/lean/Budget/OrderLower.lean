module

public import Budget.OrderPrices
import Mathlib.Tactic

/-! # The lower bound for prices that depend on the place

`PriceBlock` and `PriceLower` with a price for each block. The statistic V stands for any upper
bound of the least priced value. The price of a bin is the infimum of τ over a neighborhood of its
left end. The radius κ of the neighborhood tends to 0. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {t : ℝ}

/-- Each bin begins in one block, so it is paid once. -/
theorem weighted_starts {z p : ℕ → ℝ} {σ : ℝ → ℝ} (hz : Monotone z) {K : ℕ} (B : Bins)
    (hσ : ∀ x, 0 ≤ σ x) (hp : ∀ J < K, ∀ x, z J ≤ x → x < z (J+1) → p J ≤ σ x) :
    ∑ J ∈ Finset.range K, p J * ((B.filter fun e => z J ≤ e.1 ∧ e.1 < z (J+1)).card : ℝ) ≤
      ∑ e ∈ B, σ e.1 := by
  classical
  have h1 : ∀ J ∈ Finset.range K,
      p J * ((B.filter fun e => z J ≤ e.1 ∧ e.1 < z (J+1)).card : ℝ) ≤
        ∑ e ∈ B.filter fun e => z J ≤ e.1 ∧ e.1 < z (J+1), σ e.1 := fun J hJ => by
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun e he => ?_
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp he
    exact hp J (Finset.mem_range.mp hJ) _ h2 h3
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.mpr fun J _ => Finset.filter_subset _ _) fun e _ _ => hσ e.1
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := (Finset.mem_filter.mp he').2
    rcases lt_or_gt_of_ne hij with h3 | h3
    · exact (h1.2.trans_le (hz h3)).not_ge h2.1
    · exact (h2.2.trans_le (hz h3)).not_ge h1.1

/-- The block comparison summed over all blocks, with a price for each block. -/
theorem compare_sumV {σ : ℝ → ℝ} (hσ : ∀ x, 0 ≤ σ x) {M : ℝ} {θ : ℕ → ℝ}
    (hD : Dens f g) {ς δ : ℝ}
    (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς)
    {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {N T k : ℕ} (hN : 0 < N)
    (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (hk : 0 < k) {ω R : ℕ → ℝ}
    (hb : ∀ J < N, BlockBounds f X N T k J (ω J) (R J)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) (hθ : ∀ J < N, 0 ≤ θ J ∧ θ J ≤ M)
    (hθσ : ∀ J < N, ∀ x, (J:ℝ)/N ≤ x → x < ((J:ℝ)+1)/N → θ J ≤ σ x)
    {B : Bins} (hB : FreePartition B) :
    ∑ J ∈ Finset.range N, blockP (θ J) f X N (T*k) J ≤
      (1+3*ε) * (n * histLoss f X B) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) +
      (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * (2*ς) + (∑ e ∈ B, σ e.1 + M*(3*N)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hw : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
    refine le_of_eq_of_le ?_ hTδ; field_simp
  have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hJ
  have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast hij
  have h1 := hδ N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by positivity, by
      have := hcell J hJ; rw [add_div] at this; linarith⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith
  have h2 := hδ N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                     rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
  simp only [sub_add_cancel] at h2
  have h3 := Finset.sum_le_sum fun J (hJ : J ∈ Finset.range N) =>
    block_compareP (hθ J (Finset.mem_range.mp hJ)).1 hD hn hX hB hT hk
      (Finset.mem_range.mp hJ) (hb J (Finset.mem_range.mp hJ))
      hε hε1 hη hkη
  have h4 := sum_blocks hN (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl)
  have h5 := sum_blocks hN (hD.sq 0 1)
  have hθs : ∑ J ∈ Finset.range N, θ J * (((B.filter fun e => (J:ℝ)/N ≤ e.1 ∧
      e.1 < ((J:ℝ)+1)/N).card : ℝ) + 3) ≤ ∑ e ∈ B, σ e.1 + M*(3*N) := by
    have h := weighted_starts (z := fun J : ℕ => (J:ℝ)/N) (p := θ)
      (fun i j hij => by dsimp only; gcongr) (K := N) B hσ
      (fun J hJ x h1 h2 => hθσ J hJ x h1 (by push_cast at h2; exact h2))
    push_cast at h
    have h' := Finset.sum_le_card_nsmul (Finset.range N) (fun J => θ J * 3) (M*3)
      fun J hJ => by linarith [(hθ J (Finset.mem_range.mp hJ)).2]
    rw [Finset.card_range, nsmul_eq_mul] at h'
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h4, h5] at h3
  refine h3.trans ?_
  have h6 : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h6
  change _ ≤ (1+3*ε) * (n * ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) + _ + _ + _ + _ + _
  linarith

/-- The comparison in expectation, with the error in terms of N, n and the parameters. -/
theorem compare_meanV : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g →
    ∀ {ς : ℝ}, 0 < ς → ∃ δ : ℝ, 0 < δ ∧ ∀ (T k : ℕ) (ε η : ℝ), 5 ≤ T → 3/T ≤ δ → 0 < k →
      0 < ε → ε ≤ 1/3 → η ≤ 1 → 1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∀ (σ : ℝ → ℝ) (θ : ℕ → ℝ) (A : ℝ) (V : (Fin n → ℝ) → ℝ), (∀ x, 0 ≤ σ x) →
      (∀ J < blocks T n, 0 ≤ θ J ∧ θ J ≤ A) → (∀ J < blocks T n, ∀ x, (J:ℝ)/blocks T n ≤ x →
        x < ((J:ℝ)+1)/blocks T n → θ J ≤ σ x) → Integrable V (iidLaw (densLaw f) n) →
      (∀ X m, (∀ B, FreePartition B → m ≤ n * histLoss f X B + ∑ e ∈ B, σ e.1) → m ≤ V X) →
      ∑ J ∈ Finset.range (blocks T n), ∫ X, blockP (θ J) f X (blocks T n) (T*k) J
          ∂iidLaw (densLaw f) n ≤
        (1+3*ε) * (∫ X, V X ∂iidLaw (densLaw f) n) +
        8*T/(ε*η^2) * (blocks T n * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k +
          (blocks T n:ℝ)*T/n))) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) + A*(3*blocks T n) := by
  obtain ⟨M, hM, he⟩ := block_errors
  refine ⟨M, hM, fun f g hD ς hς => ?_⟩
  obtain ⟨δ, hδ, hw⟩ := windows_small hD hς
  refine ⟨δ, hδ, fun T k ε η hT hTδ hk hε hε1 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have := hD.prob
  filter_upwards [he f g hD T k hT hk, eventually_gt_atTop 0] with n h1 hn
  intro σ θ A V hσ hθ hθσ hVi hinf
  have hN := blocks_pos hT0 hn
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  set N := blocks T n
  choose! ω R hω hR hωi hRi hb hωe hRe using h1
  set P := iidLaw (densLaw f) n
  have hV : ∀ J ∈ Finset.range N, Integrable (fun X => blockP (θ J) f X N (T*k) J) P := fun J hJ =>
    integrable_blockP (hθ J (Finset.mem_range.mp hJ)).1 hD hn hm (Finset.mem_range.mp hJ)
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hRi' : Integrable (fun X => ∑ J ∈ Finset.range N, R J X) P :=
    integrable_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)
  have hb' : ∀ᵐ X ∂P, ∀ J < N, BlockBounds f X N T k J (ω J X) (R J X) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let c := 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς) +
    A*(3*N)
  have hpt : ∀ᵐ X ∂P, ∑ J ∈ Finset.range N, blockP (θ J) f X N (T*k) J ≤
      (1+3*ε) * V X + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) +
        (∑ J ∈ Finset.range N, R J X) + c := by
    filter_upwards [hb', hD.reg n] with X hX hr
    have hp : 0 < 1+3*ε := by positivity
    have h2 : (∑ J ∈ Finset.range N, blockP (θ J) f X N (T*k) J -
        (8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) + (∑ J ∈ Finset.range N, R J X) + c)) /
          (1+3*ε) ≤ V X := by
      refine hinf X _ fun B hB => ?_
      rw [div_le_iff₀ hp]
      have h3 := compare_sumV hσ hD hw hn (fun i => (hr.mem i).1.le) hN hT hTδ hk hX hε hε1 hη hkη
        hθ hθσ hB
      have h4 : 0 ≤ 3*ε*(∑ e ∈ B, σ e.1) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hσ e.1)
      linarith
    rw [div_le_iff₀ hp] at h2
    linarith
  have hω2 : 0 ≤ 8*(T:ℝ)/(ε*η^2) := by positivity
  have hA := hVi.const_mul (1+3*ε)
  have hB := hωi'.const_mul (8*T/(ε*η^2))
  have h2 := integral_mono_ae (integrable_finsetSum _ hV)
    (((hA.add hB).add hRi').add (integrable_const c)) hpt
  rw [integral_finsetSum _ hV, integral_add' ((hA.add hB).add hRi') (integrable_const c),
    integral_add' (hA.add hB) hRi', integral_add' hA hB,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
    integral_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)] at h2
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hRe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h3 hω2
  simp only [c] at h2
  linarith

/-- The lower bound for a density on the line, with a factor close to one. -/
theorem place_lower_factor {τ : ℝ → ℝ} {A : ℝ} (hP : PriceFn τ A) (hD : Dens f g)
    {κ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ κ n) (hκ : Tendsto κ atTop (𝓝 0))
    {V : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hV : ∀ᶠ n in atTop, Integrable (V n) (iidLaw (densLaw f) n) ∧
      ∀ X m, (∀ B, FreePartition B → m ≤ n * histLoss f X B +
        ∑ e ∈ B, lowPrice τ (e.1 - κ n) (e.1 + κ n)) → m ≤ V n X)
    {ε ς : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, (∫ x in (0:ℝ)..1, priceD f g (τ x) x) - 23*ς ≤
      (1+3*ε) * ((∫ X, V n X ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ)) := by
  obtain ⟨M, hM, h⟩ := compare_meanV
  obtain ⟨δ, hδ, h⟩ := h f g hD hς
  have ht : 0 ≤ A := (hP.nonneg 0).trans (hP.le 0)
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2) (M := M) hγ hε hς
      (lt_min hδ (show 0 < ς/(A+1) by positivity))
  have e4 : A*3/T ≤ ς := by
    have h1 : 3/(T:ℝ) ≤ ς/(A+1) := hTδ.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 ht
    have h3 : A*(ς/(A+1)) ≤ ς := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    rw [mul_div_assoc]; exact h2.trans h3
  replace hTδ := hTδ.trans (min_le_left _ _)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  let θ (n J : ℕ) : ℝ := lowPrice τ ((J:ℝ)/blocks T n - κ n) (((J:ℝ)+1)/blocks T n + κ n)
  have hθ0 (n J : ℕ) : 0 ≤ θ n J := lowPrice_nonneg hP _ _
  have hθM (n J : ℕ) : θ n J ≤ A := lowPrice_max hP _ _
  have hlim := ((blockSumV_tendsto hP hD hT0 hk hθ0 hθM (lowPrice_limit hP hT0 h0 hκ)).sub
    ((blocks_ratio T).const_mul (A*3))).sub
    (errors_tendsto hT0 (8*T/(ε*η^2)) (√(M*T*k))
    ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2))
  have hlt : (∫ x in (0:ℝ)..1, priceD f g (τ x) x) - 23*ς <
      (∫ x in (0:ℝ)..1, priceRisk (τ x) |g x| (f x) (1/k) (T*k)) / T - A*3*(1/T) -
        (8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) := by
    have h1 := mesh_geV hP hD hT0 hk
    have h2 : 8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T =
        8/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, g x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3, mul_one_div]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt, h T k ε η hT hTδ hk hε hε1 hη1 hkη,
    eventually_gt_atTop 0, hV] with n h1 h2 hn ⟨hVi, hinf⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT0 hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  replace h2 := h2 (fun x => lowPrice τ (x - κ n) (x + κ n)) (θ n) A (V n)
    (fun x => lowPrice_nonneg hP _ _) (fun J _ => ⟨hθ0 n J, hθM n J⟩)
    (fun J _ x hx1 hx2 => lowPrice_anti hP (by linarith [h0 n]) (by linarith) (by linarith))
    hVi hinf
  refine h1.le.trans ?_
  rw [← mul_div_assoc (A*3), ← sub_div, ← sub_div, ← mul_div_assoc (1+3*ε)]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(blocks T n:ℝ)^2 =
      2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by field_simp; ring
  rw [h3]
  linarith

/-- The lower bound for a density on the line. -/
theorem place_lower {τ : ℝ → ℝ} {A : ℝ} (hP : PriceFn τ A) (hD : Dens f g)
    {κ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ κ n) (hκ : Tendsto κ atTop (𝓝 0))
    {V : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hV : ∀ᶠ n in atTop, Integrable (V n) (iidLaw (densLaw f) n) ∧
      ∀ X m, (∀ B, FreePartition B → m ≤ n * histLoss f X B +
        ∑ e ∈ B, lowPrice τ (e.1 - κ n) (e.1 + κ n)) → m ≤ V n X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ x in (0:ℝ)..1, priceD f g (τ x) x) - ε ≤
      (∫ X, V n X ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ) := by
  set Λ := ∫ x in (0:ℝ)..1, priceD f g (τ x) x
  have hΛ : 0 ≤ Λ := intervalIntegral.integral_nonneg_of_forall zero_le_one
    fun x => priceD_nonneg hD (hP.nonneg x) x
  let e := min (1/3) (ε/(6*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 6*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(6*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [place_lower_factor hP hD h0 hκ hV he (min_le_left _ _) (div_pos hε (by norm_num :
    (0:ℝ) < 46))] with n h1
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

end OracleCount.Budget

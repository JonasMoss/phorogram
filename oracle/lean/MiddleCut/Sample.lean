import MiddleCut.Total
import HaarRisk.PaperKmt

/-! # One CART cut per block loses to equal bins, for samples

Theorem `middle_half_sample`. The proof on paper is in oracle/notes/cart-blocks.md. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MiddleCut
open OracleCount GrownTree OracleCount.Information OracleCount.HaarRisk OracleCount.GeneralPilot
open OracleCount.Penalised.Local (wiener)

variable {f : ℝ → ℝ} {k : ℕ → ℕ} {b : ℕ → ℕ → ℝ}

/-- The sign that turns the slope down. -/
abbrev turn (f : ℝ → ℝ) (x : ℝ) : ℝ := if slope f x < 0 then 1 else -1

theorem turn_sign (f : ℝ → ℝ) (x : ℝ) : turn f x = 1 ∨ turn f x = -1 := by unfold turn; split_ifs <;> simp

/-- The mean charge of every block tends to that of a Brownian path, uniformly in the blocks. -/
theorem Blocks.means (H : Blocks f k b) (hf : SmoothDensity f) (hs : ∀ x ∈ Icc (0:ℝ) 1, slope f x ≠ 0) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ i < k n,
      |∫ X, dueOf N (fun p => turn f (b n i)*path (ext f) X (b n i) (b n (i+1)) p) ∂sampleLaw f n - ∫ W, due N W ∂wiener| ≤ ε := by
  obtain ⟨s₁, v₀, S, V, h1, h2, h3⟩ := bounds hf hs
  obtain ⟨s₀, hs₀, tidy⟩ := H.tidy hf hs
  obtain ⟨C, c, hC, hc, hk⟩ := exists_uniformKMT
  have S0 : 0 < S := by have := h3 0 ⟨le_rfl, zero_le_one⟩; linarith [this.1, this.2.2.1]
  have V0 : 0 < V := by have := h3 0 ⟨le_rfl, zero_le_one⟩; linarith [this.2.1, this.2.2.2]
  set A : ℝ := 12*(2*N+3) with hA
  have A0 : 0 < A := by positivity
  set θ := ε/(6*A) with hθ
  have θ0 : 0 < θ := by positivity
  set τ := ε/(24*(N+1)) with hτ
  have τ0 : 0 < τ := by positivity
  set q := min 1 (24*v₀/S^2) with hq
  have q0 : 0 < q := by positivity
  set c₀ := q*(v₀/2) with hc₀
  have c0 : 0 < c₀ := by positivity
  have rate : ∀ᶠ n : ℕ in atTop, kmtRate C c n ≤ c₀*θ^2 :=
    ((kmtRate_tendsto C c).eventually_lt_const (by positivity)).mono fun _ h => h.le
  filter_upwards [tidy (1/10) (by norm_num) le_rfl, tidy (min (1/10) (τ^2/3)) (by positivity) (min_le_left _ _), rate,
    H.short hf hs (Δ := θ^2/(2*V)) (by positivity), eventually_gt_atTop 0] with n t1 t2 r w hn i hi
  have mi := H.mem n hi.le
  have mj := H.mem n (Nat.succ_le_of_lt hi)
  obtain ⟨q1, q2, q3, q4⟩ := h3 _ mi
  obtain ⟨hlr, hv, _, _, hw, hm⟩ := (t1 i hi).short
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : 0 < widthScale n := by unfold widthScale; positivity
  have cube := scale_cube n
  have ρ0 := sub_pos.mpr hlr
  have d1 := (abs_le.mp hm).1
  have d2 := (abs_le.mp hm).2
  have vρ := mul_pos ρ0 hv
  have sm := sample_mean hk hC hc hf.h1 hn mi.1 hlr mj.2 (by linarith) (turn_sign f (b n i)) N
  set d := prim (ext f) (b n (i+1)) - prim (ext f) (b n i)
  set ρ := b n (i+1) - b n i
  set m := widthScale n
  have dl : ρ*(v₀/2) ≤ d := by nlinarith [mul_le_mul_of_nonneg_left q2 ρ0.le]
  have du : d ≤ θ^2 := by
    have := w i hi
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [mul_le_mul_of_nonneg_left q4 ρ0.le]
  have mρ : q ≤ m*ρ := by
    have x0 : 0 < m*ρ := by positivity
    have h5 : 24*v₀ ≤ S^2*(m*ρ)^3 := by
      have a1 := (abs_le.mp hw).1
      have a2 : slope f (b n i)^2 ≤ S^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) q3 2
      have a3 : (n:ℝ)*slope f (b n i)^2*ρ^3 ≤ n*S^2*ρ^3 := by gcongr
      have a4 : S^2*(m*ρ)^3 = n*S^2*ρ^3 := by rw [mul_pow, cube]; ring
      rw [a4]; linarith
    have h6 : 24*v₀/S^2 ≤ (m*ρ)^3 := by rw [div_le_iff₀ (by positivity)]; linarith
    rcases le_total 1 (m*ρ) with h | h
    · exact (min_le_left _ _).trans h
    · refine (min_le_right _ _).trans (h6.trans ?_)
      calc (m*ρ)^3 ≤ (m*ρ)^1 := pow_le_pow_of_le_one x0.le h (by norm_num)
        _ = _ := pow_one _
  have md : c₀ ≤ m*d := by
    calc c₀ ≤ m*ρ*(v₀/2) := by rw [hc₀]; gcongr
      _ = m*(ρ*(v₀/2)) := by ring
      _ ≤ _ := by gcongr
  have b1 : √(kmtRate C c n/(m*d)) ≤ θ := by
    refine Real.sqrt_le_iff.mpr ⟨θ0.le, ?_⟩
    rw [div_le_iff₀ (c0.trans_le md)]
    nlinarith [mul_le_mul_of_nonneg_left md (sq_nonneg θ)]
  have b2 : √d ≤ θ := Real.sqrt_le_iff.mpr ⟨θ0.le, du⟩
  have b3 : ∑ j ∈ Finset.range (N+1), √|share (prim (ext f)) (b n i) (b n (i+1)) (spot j) - spot j| ≤ (N+1)*τ := by
    calc _ ≤ ∑ _j ∈ Finset.range (N+1), τ := by
          refine Finset.sum_le_sum fun j _ => Real.sqrt_le_iff.mpr ⟨τ0.le, ?_⟩
          have hj := spot_mem j
          refine ((t2 i hi).spots _ ⟨by linarith [hj.1], by linarith [hj.2]⟩).trans ?_
          linarith [min_le_right (1/10) (τ^2/3)]
      _ = _ := by simp
  refine sm.trans ?_
  have e1 : A*(2*θ+θ) = ε/2 := by rw [hθ]; field_simp; norm_num
  have e2 : 12*(((N:ℝ)+1)*τ) = ε/2 := by rw [hτ]; field_simp; norm_num
  have b4 : A*(2*√(kmtRate C c n/(m*d)) + √d) ≤ A*(2*θ+θ) := by gcongr
  linarith

/-- **One CART cut per block loses to equal bins, however the tree is pruned.** Let f be a C¹ density on
[0,1] that is positive with a slope that is nowhere zero. Divide [0,1] into blocks of twice the locally
best width. In every block let the cut c i lie in the middle half, with an empirical gain within δ n / n of the
largest there. For all large n there is one random variable B with mean at least 3.001/3 times the best risk
of a fixed partition, baseline f · n^(-2/3), that is below the loss of every pruning. -/
theorem middle_half_sample (hf : SmoothDensity f) (hs : ∀ x ∈ Icc (0:ℝ) 1, slope f x ≠ 0) (H : Blocks f k b)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∃ B : (Fin n → ℝ) → ℝ, Integrable B (sampleLaw f n) ∧
      3.001/3*baseline f*(n:ℝ)^(-(2/3):ℝ) ≤ ∫ X, B X ∂sampleLaw f n ∧
      ∀ (X : Fin n → ℝ) (c : ℕ → ℝ), (∀ i < k n, NearBest (δ n) X (b n i) (b n (i+1)) (c i)) →
        ∀ P, Pruned (b n) c 0 (k n) P → B X ≤ histLoss f X P := by
  obtain ⟨N, hN⟩ := due_mean
  obtain ⟨s₁, v₀, S, V, h1, h2, h3⟩ := bounds hf hs
  obtain ⟨s₀, hs₀, tidy⟩ := H.tidy hf hs
  have hJ := J_pos hf hs
  have := hf.h1.prob
  set M := ∫ W, due N W ∂wiener with hM
  have M16 : M ≤ 16 := by
    have := integral_mono (due_int N) (integrable_const (16:ℝ)) fun W => (due_mem N W).2
    simpa using this
  set γ := M - 3.001 with hγ
  have γ0 : 0 < γ := by linarith
  set η := γ/1000 with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1/20 := by linarith
  -- the block width of the local model
  set L : ℝ := 2*(6:ℝ)^(1/3:ℝ) with hL
  have L0 : 0 < L := by positivity
  have h48 : L^3 = 48 := by
    rw [hL, mul_pow, ← Real.rpow_natCast ((6:ℝ)^(1/3:ℝ)), ← Real.rpow_mul (by norm_num)]; norm_num
  have dl : ∀ᶠ n : ℕ in atTop, δ n ≤ (20*η)^2*(v₀/2) :=
    (hδ.eventually_lt_const (by positivity)).mono fun _ h => h.le
  filter_upwards [tidy η η0 (by linarith), H.means hf hs N (ε := γ/4) (by positivity), H.riemann hf hs (ε := η*J f) (by positivity),
    dl, eventually_gt_atTop 0] with n t mean rs hd hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : 0 < widthScale n := by unfold widthScale; positivity
  let g := fun (i : ℕ) (X : Fin n → ℝ) => dueOf N (fun p => turn f (b n i)*path (ext f) X (b n i) (b n (i+1)) p)
  have gi (i : ℕ) : Integrable (g i) (sampleLaw f n) := dueOf_int N fun p _ => (path_meas _ _ _ _).const_mul _
  have bi (i : ℕ) : Integrable (bill (n := n) f N η (b n) i) (sampleLaw f n) := ((gi i).sub (integrable_const _)).const_mul _
  refine ⟨fun X => ∑ i ∈ Finset.Ico 0 (k n), bill f N η (b n) i X, integrable_finsetSum _ fun i _ => bi i, ?_, fun X c hc P hP => ?_⟩
  · rw [integral_finsetSum _ fun i _ => bi i, ← Finset.range_eq_Ico]
    have low (i : ℕ) (hi : i ∈ Finset.range (k n)) :
        (3.001+γ/4)*((1-η)^2/(L*widthScale n^2))*((b n (i+1) - b n i)*dens f (b n i)) ≤ ∫ X, bill (n := n) f N η (b n) i X ∂sampleLaw f n := by
      have hi := Finset.mem_range.mp hi
      have e : ∫ X, bill (n := n) f N η (b n) i X ∂sampleLaw f n =
          height (ext f) (b n i) (b n (i+1))/n*(∫ X, g i X ∂sampleLaw f n - 13*(20*η)) := by
        change ∫ X, height (ext f) (b n i) (b n (i+1))/n*(g i X - 13*(20*η)) ∂sampleLaw f n = _
        rw [integral_const_mul, integral_sub (gi i) (integrable_const _)]; simp
      have a1 := heavy (t i hi).short η0 (by linarith) hn L0 h48 (hs _ (H.mem n hi.le))
      have a2 := (abs_le.mp (mean i hi)).1
      have a3 : 3.001+γ/4 ≤ ∫ X, g i X ∂sampleLaw f n - 13*(20*η) := by
        change -(γ/4) ≤ ∫ X, g i X ∂sampleLaw f n - M at a2
        linarith
      have w := sub_pos.mpr (H.lt n i hi)
      have a4 : 0 ≤ dens f (b n i) := Real.rpow_nonneg (mul_nonneg (hf.pos _ (H.mem n hi.le)).le (abs_nonneg _)) _
      rw [e, mul_assoc, mul_comm (3.001+γ/4)]
      exact mul_le_mul a1 a3 (by positivity) (le_trans (by positivity) a1)
    refine le_trans ?_ (Finset.sum_le_sum low)
    rw [← Finset.mul_sum]
    have e1 : (n:ℝ)^(-(2/3):ℝ) = 1/widthScale n^2 := by
      unfold widthScale
      rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, Real.rpow_neg n0.le, one_div]; norm_num
    have e2 : baseline f = 3/L*J f := rfl
    rw [e1, e2]
    have a5 : (3.001+γ/4)*((1-η)^2/(L*widthScale n^2))*(J f - η*J f) ≤
        (3.001+γ/4)*((1-η)^2/(L*widthScale n^2))*∑ i ∈ Finset.range (k n), (b n (i+1) - b n i)*dens f (b n i) := by gcongr
    refine le_trans ?_ a5
    have a6 : 3.001 ≤ (3.001+γ/4)*(1-η)^3 := by
      have : 1-3*η ≤ (1-η)^3 := by nlinarith [mul_pos η0 η0]
      have : (3.001+γ/4)*(1-3*η) ≤ (3.001+γ/4)*(1-η)^3 := by gcongr
      nlinarith
    calc 3.001/3*(3/L*J f)*(1/widthScale n^2) = 3.001*(J f/(L*widthScale n^2)) := by field_simp
      _ ≤ (3.001+γ/4)*(1-η)^3*(J f/(L*widthScale n^2)) := by gcongr
      _ = _ := by ring
  · have part : FreePartition P := hP.partition (fun i hi => by
      have w := sub_pos.mpr (H.lt n i hi)
      obtain ⟨⟨x1, x2⟩, _⟩ := hc i hi
      constructor <;> linarith) (H.zero n) (H.one n)
    rw [← GeneralPilot.histLoss_ext, part.histLoss_cont X hf.h1.dens.cont]
    refine pays hf hs₀ η0 η1 hn (fun i j hij hj => H.strict n hij hj) t (fun i hi => ?_) hc N hP
    obtain ⟨hlr, hv, _, _, _, hm⟩ := (t i hi).short
    have q2 := (h3 _ (H.mem n hi.le)).2.1
    have ρ0 := sub_pos.mpr hlr
    have x1 := (abs_le.mp hm).1
    have vρ := mul_pos ρ0 hv
    have x2 : (b n (i+1) - b n i)*(v₀/2) ≤ prim (ext f) (b n (i+1)) - prim (ext f) (b n i) := by
      nlinarith [mul_le_mul_of_nonneg_left q2 ρ0.le]
    calc δ n*(b n (i+1) - b n i) ≤ (20*η)^2*(v₀/2)*(b n (i+1) - b n i) := by gcongr
      _ = (20*η)^2*((b n (i+1) - b n i)*(v₀/2)) := by ring
      _ ≤ _ := by gcongr

end MiddleCut

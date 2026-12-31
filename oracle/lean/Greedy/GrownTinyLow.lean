import Greedy.GrownTiny
import Greedy.GrownRows

/-!
# Lower bounds for very small least widths

The lower bounds in the last two rows of Theorem 3 of oracle/entries/fitted-trees.md: `ls_tiny` for
least squares and `log_tiny` for likelihood. A proof on paper is in oracle/note/cart-limits.tex,
section 5.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {f : ℝ → ℝ} {n : ℕ}

theorem no_atoms (f : ℝ → ℝ) : NullSingletonClass (densLaw f) := ⟨fun x =>
  ((withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (μ := volume) x)⟩

/-- A place z is quiet if the noise is small in all bins around z that are not short. The quiet
places have length at least (v-u)/4. -/
def QuietPlaces (f : ℝ → ℝ) (X : List ℝ) (u v ε ρ : ℝ) : Prop :=
  ∃ Z : Set ℝ, (∀ x ∈ Z, u+(v-u)/4 ≤ x ∧ x+(v-u)/4 ≤ v) ∧
    (∀ x ∈ Z, ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → l.x ≤ x → x ≤ r.x → ρ ≤ r.x-l.x →
      Still f l r (ε*(r.x-l.x)^2)) ∧
    ∀ l r : Cut X, l.x = 0 → r.x = 1 → (v-u)/4 ≤ len Z l r

/-- **Most places are quiet**, if bins shorter than R n^(-1/3) count as short and R is large. -/
theorem quiet_places (hf : H1Density f) {b B K u v κ : ℝ} (hS : Shape (ext f) b B K)
    (hs : SlopeOn (ext f) u v κ) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ (R : ℝ) (N : ℕ), 0 < R ∧ ∀ n : ℕ, N ≤ n → ∃ D : Set (Fin n → ℝ), MeasurableSet D ∧
      1-p ≤ (iidLaw (densLaw f) n).real D ∧ ∀ᵐ Y ∂iidLaw (densLaw f) n, Y ∈ D →
        ∀ ρ : ℝ, R ≤ ρ*(n:ℝ)^(1/3:ℝ) → QuietPlaces (ext f) (List.ofFn Y) u v ε ρ := by
  have hprob := hf.dens.prob
  have hb := hS.pos
  have hB := hS.one_le
  have huv := sub_pos.mpr hs.lt
  set η := min p (b*(v-u)/8)
  have hη : 0 < η := by positivity
  obtain ⟨L, Λ, R, hL, hΛ, hR, HN⟩ := nice_prob (K := ⌈2*B+3⌉₊) (Nat.ceil_pos.mpr (by linarith))
    (show 0 < ε/16 by positivity) (le_refl (0:ℝ)) (le_refl (0:ℝ)) hη
  set M := Real.exp (max L Λ)
  have hM0 : 0 < M := Real.exp_pos _
  have hlM : Real.log M = max L Λ := Real.log_exp _
  have hM1 : 1 ≤ M := Real.one_le_exp (zero_le_one.trans (hL.trans (le_max_left _ _)))
  have hΛ0 : 0 < Λ := by linarith
  set Y₀ := max (max R M) (max (2*Λ) (6/ε))
  refine ⟨Λ, ⌈Y₀^6⌉₊, hΛ0, fun n hn => ?_⟩
  have hY0 : 0 < Y₀ := lt_max_of_lt_left (lt_max_of_lt_right hM0)
  have hn1 : Y₀^6 ≤ n := Nat.ceil_le.mp hn
  have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hn0 : 0 < n := by exact_mod_cast hn'
  obtain ⟨r, hr0, hrn, hr13⟩ : ∃ r : ℝ, 0 < r ∧ r^6 = n ∧ (n:ℝ)^(1/3:ℝ) = r^2 := by
    refine ⟨(n:ℝ)^(1/6:ℝ), by positivity, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have hrY : Y₀ ≤ r := le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hr0.le (by rw [hrn]; exact hn1)
  simp only [Y₀, max_le_iff] at hrY
  obtain ⟨⟨y1, y2⟩, y3, y4⟩ := hrY
  have hrr : 1 ≤ r := hM1.trans y2
  have hr2 : r ≤ r^2 := le_self_pow₀ hrr (by norm_num)
  have hr4 : 1 ≤ r^4 := one_le_pow₀ hrr
  have hMr : M ≤ r^2 := y2.trans hr2
  have hprob' := HN n r M Λ y1 hrn (hlM ▸ le_max_left _ _) hM0 hMr le_rfl (hlM ▸ le_max_right _ _)
  set Q : (ℕ → ℝ) → Prop := Nice n r M Λ ⌈2*B+3⌉₊ (ε/16) 0 0 η
  have hU := uniform_law hf.dens n
  have hQ := tal_measurable hn0 Q
  refine ⟨unif (ext f) ⁻¹' {u | Q (tal u)}, hU.measurable hQ, ?_, ?_⟩
  · rw [← hf.law_ext, hU.measureReal_preimage hQ.nullMeasurableSet]
    have h1 := probReal_compl_eq_one_sub (μ := iidLaw uniformTime n) hQ
    have h2 : {u : Fin n → ℝ | Q (tal u)}ᶜ = {u | ¬ Q (tal u)} := rfl
    rw [h2] at h1
    have h3 : η ≤ p := min_le_left _ _
    linarith
  have hns := no_atoms f
  have hprob2 : IsProbabilityMeasure (densLaw f) := by rw [← hf.law_ext]; exact hprob
  have hmem := mem_unit hf.dens n
  rw [hf.law_ext] at hmem
  filter_upwards [pi_ae_injective (μ := densLaw f) n, hmem] with S hinj hu hSD ρ hρ
  have hNice : Q (tal (unif (ext f) S)) := hSD
  have hlen : (List.ofFn S).length = n := by simp
  have hreads := reads_tal hS hn0 hinj hu
  have e1 : n*(Λ/r^2) = Λ*r^4 := by rw [← hrn]; field_simp
  have h1r : 1 ≤ Λ*r^4 := one_le_mul_of_one_le_of_one_le hΛ hr4
  have hceil : ((blockSteps r Λ : ℕ):ℝ) < Λ*r^4+1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨Z, Z1, Z2, -, Z4⟩ := good_places hS hreads hlen hs (ρ := Λ/r^2) (ε := ε) hNice
    (by positivity) (by rw [e1]; exact h1r) (by rw [e1]; exact Nat.le_ceil _)
    (by rw [e1]; linarith)
    (Nat.ceil_le_ceil ((div_le_self (by positivity) hM1).trans
      (le_mul_of_one_le_left (by positivity) hΛ))) (Nat.ceil_pos.mpr (by positivity)) (by
      refine Nat.ceil_le.mpr ?_
      rw [← hrn]
      calc Λ*r^4 ≤ r*r^4 := by gcongr; linarith
        _ = r^5 := by ring
        _ ≤ r^6 := pow_le_pow_right₀ hrr (by norm_num))
    (Nat.le_ceil _) (by linarith) (by positivity) (by
      rw [div_le_iff₀ hε] at y4
      rw [← hrn, div_le_iff₀ (by positivity)]
      calc (3:ℝ) ≤ r*ε/2 := by linarith
        _ ≤ r^2*ε/2 := by gcongr
        _ = ε/2*(1/r^2)^2*r^6 := by field_simp
        _ ≤ _ := by gcongr) hη.le (by
      have : η ≤ b*(v-u)/8 := min_le_right _ _
      rw [div_le_iff₀ hb]; linarith)
  refine ⟨Z, Z1, fun x hx l r' h0 h1 h2 h3 h4 => Z2 x hx l r' h0 h1 h2 h3 (le_trans ?_ h4), Z4⟩
  rw [hr13] at hρ
  rwa [div_le_iff₀ (by positivity)]

/-- P is a pruning of a full tree grown with the score s among the cuts allowed by A. -/
def PrunedBy {X : List ℝ} (s : Cut X → Cut X → ℝ) (A : Rule X) (l : Cut X) (P : Tree X) (r : Cut X) :
    Prop :=
  ∃ T, Grown A (scoreGain s) l T r ∧ Prunes P T

/-- The gain of a cut next to an observation: 1/(nw) for least squares, log(1/(nw)) for likelihood. -/
def SpikeSize (s : ∀ X : List ℝ, Cut X → Cut X → ℝ) (n : ℕ) (w Δ : ℝ) : Prop :=
  (s = fun _ => lsScore) ∧ Δ = 1/(n*w) ∨ (s = fun _ => logScore) ∧ Δ = Real.log (1/(n*w))

/-- Both rows at once, one n at a time. -/
theorem tiny_event (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → ∃ (Δ₀ : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n → ∀ (w Δ : ℝ)
      (s : ∀ X : List ℝ, Cut X → Cut X → ℝ), 0 < w → SpikeSize s n w Δ → Δ₀ ≤ Δ →
        LossGe f n (c * (min (n:ℝ) Δ/n)^(2/3:ℝ)) (1-p) fun X => PrunedBy (s X) (realRule w) := by
  obtain ⟨b, B, K, hS⟩ := hf.shape
  obtain ⟨u, v, κ, hs₀⟩ := exists_slopeOn hf.smooth hne
  have hs := hs₀.ext
  have hb := hS.pos
  have hB := hS.one_le
  have huv := sub_pos.mpr hs.lt
  have huv1 : v-u ≤ 1 := by linarith [hs.left, hs.right]
  obtain ⟨ε, hε, ξ, hξ, hξ1, k, hk, ω, hω, H⟩ := tiny_numbers (K := K) hb hB hs.pos
    (show 0 < (v-u)/4 by linarith) (by linarith)
  refine ⟨k/2*((v-u)/4), by positivity, fun p hp => ?_⟩
  obtain ⟨R, N, hR, HQ⟩ := quiet_places hf.h1 hS hs hε hp
  set A := max (max 2 (4*(B+1))) (max (2*(Real.log (B+1)+1)) (max (2*(R/ξ)^3) (2/ω^3)))
  refine ⟨A, max N ⌈A⌉₊, fun n hn w Δ s hw hsΔ hΔ => ?_⟩
  have hAn : A ≤ n := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  obtain ⟨D, hD, hDp, HD⟩ := HQ n ((le_max_left _ _).trans hn)
  have hA : A ≤ min (n:ℝ) Δ := le_min hAn hΔ
  have hΔ' := hΔ
  simp only [A, max_le_iff] at hA hΔ'
  obtain ⟨⟨a1, -⟩, -, a4, a5⟩ := hA
  obtain ⟨⟨d1, d2⟩, d3, -, -⟩ := hΔ'
  have hn' : (0:ℝ) < n := by
    have := a1.trans (min_le_left _ _); linarith
  set m := min (n:ℝ) Δ with hm
  have hm0 : 0 < m := by linarith
  have hnw : 0 < n*w := by positivity
  -- the width is below 1/n
  have hwn : n*w ≤ 1 := by
    rcases hsΔ with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e, le_div_iff₀ hnw] at d1; linarith
    · by_contra hneg
      have h1 : 1/(n*w) ≤ 1 := by rw [div_le_one hnw]; exact (not_le.mp hneg).le
      have := Real.log_nonpos (by positivity) h1
      linarith
  -- y is the cube root of m/(2n)
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ y^3 = m/(2*n) := by
    refine ⟨(m/(2*n))^(1/3:ℝ), by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hyn : y^3*n = m/2 := by rw [hy]; field_simp
  have hy1 : y ≤ 1 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) zero_le_one ?_
    rw [hy, one_pow, div_le_one (by positivity)]
    have := min_le_left (n:ℝ) Δ; linarith
  have hwy : w ≤ ω*y := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    refine le_of_mul_le_mul_right ?_ hn'
    have e1 : (ω*y)^3*n = ω^3*(m/2) := by rw [← hyn]; ring
    rw [e1]
    rw [div_le_iff₀ (by positivity)] at a5
    have hn1 : (1:ℝ) ≤ n := by have := a1.trans (min_le_left _ _); linarith
    have hw1 : w ≤ 1 := by nlinarith
    calc w^3*n = w^2*(n*w) := by ring
      _ ≤ 1*1 := by gcongr; exact pow_le_one₀ hw.le hw1
      _ ≤ _ := by linarith
  obtain ⟨β, q, z⟩ := H y w hy0 hy1 hw hwy
  refine ⟨D, hD, hDp, ?_⟩
  filter_upwards [HD] with Y hY hYD l r P hroot
  rintro ⟨T, hT, hP⟩
  obtain ⟨Z, Z1, Z2, Z3⟩ := hY hYD (ξ*y) (by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    rw [mul_pow, cube_root, mul_pow, mul_assoc, hyn]
    rw [div_pow] at a4
    have : 2*(R^3/ξ^3)*ξ^3 ≤ m*ξ^3 := by gcongr
    have e : 2*(R^3/ξ^3)*ξ^3 = 2*R^3 := by field_simp
    linarith)
  have hlen : ((List.ofFn Y).length:ℝ) = n := by simp
  have hX : List.ofFn Y ≠ [] := by
    intro h0
    have h1 : ((List.ofFn Y).length:ℝ) = 0 := by rw [h0]; simp
    rw [hlen] at h1; linarith
  have hsc : s (List.ofFn Y) = lsScore ∨ s (List.ofFn Y) = logScore := by
    rcases hsΔ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [.inl rfl, .inr rfl]
  have hsp : Spike (s (List.ofFn Y)) w (B+1) ((List.ofFn Y).length*y^3) := by
    have hle : (List.ofFn Y).length*y^3 ≤ Δ/2 := by
      rw [hlen]; have := min_le_right (n:ℝ) Δ; linarith
    rcases hsΔ with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · have := ls_peel hX hw (H := B+1) (by
        rw [hlen]; rw [e, le_div_iff₀ hnw] at d2; exact d2)
      rw [hlen, ← e] at this
      exact fun l d r h1 h2 h3 h4 => hle.trans (this l d r h1 h2 h3 h4)
    · have := log_peel hX hw (H := B+1) (by rw [hlen, ← e]; exact d3)
      rw [hlen, ← e] at this
      exact fun l d r h1 h2 h3 h4 => hle.trans (this l d r h1 h2 h3 h4)
  have hroot1 : l.x < r.x := by rw [hroot.left, hroot.right]; exact zero_lt_one
  have main := tiny_cost hS hs z hX hsc hsp Z1 Z2 hP hT hroot.left.ge hroot.right.le (by
    rw [hroot.left, hroot.right, sub_zero]
    calc ξ*y ≤ 1*1 := by gcongr
      _ = 1 := one_mul 1)
  have hin : ∀ l c r : Cut (List.ofFn Y), realRule w l c r → Inside l c r := fun _ _ _ h => h.1
  have hlegal := hT.legal.prune hP
  rw [← treeLoss_ext hroot, treeLoss_eq hlegal hin hroot1 (hS.cont.intervalIntegrable _ _)
      ((hS.cont.pow 2).intervalIntegrable _ _), loss_cost hS.cont (hlegal.inside hin hroot1)]
  have h7 : 0 ≤ err (ext f) l r^2/(r.x-l.x) := div_nonneg (sq_nonneg _) (sub_pos.mpr hroot1).le
  have h8 := mul_le_mul_of_nonneg_left (Z3 l r hroot.left hroot.right) z.k0
  have h9 : (m/n)^(2/3:ℝ) ≤ 2*y^2 := by
    have e1 : m/n = 2*y^3 := by rw [hy]; field_simp
    have e2 : (y^3)^(2/3:ℝ) = y^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]; norm_num
    rw [e1, Real.mul_rpow zero_le_two (by positivity), e2]
    gcongr
    calc (2:ℝ)^(2/3:ℝ) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h10 : k/2*((v-u)/4)*(m/n)^(2/3:ℝ) ≤ k*y^2*((v-u)/4) := by
    calc _ ≤ k/2*((v-u)/4)*(2*y^2) := by gcongr
      _ = _ := by ring
  linarith

/-- **Least squares, third row of Theorem 3, lower bound.** Let f be a positive, nonconstant C^1
density on [0,1], and allow all real cuts with least width w. If n w tends to 0, then with
probability tending to one every pruning of the full tree has loss at least
c min(1, 1/(n^2 w))^(2/3). -/
theorem ls_tiny (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → Tendsto (fun n : ℕ => n * w n) atTop (𝓝 0) →
      ∀ p < 1, ∀ᶠ n : ℕ in atTop, LossGe f n (c * min 1 (1/(n^2 * w n))^(2/3:ℝ)) p
        fun _ => PrunedBy lsScore (realRule (w n)) := by
  obtain ⟨c, hc, H⟩ := tiny_event hf hne
  refine ⟨c, hc, fun w hw h0 p hp => ?_⟩
  obtain ⟨Δ₀, N, H⟩ := H (1-p) (by linarith)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
    h0.eventually_lt_const (show 0 < 1/(max Δ₀ 1) by positivity)] with n hN hn h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hwn := hw n
  have := H n hN (w n) (1/(n*w n)) (fun _ => lsScore) hwn (.inl ⟨rfl, rfl⟩) (by
    refine (le_max_left Δ₀ 1).trans ?_
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]; linarith)
  rw [sub_sub_cancel, ← min_div_div_right hn'.le, div_self hn'.ne',
    show 1/((n:ℝ)*w n)/n = 1/(n^2*w n) by field_simp] at this
  exact this

/-- **Likelihood, last row of Theorem 3, lower bound.** The same for the likelihood score, with loss
at least c min(1, log(1/(n w))/n)^(2/3). -/
theorem log_tiny (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → Tendsto (fun n : ℕ => n * w n) atTop (𝓝 0) →
      ∀ p < 1, ∀ᶠ n : ℕ in atTop, LossGe f n (c * min 1 (Real.log (1/(n * w n))/n)^(2/3:ℝ)) p
        fun _ => PrunedBy logScore (realRule (w n)) := by
  obtain ⟨c, hc, H⟩ := tiny_event hf hne
  refine ⟨c, hc, fun w hw h0 p hp => ?_⟩
  obtain ⟨Δ₀, N, H⟩ := H (1-p) (by linarith)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
    h0.eventually_lt_const (Real.exp_pos (-Δ₀))] with n hN hn h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hwn := hw n
  have := H n hN (w n) (Real.log (1/(n*w n))) (fun _ => logScore) hwn (.inr ⟨rfl, rfl⟩) (by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    calc Real.exp Δ₀*(n*w n) ≤ Real.exp Δ₀*Real.exp (-Δ₀) := by gcongr
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  rw [sub_sub_cancel, ← min_div_div_right hn'.le, div_self hn'.ne'] at this
  exact this

end GrownTree

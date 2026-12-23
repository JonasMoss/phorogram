module

public import PhiFinite.ShortFlat
public import PhiFinite.ShortCount
import Mathlib.Tactic

/-! # Short bins cover little

Lemma 8(a) of `oracle/notes/phi-law-finite.md`. `short_scale` is the mean of `short_le` at one
scale. The thresholds ρ_k fall geometrically. The bins with lengths between ρ_{k+1} and ρ_k are
counted by the difference of the mean lengths, and the sum over k telescopes. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ ρ' Y ε : ℝ} {H M : ℕ} {S : Set ℕ}

theorem flatStep_measurable (δ ρ Y : ℝ) (H x : ℕ) : MeasurableSet (flatStep δ ρ Y H x) := by
  have e : flatStep δ ρ Y H x = ⋃ u : ℕ, ⋃ v : ℕ, {_g | x ≤ u ∧ δ * ((u:ℝ) - x) ≤ ρ ∧ v ≤ x + H ∧
      δ * ((x:ℝ) + H - v) ≤ ρ} ∩ {g | √δ * |psum g v - psum g u| ≤ Y * (δ * H)} := by
    ext g; simp only [flatStep, mem_iUnion, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [e]
  exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
    (MeasurableSet.const _).inter (measurableSet_le
      (((psum_measurable v).sub (psum_measurable u)).norm.const_mul _) measurable_const)

/-- The length of the short bins of the chain without the points of S. -/
def shortS (δ e : ℝ) (S : Set ℕ) (M : ℕ) (ρ : ℝ) (g : ℕ → ℝ) : ℝ :=
  shortLen δ ρ (pts (finCost δ e (wall δ e S M g) g) M)

theorem shortS_nonneg (hδ : 0 ≤ δ) (g : ℕ → ℝ) : 0 ≤ shortS δ e S M ρ g := shortLen_nonneg hδ

theorem shortS_le (hδ : 0 ≤ δ) (g : ℕ → ℝ) : shortS δ e S M ρ g ≤ δ * M :=
  shortLen_le hδ fun _ hk => pts_le hk

theorem shortS_integrable (hδ : 0 ≤ δ) : Integrable (shortS δ e S M ρ) gaussLaw := by
  have hm : Measurable (shortS δ e S M ρ) :=
    of_pts_measurable (F := fun _ P => shortLen δ ρ P)
      (finCost_measurable δ e (wall_measurable δ e S M)) M fun _ => measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable (δ*M) (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (shortS_nonneg hδ g)]
  exact shortS_le hδ g

/-- **One scale.** -/
theorem short_scale (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (he : 0 < e) (he1 : e ≤ 1) (hY : 0 < Y)
    (hε : 0 ≤ ε) (hρ : 0 < ρ) (hρ' : ρ ≤ ρ') (hH : 0 < H) (hH2 : 2 * ρ ≤ δ * H) (hM : Even M)
    (hl : 1 ≤ δ * M) (hS : ∀ k ∈ S, Odd k)
    (hf : ∀ x, gaussLaw (flatStep δ ρ Y H x) ≤ ENNReal.ofReal ε) :
    ∫ g, shortS δ e S M ρ g ∂gaussLaw ≤ ε * (δ * M) + δ * H + 2 * (δ * H) * (δ * M / ρ' +
      (∫ g, shortS δ e S M ρ' g ∂gaussLaw - ∫ g, shortS δ e S M ρ g ∂gaussLaw) / ρ) +
        4 * (δ * M) / Y^2 := by
  classical
  let c (g : ℕ → ℝ) := finCost δ e (wall δ e S M g) g
  have hsite (g : ℕ → ℝ) : Site (wall δ e S M g) := wall_site hδ he hS M g
  have hc0 (g : ℕ → ℝ) (i j : ℕ) (h : i < j) : 0 ≤ c g i j :=
    finCost_nonneg hδ he ((hsite g).1 j) g h
  -- the least cost
  have hoptm : Measurable fun g => opt (c g) M :=
    opt_measurable (finCost_measurable δ e (wall_measurable δ e S M)) M
  have hopt0 (g : ℕ → ℝ) : 0 ≤ opt (c g) M := opt_nonneg (hc0 g) M
  have hmean := mean_price hδ hδ1 he he1 hM hl hsite
  have hopti : Integrable (fun g => opt (c g) M) gaussLaw := by
    refine ⟨hoptm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hopt0)]
    exact hmean.trans_lt ENNReal.ofReal_lt_top
  have hopt : ∫ g, opt (c g) M ∂gaussLaw ≤ 4 * (δ * M) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hopti (ae_of_all _ hopt0)] at hmean
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hmean
  -- the flat steps
  let F (r : ℕ) : (ℕ → ℝ) → ℝ := (flatStep δ ρ Y H (H*r)).indicator fun _ => 1
  have hFi (r : ℕ) : Integrable (F r) gaussLaw :=
    (integrable_const _).indicator (flatStep_measurable _ _ _ _ _)
  have hFm (r : ℕ) : ∫ g, F r g ∂gaussLaw ≤ ε := by
    rw [integral_indicator_const _ (flatStep_measurable _ _ _ _ _), smul_eq_mul, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal hε (hf _)
  have hsum : ∫ g, ∑ r ∈ Finset.range (M/H), F r g ∂gaussLaw ≤ (M/H : ℕ) * ε := by
    rw [integral_finsetSum _ fun r _ => hFi r]
    refine (Finset.sum_le_sum fun r _ => hFm r).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsumi : Integrable (fun g => ∑ r ∈ Finset.range (M/H), F r g) gaussLaw :=
    integrable_finsetSum _ fun r _ => hFi r
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  -- one path
  have key (g : ℕ → ℝ) : shortS δ e S M ρ g ≤ δ * H * (∑ r ∈ Finset.range (M/H), F r g) +
      (δ * H + 2 * (δ * H) * (δ * M / ρ')) +
      2 * (δ * H) / ρ * (shortS δ e S M ρ' g - shortS δ e S M ρ g) + 1 / Y^2 * opt (c g) M := by
    have h1 := short_le (c := c g) (g := g) (M := M) hδ hY hH hH2 fun a b hab _ => by
      have h2 : (0:ℝ) < (b:ℝ) - a := len_pos hab
      have k1 := flagF_nonneg g a
      have k2 := flagF_nonneg g b
      have k3 := (hsite g).1 b
      have h3 : 0 ≤ (δ*√δ)^2 * ((b:ℝ) - a)^3 / 12 := by positivity
      have h4 : 0 ≤ e/((b:ℝ)-a) + √e*(δ*√δ)*((b:ℝ)-a)*(flagF g a + flagF g b) +
        wall δ e S M g b := by positivity
      change _ ≤ finCost δ e (wall δ e S M g) g a b
      unfold finCost baseCost; linarith
    have h2 := long_card (P := pts (c g) M) (δ := δ) hδ.le hρ hρ' fun _ hk => pts_le hk
    have h3 : (((Finset.range (M/H)).filter fun r => g ∈ flatStep δ ρ Y H (H*r)).card : ℝ) =
        ∑ r ∈ Finset.range (M/H), F r g := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun r _ => by simp only [F, indicator_apply]
    rw [h3] at h1
    change shortLen δ ρ (pts (c g) M) ≤ _
    have h4 : δ * H * (2 * ((longBins δ ρ (pts (c g) M)).card : ℝ)) ≤
        δ * H * (2 * (δ * M / ρ' + (shortS δ e S M ρ' g - shortS δ e S M ρ g) / ρ)) := by
      gcongr; exact h2
    refine h1.trans ?_
    have h5 : opt (c g) M / Y^2 = 1/Y^2 * opt (c g) M := by ring
    have h6 : 2 * (δ * H) / ρ * (shortS δ e S M ρ' g - shortS δ e S M ρ g) =
        δ * H * (2 * ((shortS δ e S M ρ' g - shortS δ e S M ρ g) / ρ)) := by ring
    rw [h5, h6]
    linarith
  have i1 : Integrable (fun g => δ * H * (∑ r ∈ Finset.range (M/H), F r g)) gaussLaw :=
    hsumi.const_mul _
  have i2 : Integrable (fun _ : ℕ → ℝ => δ * H + 2 * (δ * H) * (δ * M / ρ')) gaussLaw :=
    integrable_const _
  have i3 : Integrable (fun g => 2 * (δ * H) / ρ * (shortS δ e S M ρ' g - shortS δ e S M ρ g))
      gaussLaw := ((shortS_integrable hδ.le).sub (shortS_integrable hδ.le)).const_mul _
  have i4 : Integrable (fun g => 1 / Y^2 * opt (c g) M) gaussLaw := hopti.const_mul _
  have h1 := integral_mono (shortS_integrable hδ.le) (((i1.add i2).add i3).add i4) key
  have e1 := integral_add ((i1.add i2).add i3) i4
  have e2 := integral_add (i1.add i2) i3
  have e3 := integral_add i1 i2
  simp only [Pi.add_apply] at h1 e1 e2 e3
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (shortS_integrable hδ.le) (shortS_integrable hδ.le), integral_const] at h1
  simp only [probReal_univ, one_smul] at h1
  refine h1.trans ?_
  have h2 : δ * H * ∫ g, ∑ r ∈ Finset.range (M/H), F r g ∂gaussLaw ≤ ε * (δ * M) := by
    have h3 : (H:ℝ) * (M/H : ℕ) ≤ M := by exact_mod_cast Nat.mul_div_le M H
    calc _ ≤ δ * H * ((M/H : ℕ) * ε) := by gcongr
      _ = δ * ε * (H * (M/H : ℕ)) := by ring
      _ ≤ δ * ε * M := by gcongr
      _ = _ := by ring
  have h4 : 1/Y^2 * ∫ g, opt (c g) M ∂gaussLaw ≤ 4 * (δ * M) / Y^2 := by
    calc _ ≤ 1/Y^2 * (4 * (δ * M)) := by gcongr
      _ = _ := by ring
  have h5 (a : ℝ) : 2 * (δ * H) / ρ * a = 2 * (δ * H) * (a / ρ) := by ring
  rw [h5]
  linarith

/-- The telescoping sum. -/
theorem fall_sum {m : ℕ → ℝ} {B C : ℝ} {N : ℕ} (hm : ∀ k < N, m (k+1) ≤ m k)
    (h : ∀ k < N, m (k+1) ≤ B + C * (m k - m (k+1))) :
    ∀ k ≤ N, k * m k + C * m k ≤ k * B + C * m 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := mul_le_mul_of_nonneg_left (hm k hk) (Nat.cast_nonneg (α := ℝ) k)
    have h3 := h k hk
    push_cast; linarith

/-- **Lemma 8(a).** -/
theorem short_len_rare : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ ρ δ₀ : ℝ, 0 < ρ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (shortLen δ ρ (pts (finCost δ e (wall δ e S M g) g) M)) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) := by
  intro e ε he he1 hε
  set η := min 1 (ε/16)
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε/16 := min_le_right _ _
  set Y := 4/√ε
  have hY : 0 < Y := by positivity
  have hY2 : 4/Y^2 = ε/4 := by
    rw [div_pow, Real.sq_sqrt hε.le]; field_simp
  obtain ⟨A₀, h₀, -, hh, hflat⟩ := flat_step Y η hY hη0
  set A := max A₀ 2
  have hA2 : 2 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  set θ := η/(2*A)
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  set r₀ := min 1 h₀
  have hr0 : 0 < r₀ := lt_min one_pos hh
  let R (k : ℕ) : ℝ := r₀ * θ^k
  have hR (k : ℕ) : 0 < R k := by positivity
  have hR1 (k : ℕ) : R k ≤ r₀ := mul_le_of_le_one_right hr0.le (pow_le_one₀ hθ.le hθ1)
  have hRs (k : ℕ) : R (k+1) = R k * θ := by simp only [R, pow_succ]; ring
  have hRa {j k : ℕ} (h : j ≤ k) : R k ≤ R j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ.le hθ1 h) hr0.le
  obtain ⟨N, hN⟩ := exists_nat_gt (8*A/ε)
  have hN0 : (0:ℝ) < N := lt_trans (by positivity) hN
  refine ⟨R N, min (R N) (1/8), hR N, lt_min (hR N) (by norm_num), fun δ M S hδ hδ' hM hl hS => ?_⟩
  have hδR := hδ'.trans (min_le_left _ _)
  have hδ1 := hδ'.trans (min_le_right _ _)
  have hl0 : 0 ≤ δ * M := by linarith
  let m (k : ℕ) : ℝ := ∫ g, shortS δ e S M (R k) g ∂gaussLaw
  have mono (k : ℕ) : m (k+1) ≤ m k := by
    refine integral_mono (shortS_integrable hδ.le) (shortS_integrable hδ.le) fun g => ?_
    exact shortLen_mono hδ.le (hRa k.le_succ)
  have step (k : ℕ) (hk : k < N) :
      m (k+1) ≤ (4*η + ε/4) * (δ * M) + 4*A * (m k - m (k+1)) := by
    set h := η * R k with hh'
    have hhA : h = 2*A * R (k+1) := by rw [hRs]; simp only [θ, h]; field_simp
    have hh0 : 0 < h := by positivity
    have hhη : h ≤ η := mul_le_of_le_one_right hη0.le ((hR1 k).trans (min_le_left _ _))
    have hhh : h ≤ h₀ := by
      calc h ≤ 1 * R k := mul_le_mul_of_nonneg_right hη1 (hR k).le
        _ ≤ h₀ := by rw [one_mul]; exact (hR1 k).trans (min_le_right _ _)
    have hδk : δ ≤ R (k+1) := hδR.trans (hRa hk)
    set H := ⌊h/δ⌋₊ with hH
    have a1 : δ * H ≤ h := by
      have := Nat.floor_le (show 0 ≤ h/δ by positivity)
      rw [le_div_iff₀ hδ] at this; linarith
    have a2 : h - δ < δ * H := by
      have := Nat.lt_floor_add_one (h/δ)
      rw [div_lt_iff₀ hδ] at this; linarith
    have hRk := hR (k+1)
    have a3 : A * R (k+1) ≤ δ * H := by nlinarith
    have a4 : 2 * R (k+1) ≤ δ * H := by nlinarith
    have hH0 : 0 < H := by
      have h1 : 0 < δ * H := by linarith
      exact_mod_cast pos_of_mul_pos_right h1 hδ.le
    have h1 := short_scale hδ hδ1 he he1 hY hη0.le hRk (hRa k.le_succ) hH0 a4 hM hl hS
      fun x => hflat δ (R (k+1)) H x hδ hδk
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) hRk.le).trans a3) (a1.trans hhh)
    refine h1.trans ?_
    have hd : 0 ≤ m k - m (k+1) := sub_nonneg.2 (mono k)
    have b1 : δ * H ≤ η * (δ * M) := by nlinarith
    have b2 : 2 * (δ * H) * (δ * M / R k + (m k - m (k+1)) / R (k+1)) ≤
        2*η * (δ * M) + 4*A * (m k - m (k+1)) := by
      have hRk0 := hR k
      calc _ ≤ 2 * h * (δ * M / R k + (m k - m (k+1)) / R (k+1)) := by gcongr
        _ = 2 * (h / R k) * (δ * M) + 2 * (h / R (k+1)) * (m k - m (k+1)) := by ring
        _ = _ := by
          rw [show h / R k = η by rw [hh']; field_simp,
            show h / R (k+1) = 2*A by rw [hhA]; field_simp]
          ring
    have b3 : 4 * (δ * M) / Y^2 = ε/4 * (δ * M) := by rw [← hY2]; ring
    rw [b3]
    change _ + _ + 2 * (δ * H) * (δ * M / R k + (m k - m (k+1)) / R (k+1)) + _ ≤ _
    linarith
  have h1 := fall_sum (fun k _ => mono k) step N le_rfl
  have hm0 : 0 ≤ m N := integral_nonneg fun g => shortS_nonneg hδ.le g
  have hm1 : m 0 ≤ δ * M := by
    have := integral_mono (shortS_integrable (e := e) (S := S) (M := M) (ρ := R 0) hδ.le)
      (integrable_const (δ * M)) fun g => shortS_le hδ.le g
    simpa using this
  have h2 : m N ≤ ε * (δ * M) := by
    rw [div_lt_iff₀ hε] at hN
    have h3 : 0 ≤ 4*A * m N := by positivity
    have h4 : 4*A * m 0 ≤ N * (ε/2) * (δ * M) := by
      calc _ ≤ 4*A * (δ * M) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hl0
    have h5 : (4*η + ε/4) * (δ * M) ≤ ε/2 * (δ * M) := by gcongr; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hN0.le
    refine le_of_mul_le_mul_left ?_ hN0
    linarith
  change ∫⁻ g, ENNReal.ofReal (shortS δ e S M (R N) g) ∂gaussLaw ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (shortS_integrable hδ.le)
    (ae_of_all _ fun g => shortS_nonneg hδ.le g)]
  exact ENNReal.ofReal_le_ofReal h2

end OracleCount.PhiFinite

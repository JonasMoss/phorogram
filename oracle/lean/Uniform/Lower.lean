module

public import Uniform.Block
public import Uniform.Cells
public import LineUpper.UnitStat
import Mathlib.Data.Nat.Nth

/-! # A uniform lower bound for the oracle risk

The oracle risk is at least c n^{-2/3}, with c depending only on a bound for the energy of the
density and on a lower bound for its largest value. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Uniform
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ}

/-- From a finite set of naturals one can take pairs with distance at least m inside a pair. The
pairs follow each other with distance at least two. -/
theorem exists_pairs (L : Finset ℕ) (m : ℕ) : ∃ u v : ℕ → ℕ,
    (∀ r, (r+1)*(m+2) ≤ L.card → u r ∈ L ∧ v r ∈ L ∧ u r + m ≤ v r) ∧
      ∀ r, (r+2)*(m+2) ≤ L.card → v r + 2 ≤ u (r+1) := by
  have hf : (Set.ofPred fun i => i ∈ L).Finite := L.finite_toSet
  have hc : hf.toFinset.card = L.card := by congr 1; ext i; simp
  let E := Nat.nth fun i => i ∈ L
  have hm {i : ℕ} (hi : i < L.card) : E i ∈ L := Nat.nth_mem_of_lt_card hf (by rwa [hc])
  have hs : StrictMonoOn E (Iio L.card) := by
    have := Nat.nth_strictMonoOn hf; rwa [hc] at this
  have hg (i d : ℕ) (h : i + d < L.card) : E i + d ≤ E (i+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hs (show i+d ∈ Iio L.card by simp; omega) (show i+(d+1) ∈ Iio L.card from h)
        (by omega)
      omega
  refine ⟨fun r => E (r*(m+2)), fun r => E (r*(m+2)+m), fun r hr => ?_, fun r hr => ?_⟩
  · have : r*(m+2)+m+2 ≤ L.card := by linarith
    exact ⟨hm (by omega), hm (by omega), hg _ _ (by omega)⟩
  · have e : (r+1)*(m+2) = r*(m+2)+m+2 := by ring
    have h1 : r*(m+2)+m+2 < L.card := by nlinarith
    have := hg (r*(m+2)+m) 2 h1
    simpa only [e] using this

/-- The integrals over disjoint intervals add up to at most the integral over [0,1]. -/
theorem sum_pieces {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) (hi : IntervalIntegrable F volume 0 1)
    {z e : ℕ → ℝ} {R : ℕ} (h : ∀ r < R, 0 ≤ z r ∧ z r ≤ e r ∧ e r ≤ 1)
    (hs : ∀ r, r + 1 < R → e r ≤ z (r+1)) :
    ∑ r ∈ Finset.range R, ∫ x in z r..e r, F x ≤ ∫ x in (0:ℝ)..1, F x := by
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable F volume a b := hi.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
  have key (k : ℕ) (hk : k < R) :
      ∑ r ∈ Finset.range (k+1), ∫ x in z r..e r, F x ≤ ∫ x in (0:ℝ)..e k, F x := by
    induction k with
    | zero =>
      obtain ⟨h0, h1, h2⟩ := h 0 hk
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      exact intervalIntegral.integral_mono_interval h0 h1 le_rfl (Eventually.of_forall hF)
        (hsub le_rfl (h0.trans h1) h2)
    | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := h (k+1) hk
      obtain ⟨g0, g1, g2⟩ := h k (by omega)
      have h3 := hs k hk
      rw [Finset.sum_range_succ]
      have e1 := intervalIntegral.integral_add_adjacent_intervals
        (hsub le_rfl (g0.trans g1) g2) (hsub (g0.trans g1) (h3.trans h1) h2)
      have h4 := intervalIntegral.integral_mono_interval h3 h1 le_rfl (Eventually.of_forall hF)
        (hsub (g0.trans g1) (h3.trans h1) h2)
      linarith [ih (by omega)]
  rcases R.eq_zero_or_pos with rfl | hR
  · simpa using intervalIntegral.integral_nonneg_of_forall zero_le_one hF
  · have h1 := key (R-1) (by omega)
    rw [Nat.sub_add_cancel hR] at h1
    obtain ⟨g0, g1, g2⟩ := h (R-1) (by omega)
    exact h1.trans (intervalIntegral.integral_mono_interval le_rfl (g0.trans g1) g2
      (Eventually.of_forall hF) hi)

/-- **The lower bound for one density and one sample size.** The conditions on n are explicit. -/
theorem lower_step {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ)
    (hbl : ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
      ∀ z l r e : ℝ, 0 ≤ z → z < l → l ≤ r → r < e → e ≤ 1 →
      prim f e - prim f z ≤ 1/2 → e - z ≤ prim f e - prim f z → 1 ≤ n*(e-z) →
      n*(prim f l - prim f z) + 1 ≤ θ*(n*(e-z)) → n*(prim f e - prim f r) + 1 ≤ θ*(n*(e-z)) →
      ∀ β : ℝ, 0 < β → β ≤ 1/16 → (∀ c, β ≤ n * ∫ x in z..l, (c - f x)^2) →
      (∀ c, β ≤ n * ∫ x in r..e, (c - f x)^2) →
      ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧
        κ*β ≤ ∫ X, Z X ∂iidLaw (densLaw f) n ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
          Z X ≤ n * ∫ x in z..e, (histogram X B x - f x)^2)
    {Γ η β : ℝ} (hΓ : 0 < Γ) (hη : 0 < η) (hβ0 : 0 < β) (hβ : β ≤ 1/16)
    (hβ1 : β ≤ η^4/(256*Γ)) {m : ℕ} (hm2 : 2 ≤ m) (hm : 2*(2+Γ)+1 ≤ θ*m)
    (hD : Dens f g) (hg : ∫ x in (0:ℝ)..1, g x^2 ≤ Γ) (hsup : ∃ x ∈ Icc (0:ℝ) 1, 1+η ≤ f x)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 0 < N) (hN3 : (N:ℝ)^3 ≤ 8*n) (hN1 : 16*Γ ≤ η^2*N)
    (hN2 : Γ*N ≤ n*η^2) (hN4 : 6*(m+2) ≤ η^2/(32*Γ)*N)
    (hoi : Integrable (oracleLoss f) (iidLaw (densLaw f) n)) :
    κ*β*(η^2/(32*Γ)/(2*(m+2)))*N ≤ n * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n := by
  obtain ⟨y, hy, hfy⟩ := hsup
  obtain ⟨a, b, ha, hab, hb, hfab, hf1⟩ := exists_rise hD hη hy hfy
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have := hD.prob
  have hcard := many_jumps hD ha hab hb hη hg hfab hN hN1
  set w := (b-a)/N with hwd
  have hw : 0 < w := div_pos (by linarith) hN'
  have hwN : N*w = b-a := by rw [hwd]; field_simp
  have hηw : η^2 ≤ Γ*(N*w) := by
    have h1 := (sq_le_sq.mpr (by rwa [abs_of_pos hη]) : η^2 ≤ (f b - f a)^2).trans
      (incr_sq hD ha hab.le hb)
    rw [hwN]
    linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ b-a by linarith)]
  have hnw : 1 ≤ n*w := by
    refine le_of_mul_le_mul_left ?_ (show 0 < Γ*N by positivity)
    have := mul_le_mul_of_nonneg_left hηw hn'.le
    linarith
  set L := (Finset.range (N-1)).filter fun i : ℕ =>
    w*η/(4*N) ≤ |jump f (a + i*w) w| with hL
  let x (i : ℕ) : ℝ := a + i*w
  have hx0 (i) : 0 ≤ x i := by simp only [x]; positivity
  have hxa (i) : a ≤ x i := by simp only [x]; linarith [show 0 ≤ (i:ℝ)*w by positivity]
  have hxb {i : ℕ} (hi : i ∈ L) : x i + w + w ≤ b := by
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have h2 : ((i+2:ℕ):ℝ) ≤ N := by exact_mod_cast (by omega : i+2 ≤ N)
    push_cast at h2
    simp only [x]
    linarith [mul_le_mul_of_nonneg_right h2 hw.le]
  have hbias {i : ℕ} (hi : i ∈ L) (c : ℝ) :
      β ≤ n * ∫ t in x i..(x i+w+w), (c - f t)^2 := by
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs] at h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h2
      (by positivity)).trans (jump_bias hD hw c)) hn'.le)
    refine hβ1.trans ?_
    have e : (n:ℝ)*((w*η/(4*N))^2/(2*w)) = n*w*η^2/(32*N^2) := by field_simp; norm_num
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hηw (show 0 ≤ 32*η^2*(N:ℝ)^2 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hN3 (show 0 ≤ 32*η^2*Γ*w by positivity)
    linarith
  -- pairs of windows
  obtain ⟨u, v, huv, hvu⟩ := exists_pairs L m
  let R := L.card/(m+2)
  have hR (r : ℕ) (hr : r < R) : (r+1)*(m+2) ≤ L.card :=
    (Nat.mul_le_mul_right _ hr).trans (Nat.div_mul_le_self _ _)
  let z (r : ℕ) := x (u r)
  let e (r : ℕ) := x (v r)+w+w
  have hze (r : ℕ) (hr : r < R) : z r + m*w + w + w ≤ e r := by
    have h1 := (huv r (hR r hr)).2.2
    have h2 : (u r:ℝ) + m ≤ v r := by exact_mod_cast h1
    simp only [z, e, x]
    linarith [mul_le_mul_of_nonneg_right h2 hw.le]
  have hmw : 0 ≤ (m:ℝ)*w := by positivity
  have hord (r : ℕ) (hr : r < R) : 0 ≤ z r ∧ z r ≤ e r ∧ e r ≤ 1 :=
    ⟨hx0 _, by linarith [hze r hr], (hxb (huv r (hR r hr)).2.1).trans hb⟩
  have hsep (r : ℕ) (hr : r+1 < R) : e r ≤ z (r+1) := by
    have h2 : (v r:ℝ) + 2 ≤ u (r+1) := by exact_mod_cast hvu r (hR (r+1) hr)
    simp only [z, e, x]
    linarith [mul_le_mul_of_nonneg_right h2 hw.le]
  let p (r : ℕ) := prim f (e r) - prim f (z r)
  have hp (r : ℕ) (hr : r < R) : 0 ≤ p r := sub_nonneg.mpr (hD.mono (hord r hr).2.1)
  have hps : ∑ r ∈ Finset.range R, p r ≤ 1 := by
    simp only [p, prim_sub hD.cont]
    exact (sum_pieces hD.nonneg (hD.cont.intervalIntegrable _ _) hord hsep).trans_eq hD.mass
  let good := (Finset.range R).filter fun r => p r ≤ 1/2
  have hgood : (R:ℝ) - 2 ≤ good.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range R) (fun r => p r ≤ 1/2)
    have h2 : ((Finset.range R).filter fun r => ¬ p r ≤ 1/2).card • (1/2:ℝ) ≤ 1 :=
      (Finset.card_nsmul_le_sum _ _ _ fun r hr =>
        (not_le.mp (Finset.mem_filter.mp hr).2).le).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ =>
          hp r (Finset.mem_range.mp hr)).trans hps)
    rw [nsmul_eq_mul] at h2
    rw [Finset.card_range] at h1
    have h3 : (good.card:ℝ) + ((Finset.range R).filter fun r => ¬ p r ≤ 1/2).card = R := by
      exact_mod_cast h1
    linarith
  -- masses
  have hmass {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      prim f t - prim f s ≤ (2+Γ)*(t-s) := by
    rw [prim_sub hD.cont]
    refine (intervalIntegral.integral_mono_on hst (hD.cont.intervalIntegrable _ _)
      intervalIntegrable_const fun q hq => (hD.sup_le ⟨hs.trans hq.1, hq.2.trans ht⟩).trans
        (add_le_add le_rfl hg)).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hblock (r : ℕ) (hr : r ∈ good) : ∃ Z : (Fin n → ℝ) → ℝ,
      Integrable Z (iidLaw (densLaw f) n) ∧ κ*β ≤ ∫ X, Z X ∂iidLaw (densLaw f) n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        Z X ≤ n * ∫ x in z r..e r, (histogram X B x - f x)^2 := by
    obtain ⟨hr0, hr1⟩ := Finset.mem_filter.mp hr
    have hrR := Finset.mem_range.mp hr0
    obtain ⟨h1, h2, h3⟩ := huv r (hR r hrR)
    obtain ⟨o1, o2, o3⟩ := hord r hrR
    have h4 := hze r hrR
    have h5 : 2*w ≤ m*w := mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hw.le
    have h6 : (n*w)*(2*(2+Γ)+1) ≤ θ*(n*(e r - z r)) := by
      have h7 : θ*(n*(m*w)) ≤ θ*(n*(e r - z r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hn'.le) hθ.le
      have h8 := mul_le_mul_of_nonneg_left hm (show 0 ≤ n*w by positivity)
      linarith
    have h7 {s : ℝ} (hs : 0 ≤ s) (hs1 : s+w+w ≤ 1) :
        n*(prim f (s+w+w) - prim f s) + 1 ≤ θ*(n*(e r - z r)) := by
      have h8 := mul_le_mul_of_nonneg_left (hmass hs (show s ≤ s+w+w by linarith) hs1) hn'.le
      linarith
    refine hbl f g hD n hn (z r) (z r+w+w) (x (v r)) (e r) o1 (by linarith)
      (by simp only [e] at h4; linarith) (by simp only [e]; linarith) o3 hr1 ?_ ?_
      (h7 o1 (by linarith)) (h7 (hx0 _) o3) β hβ0 hβ (hbias h1) (hbias h2)
    · rw [prim_sub hD.cont]
      have := intervalIntegral.integral_mono_on o2 (intervalIntegrable_const (c := (1:ℝ)))
        (hD.cont.intervalIntegrable (μ := volume) _ _) fun q hq =>
          hf1 q ⟨(hxa _).trans hq.1, hq.2.trans (hxb h2)⟩
      simpa using this
    · have := mul_le_mul_of_nonneg_left (show w ≤ e r - z r by linarith) hn'.le
      linarith
  choose! Z hZi hZe hZb using hblock
  have hae : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ r ∈ good, ∀ B, FreePartition B →
      Z r X ≤ n * ∫ x in z r..e r, (histogram X B x - f x)^2 :=
    (Finset.eventually_all good).mpr fun r hr => hZb r hr
  have hle : ∀ᵐ X ∂iidLaw (densLaw f) n, ∑ r ∈ good, Z r X ≤ n * oracleLoss f X := by
    filter_upwards [hae] with X hX
    have hne : Nonempty {C : Bins // FreePartition C} :=
      ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
    rw [← div_le_iff₀' hn']
    refine le_ciInf fun B => ?_
    rw [div_le_iff₀' hn']
    refine (Finset.sum_le_sum fun r hr => hX r hr B B.property).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hn'.le
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ =>
      intervalIntegral.integral_nonneg_of_forall (hord r (Finset.mem_range.mp hr)).2.1
        fun _ => sq_nonneg _).trans ?_
    exact sum_pieces (fun _ => sq_nonneg _)
      (hist_err_int hD.cont X B.property le_rfl zero_le_one le_rfl) hord hsep
  have h2 := integral_mono_ae (integrable_finsetSum _ hZi) (hoi.const_mul (n:ℝ)) hle
  rw [integral_finsetSum _ hZi, integral_const_mul] at h2
  have h3 := Finset.card_nsmul_le_sum _ _ _ hZe
  rw [nsmul_eq_mul] at h3
  refine le_trans ?_ (h3.trans h2)
  -- the number of pairs
  have hG : (0:ℝ) < m+2 := by positivity
  have h4 : η^2/(32*Γ)*N ≤ L.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have h5 : (L.card:ℝ) ≤ (R+1)*(m+2) := by
    have := Nat.lt_div_mul_add (a := L.card) (show 0 < m+2 by omega)
    have h6 : L.card ≤ (R+1)*(m+2) := by simp only [R]; linarith
    exact_mod_cast h6
  have h6 : η^2/(32*Γ)*N/(2*(m+2)) ≤ R - 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc _ = (η^2/(32*Γ)*N/(2*(m+2)))*(κ*β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h6.trans hgood) (by positivity)

/-- **A uniform lower bound for the oracle risk**, in the scale n^{2/3}. -/
theorem oracle_lower_scaled (Γ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∀ f : ℝ → ℝ, H1Density f → (∫ x in (0:ℝ)..1, deriv f x^2) ≤ Γ →
      (∃ x ∈ Icc (0:ℝ) 1, 1+η ≤ f x) →
      c ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n := by
  obtain ⟨κ, θ, hκ, hθ, hbl⟩ := block_lower
  let G := |Γ|+1
  have hG : 0 < G := by positivity
  let β := min (1/16) (η^4/(256*G))
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge (max 2 ((2*(2+G)+1)/θ))
  have hm2 : 2 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hm3 : 2*(2+G)+1 ≤ θ*m := by
    have := (le_max_right _ _).trans hm
    rwa [div_le_iff₀' hθ] at this
  let q := η^2/(32*G)
  have hq : 0 < q := by positivity
  refine ⟨κ*β*(q/(2*(m+2))), by positivity, ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ (n:ℝ)^(1/3:ℝ) ∧ 16*G/η^2 ≤ (n:ℝ)^(1/3:ℝ) ∧
      6*(m+2)/q ≤ (n:ℝ)^(1/3:ℝ) := by
    filter_upwards [eventually_ge_atTop 2, cbrt_tendsto.eventually_ge_atTop 1,
      cbrt_tendsto.eventually_ge_atTop (16*G/η^2),
      cbrt_tendsto.eventually_ge_atTop (6*(m+2)/q)] with n h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun n hn f h hfΓ hsup => ?_⟩
  obtain ⟨hn2, ht1, ht2, ht3⟩ := hN₀ n hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hc : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  rw [← ext_risk h, scaled_eq hn0]
  set t := (n:ℝ)^(1/3:ℝ)
  have ht : 0 < t := by linarith
  have hN1 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
  have hN2 : (⌈t⌉₊:ℝ) ≤ 2*t := by linarith [Nat.ceil_lt_add_one ht.le]
  have hN' : (0:ℝ) < ⌈t⌉₊ := by linarith
  rw [div_le_iff₀ (by positivity)] at ht2 ht3
  have hg : ∫ x in (0:ℝ)..1, (Ioc (0:ℝ) 1).indicator (deriv f) x^2 ≤ G := by
    refine le_trans (le_of_eq ?_) (hfΓ.trans ((le_abs_self Γ).trans (by simp [G])))
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by simp only [indicator_of_mem hx]
  have hs := lower_step hκ hθ hbl hG hη hβ (min_le_left _ _) (min_le_right _ _) hm2 hm3 h.dens hg
    (by obtain ⟨x, hx, hfx⟩ := hsup; exact ⟨x, hx, by rwa [ext_eq hx]⟩) hn2
    (by exact_mod_cast hN') (N := ⌈t⌉₊) (by
      have := pow_le_pow_left₀ hN'.le hN2 3
      rw [hc]; linarith)
    (by linarith [mul_le_mul_of_nonneg_left hN1 (sq_nonneg η)])
    (by
      have h1 : G*⌈t⌉₊ ≤ G*(2*t) := mul_le_mul_of_nonneg_left hN2 hG.le
      have h2 : t*(16*G) ≤ t*(t*η^2) := mul_le_mul_of_nonneg_left ht2 ht.le
      have h3 : t^2*η^2 ≤ t^3*η^2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ht1 (by norm_num)) (sq_nonneg η)
      have h4 : 0 < t*G := by positivity
      rw [hc]; linarith)
    (by
      have := mul_le_mul_of_nonneg_left hN1 hq.le
      change _ ≤ q*_
      linarith)
    (ext_integrable h n (by omega))
  rw [le_div_iff₀ ht]
  exact (mul_le_mul_of_nonneg_left hN1 (by positivity)).trans hs

/-- **A uniform lower bound for the oracle risk.** Among all densities in H¹[0,1] with energy at
most Γ that take a value of at least 1+η, no oracle risk is below c n^{-2/3}, from one sample size
on. -/
theorem oracle_lower (Γ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∀ f : ℝ → ℝ, H1Density f → (∫ x in (0:ℝ)..1, deriv f x^2) ≤ Γ →
      (∃ x ∈ Icc (0:ℝ) 1, 1+η ≤ f x) →
      c * (n:ℝ)^(-(2/3):ℝ) ≤ ∫ X, oracleLoss f X ∂sampleLaw f n := by
  obtain ⟨c, hc, N₀, h⟩ := oracle_lower_scaled Γ hη
  refine ⟨c, hc, max N₀ 1, fun n hn f hf hΓ hs => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (le_max_right N₀ 1).trans hn
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_le_iff₀' (by positivity)]
  exact h n ((le_max_left _ _).trans hn) f hf hΓ hs

end OracleCount.Uniform

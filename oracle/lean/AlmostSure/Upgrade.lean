module

public import AlmostSure.GainSample
public import AlmostSure.LocalPrice
import Mathlib.Tactic

/-! # The upgrade theorem (Theorem U)

A bound for a count that holds with a fixed positive probability holds almost surely for all large
n, up to an arbitrarily small error. The block values with and without a price concentrate, and one
sample in the event of the hypothesis determines their level. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ}

/-- The change of the sum of the block values by the price η n^{-1/3}. -/
def gain (f : ℝ → ℝ) (η : ℝ) (A : ℕ → ℕ → Batch → Bins → ℝ) (n J : ℕ) (w : Batch) : ℝ :=
  val (ext f) n 0 noCount (blockNum n) (ends n) J w -
    val (ext f) n (η/(n:ℝ)^(1/3:ℝ)) (A n) (blockNum n) (ends n) J w

theorem sq_third (n : ℕ) : ((n:ℝ)^(1/3:ℝ))^2 = (n:ℝ)^(2/3:ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

/-- An event of positive probability contains a sample. -/
theorem Mostly.exists_mem (h : H1Density f) {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {δ : ℝ}
    (hP : Mostly f δ P) (hδ : δ < 1) : ∀ᶠ n : ℕ in atTop, ∃ X, P n X := by
  filter_upwards [hP] with n ⟨E, h1, h2, h3⟩
  have := sampleLaw_prob h n
  by_contra! hno
  have hE : E = ∅ := eq_empty_iff_forall_notMem.mpr fun X hX => hno X (h3 X hX)
  rw [hE, compl_empty, probReal_univ] at h2
  linarith

/-- The regular event together with the facts that hold for almost every sample. -/
theorem reg_ties (h : H1Density f) : Sure f fun n X =>
    RegSample f n (draw n X) ∧ (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X := by
  refine (Sure.ae_and (reg_sample h) (Eventually.of_forall fun n => ?_))
  have h1 := h.dens.reg n
  rw [h.law_ext] at h1
  filter_upwards [h1] with X hX
  refine ⟨hX.mem, fun i j hij => hX.inj ?_⟩
  change prim (ext f) (X i) = prim (ext f) (X j)
  rw [hij]

/-- **Lemma 11.** -/
theorem block_gain (h : H1Density f) {A : ℕ → ℕ → Batch → Bins → ℝ}
    (hA : ∀ n, ∀ J < blockNum n, IsCount (ends n J) (ends n (J+1)) (A n J)) {s e : ℝ}
    (he : 0 < e) (hyp : Mostly f (1/2) fun n X => ∀ B, Excess f X B e →
      (∀ b ∈ B, Full (draw n X) b.1 b.2) →
      total (A n) (blockNum n) (ends n) (draw n X) B ≤ s * (n:ℝ)^(2/3:ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/48 ∧ Mostly f (3/4) fun n X =>
      ∑ J ∈ Finset.range (blockNum n), gain f η A n J (draw n X) ≤
        η * (s+ε) * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨M, hM, hbud⟩ := budget_tight h (δ := 1/32) (by norm_num)
  obtain ⟨e₁, he₁, hbins⟩ := few_bins_seq h (ε := ε/8) (δ := 1/32) (by positivity) (by norm_num)
  set N := M + 2 + (4*M + 72*(M+1) + 96) with hN
  have hN0 : 0 < N := by positivity
  set C := 4*M + 72*(M+1) + 96 + 48*N with hC
  have hC0 : 0 < C := by positivity
  set η := min (1/48) (min e e₁ / (2*C)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1/48 := min_le_left _ _
  have hηe : 2*C*η ≤ min e e₁ := by
    have : η ≤ min e e₁ / (2*C) := min_le_right _ _
    rwa [le_div_iff₀' (by positivity)] at this
  refine ⟨η, hη0, hη1, ?_⟩
  have hmov := few_edges h (Λ := 2*N + M + 3) (ε := ε/8) (by positivity) (by positivity)
  have hb2 := hbins (fun n => 2 * blockNum n) (by
    have := (blockNum_mul_tendsto (a := -(1/3)) (by norm_num)).const_mul 2
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]; push_cast; ring)
  have hall := hyp.and ((Mostly.of_bad hbud).and ((Sure.mostly (reg_ties h) (δ := 1/32)
    (by norm_num)).and ((hmov.mostly (δ := 1/32) (by norm_num)).and hb2)))
  have hρ := pasteErr_tendsto h.dens
  have hTi := pow_tendsto_zero (a := -(1/3)) (by norm_num)
  have h1 : Tendsto (fun n : ℕ => 2 * (n:ℝ)^(-(1/3):ℝ) +
      pasteErr ((Ioc (0:ℝ) 1).indicator (deriv f)) n) atTop (𝓝 0) := by simpa using (hTi.const_mul 2).add hρ
  have h2 := (blockNum_mul_tendsto (a := -(2/3)) (by norm_num)).const_mul 2
  rw [mul_zero] at h2
  refine hall.transfer (by norm_num) ?_
  filter_upwards [ends_eventually, eventually_gt_atTop 0, hρ.eventually_le_const one_pos,
    h1.eventually_le_const (show 0 < C*η by positivity),
    h1.eventually_le_const (show 0 < η*(ε/4) by positivity),
    h2.eventually_le_const (show 0 < ε/4 by positivity)]
    with n hz hn r1 r2 r3 r4 X ⟨p1, ⟨p2, p3⟩, ⟨p4, p5, p6⟩, p7, p8⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : 0 < (n:ℝ)^(-(1/3):ℝ) := by positivity
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hT0 : 0 < T := by linarith
  have hTv : (n:ℝ)^(-(1/3):ℝ) * T = 1 := by rw [hT, ← Real.rpow_add hn']; norm_num
  have hTT : (n:ℝ)^(-(2/3):ℝ) * T^2 = 1 := by
    rw [hT, sq_third, ← Real.rpow_add hn']; norm_num
  have scale {x : ℝ} (hx : 2 * (n:ℝ)^(-(1/3):ℝ) + pasteErr g n ≤ x) :
      2 + pasteErr g n * T ≤ x * T := by
    have := mul_le_mul_of_nonneg_right hx hT0.le
    rw [add_mul, mul_assoc 2, hTv] at this
    linarith
  have h3 : 2*(blockNum n:ℝ) ≤ ε/4*T^2 := by
    calc 2*(blockNum n:ℝ) = 2*(blockNum n*(n:ℝ)^(-(2/3):ℝ))*T^2 := by
          linear_combination -2*(blockNum n:ℝ)*hTT
      _ ≤ _ := by gcongr
  simp only [← sq_third] at p1 p7 p8
  have h4 := gain_sample h.dens hn hz hv (by positivity) (RegAt.ext hv.le p4) p5 p6 hT1
    (pasteErr_eq g hn) r1 hM hη0 hη1 hN hC hηe (scale r2) (by linarith [scale r3]) h3 p2 p3
    (hA n) (fun B k1 k2 => p1 B ⟨k1, k2.trans (by gcongr; exact min_le_left _ _)⟩) p7
    (fun B k1 k2 => p8 B ⟨k1, k2.trans (by gcongr; exact min_le_right _ _)⟩)
  simp only [gain]
  rwa [Finset.sum_sub_distrib]

/-- **Theorem U.** -/
theorem upgrade (h : H1Density f) {A : ℕ → ℕ → Batch → Bins → ℝ}
    (hA : ∀ n, ∀ J < blockNum n, IsCount (ends n J) (ends n (J+1)) (A n J)) {s e : ℝ}
    (he : 0 < e) (hyp : Mostly f (1/2) fun n X => ∀ B, Excess f X B e →
      (∀ b ∈ B, Full (draw n X) b.1 b.2) →
      total (A n) (blockNum n) (ends n) (draw n X) B ≤ s * (n:ℝ)^(2/3:ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e' : ℝ, 0 < e' ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, ∀ B, Excess f (first n ω) B e' →
      (∀ b ∈ B, Full (draw n (first n ω)) b.1 b.2) →
      total (A n) (blockNum n) (ends n) (draw n (first n ω)) B ≤ (s+ε) * (n:ℝ)^(2/3:ℝ) := by
  obtain ⟨η, hη0, hη1, hgain⟩ := block_gain h hA he hyp (ε := ε/5) (by positivity)
  obtain ⟨C, hC, htail⟩ := price_tail h hη0.le hη1
  -- concentration of the gain
  obtain ⟨c, hc⟩ := concentrate h (Y := gain f η A) (C := C) (by
      filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn J hJ
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      exact (val_measurable h.dens.cont hz (by positivity) hn le_rfl hJ (IsCount.zero _ _)).sub
        (val_measurable h.dens.cont hz (by positivity) hn (by positivity) hJ (hA n J hJ)))
    (htail A hA)
  have hκ : 0 < ε/5*η := by positivity
  -- the level of c_n
  have hcn : ∀ᶠ n : ℕ in atTop, c n ≤ η*(s+2*(ε/5))*(n:ℝ)^(1/3:ℝ) := by
    filter_upwards [Mostly.exists_mem h (hgain.and (Sure.mostly (hc _ hκ) (δ := 1/8)
      (by norm_num))) (by norm_num)] with n ⟨X, h1, h2⟩
    linarith [(abs_le.mp h2).1]
  obtain ⟨ρ, hρ, hblocks⟩ := oracle_blocks h
  refine ⟨ε/5*η, hκ, ?_⟩
  have hsure := Sure.and (reg_sample h) (hc _ hκ)
  filter_upwards [Sure.ae h hsure] with ω hω
  filter_upwards [hω, hcn, hblocks, hρ.eventually_le_const hκ, ends_eventually,
    eventually_gt_atTop 0] with n ⟨h1, h2⟩ h3 h4 h5 hz hn B hB hF
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT0 : 0 < T := by positivity
  have h6 := cut h.dens.cont n hz (by positivity) (t := η/T) (by positivity) (hA n)
    hB.1 hF
  rw [cost_eq h.dens.cont hn _ hB.1, GeneralPilot.histLoss_ext] at h6
  have h7 := (abs_le.mp (h4 _ h1)).2
  have h8 := (abs_le.mp h2).2
  have h9 := hB.2
  have h10 := mul_le_mul_of_nonneg_right h5 hT0.le
  simp only [gain] at h8
  rw [Finset.sum_sub_distrib] at h8
  set S := total (A n) (blockNum n) (ends n) (draw n (first n ω)) B
  have h11 : η/T*S ≤ η*(s+ε)*T := by linarith
  have h12 : S = T/η*(η/T*S) := by field_simp
  rw [h12, ← sq_third]
  calc _ ≤ T/η*(η*(s+ε)*T) := mul_le_mul_of_nonneg_left h11 (by positivity)
    _ = _ := by rw [← hT]; field_simp

end OracleCount.AlmostSure

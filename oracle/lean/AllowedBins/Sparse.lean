module
public import AllowedBins.HotLoss
public import AllowedBins.HotCount
public import AllowedBins.SparseScale
public import Penalised.DKW
import Mathlib.Tactic

/-! Least squares with a constant price fails when the least width is far below log n / n. -/
open Set MeasureTheory Real Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised CutTree SharpRisk GeneralPilot
open scoped Classical

variable {f : ℝ → ℝ}

/-- The effective least width: at least 1/n. -/
def floorAt (w : ℕ → ℝ) (n : ℕ) : ℝ := max (w n) (1/n)

theorem branch_length {η v : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) {t : CutTree} (ht : t.Balanced η)
    {n : ℕ} (hn : 0 < n) (hv : 1/(n:ℝ) ≤ v) (hw : ∀ e ∈ t.bins 0 1, v ≤ e.2-e.1) :
    (t.height:ℝ) ≤ log n/(-log (1-η)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < 1-η := by linarith
  have h2 : 0 < -log (1-η) := neg_pos.2 (log_neg h1 (by linarith))
  have h3 := hv.trans (height_width hη (by linarith) ht zero_lt_one hw)
  rw [sub_zero, mul_one] at h3
  have h4 := log_le_log (by positivity) h3
  rw [log_pow, one_div, log_inv] at h4
  rw [le_div_iff₀ h2]; linarith

/-- The empirical distribution function is within n^(-2/5), except with probability 1/(2n). -/
theorem dkw_event {f g : ℝ → ℝ} (hf : Dens f g) {n : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ log (n:ℝ))
    (hp3 : 4*log n ≤ (n:ℝ)^(1/5:ℝ)) : ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real E ≤ 1/(2*n) ∧ ∀ X, X ∉ E → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
        |massErr f X x y| ≤ (n:ℝ)^(-(2/5):ℝ) := by
  have := hf.prob
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have : NeZero n := ⟨by omega⟩
  set Δ := (n:ℝ)^(-(2/5):ℝ) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  refine ⟨{X | Δ/2 < discrepancy (densLaw f) X}, measurableSet_lt measurable_const
    (measurable_discrepancy _), ?_, fun X hX x y hx hxy hy => ?_⟩
  · refine (dkw (densLaw f) (by positivity)).trans ?_
    have h1 : (n:ℝ)*Δ^2 = (n:ℝ)^(1/5:ℝ) := by
      rw [hΔ, ← rpow_natCast, ← rpow_mul hn'.le]
      nth_rw 1 [← rpow_one (n:ℝ)]
      rw [← rpow_add hn']; norm_num
    have h2 : -2*(n:ℝ)*(Δ/2)^2 ≤ -(2*log n) := by
      calc _ = -((n:ℝ)*Δ^2)/2 := by ring
        _ ≤ _ := by rw [h1]; linarith
    calc 2*exp (-2*(n:ℝ)*(Δ/2)^2) ≤ 2*exp (-(2*log n)) := by gcongr
      _ = 2/(n:ℝ)^2 := by
        rw [exp_neg, show 2*log n = log ((n:ℝ)^2) by rw [log_pow]; norm_num, exp_log (by positivity)]
        rfl
      _ ≤ _ := by
        have h3 : 4 ≤ (n:ℝ) := by
          have h4 := log_le_sub_one_of_pos hn'
          have h5 : (n:ℝ)^(1/5:ℝ) ≤ n := by
            simpa using rpow_le_rpow_of_exponent_le hn1 (show (1/5:ℝ) ≤ 1 by norm_num)
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  · have h1 := sampleMass_sub_le_discrepancy (densLaw f) X hxy
    have h2 : (densLaw f).real (Ico x y) = prim f y - prim f x := by
      have h3 := Penalised.Extreme.centered_eq hf one_pos (fun _ : Fin 1 => (0:ℝ)) hx hxy hy
      have hc : Penalised.Extreme.count (Ico x y) (fun _ : Fin 1 => (0:ℝ)) =
          sampleMass (fun _ : Fin 1 => (0:ℝ)) x y := by
        simp [Penalised.Extreme.count, sampleMass, indicator_apply]
      rw [Penalised.Extreme.centered, Penalised.Extreme.mean, hc, massErr] at h3
      push_cast at h3
      linarith
    have h3 : discrepancy (densLaw f) X ≤ Δ/2 := not_lt.1 hX
    rw [h2] at h1
    exact h1.trans (by linarith)

/-- The orders at the end. -/
theorem last_orders {n δ b S η Lo : ℝ} (hn1 : 1 ≤ n) (hδ1 : δ ≤ 1/8) (hb : 1 ≤ b)
    (hp4 : 128*b^2 ≤ n^δ) (hp5 : 128*b^2*(S+1/η^2) ≤ n^(3/20:ℝ))
    (hloss : (n^(-δ)/2)^2/(16*b^2) ≤ Lo + ((n^(-(1/5):ℝ))^2*S + (1/η*n^(-(1/5):ℝ))^2)) :
    n^(-(3*δ)) ≤ Lo := by
  have hn' : 0 < n := by linarith
  have e1 : (n^(-δ)/2)^2 = n^(-(2*δ))/4 := by
    rw [div_pow, ← rpow_natCast, ← rpow_mul hn'.le]; congr 2 <;> norm_num
    ring
  have e2 : (n^(-(1/5):ℝ))^2*S+(1/η*(n^(-(1/5):ℝ)))^2 = (S+1/η^2)*n^(-(2/5):ℝ) := by
    have : (n^(-(1/5):ℝ))^2 = n^(-(2/5):ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hn'.le]; norm_num
    rw [mul_pow, this]; ring
  have hb0 : 0 < b^2 := by positivity
  have e3 : (S+1/η^2)*n^(-(2/5):ℝ) ≤ n^(-(2*δ))/(128*b^2) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = 128*b^2*(S+1/η^2)*n^(-(2/5):ℝ) := by ring
      _ ≤ n^(3/20:ℝ)*n^(-(2/5):ℝ) := by gcongr
      _ = n^(-(1/4):ℝ) := by rw [← rpow_add hn']; norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have e4 : n^(-(3*δ)) ≤ n^(-(2*δ))/(128*b^2) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ n^(-(3*δ))*n^δ := by gcongr
      _ = _ := by rw [← rpow_add hn']; congr 1; ring
  rw [e1, e2] at hloss
  have e5 : n^(-(2*δ))/4/(16*b^2) = 2*(n^(-(2*δ))/(128*b^2)) := by field_simp; norm_num
  linarith

/-- With probability at least 1 - 1/n, every nearly best fit is bad, for all trees at once. The
trees have bins of width between v and v/η, where v is the larger of w and 1/n. -/
theorem sparse_event (hf : H1Density f) {m : ℝ} (hm : 0 < m) (hfm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    {η β price δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (hβ : 0 ≤ β) (hp : 0 ≤ price) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1/8) {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => n*w n/log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (sampleLaw f n).real E ≤ 1/n ∧ ∀ X, X ∉ E →
        ∀ (cost : Bins → ℝ) (A : Set Bins) (t : CutTree) (B : Bins), t.Balanced η →
          (∀ e ∈ t.bins 0 1, floorAt w n ≤ e.2-e.1 ∧ e.2-e.1 ≤ floorAt w n/η) →
          Offers X β cost A t → NearBest .squares price cost X A B →
          (n:ℝ)^(-(3*δ)) ≤ histLoss f X B := by
  have hf' := hf.dens
  have := hf'.prob
  -- an upper bound for f
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf'.cont.continuousOn (s := Icc 0 1))
  set M := max M₀ 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hfM' : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M := fun x hx =>
    ((le_abs_self _).trans (hM₀ x hx)).trans (le_max_left _ _)
  have hfM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M := fun x hx => (ext_eq hx).symm.trans_le (hfM' x hx)
  have hfm' : ∀ x ∈ Icc (0:ℝ) 1, m ≤ ext f x := fun x hx => by rw [ext_eq hx]; exact hfm x hx
  -- the constants
  set b := M+1 with hb
  set C := price*β*(1+b+price*β/2) with hC
  have hC0 : 0 ≤ C := by have := mul_nonneg hp hβ; positivity
  set κ := -log (1-η) with hκ
  have hκ0 : 0 < κ := neg_pos.2 (log_neg (by linarith) (by linarith))
  set A₀ := √(32*(C/κ+1)/η) with hA₀
  have hA0 : 0 < A₀ := by positivity
  have hA2 : A₀^2*η = 32*(C/κ+1) := by rw [hA₀, sq_sqrt (by positivity)]; field_simp
  set S := slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f))
  obtain ⟨D, hD, hdense⟩ := dense_prob hf' hm.le hfm' hfM'
  -- the expected number of observations in a cell
  set u : ℕ → ℝ := fun n => n*floorAt w n with hu
  have hu1 : ∀ᶠ n : ℕ in atTop, 1 ≤ u n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h := mul_le_mul_of_nonneg_left (le_max_right (w n) (1/(n:ℝ))) hn'.le
    rwa [mul_one_div_cancel hn'.ne'] at h
  have hu2 : Tendsto (fun n : ℕ => u n/log n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1/log (n:ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Pi.inv_def] using log_top.inv_tendsto_atTop
    have h2 := hw.max h1
    rw [max_self] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl : 0 < log (n:ℝ) := log_pos (by exact_mod_cast hn)
    change _ = n*floorAt w n/log n
    rw [max_div_div_right hl.le, floorAt, mul_max_of_nonneg _ _ hn'.le, mul_one_div_cancel hn'.ne']
  have hpow (c : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, c ≤ (n:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [sparse_scales (b := b) hm (by linarith : 0 < M) hA0 hη hδ (by linarith)
      (by linarith) (by linarith : 0 < D) hu1 hu2, hu1, eventually_ge_atTop 1,
    log_top.eventually_ge_atTop 1, hpow (4*(C/η+1)) (show 0 < 27/40 by norm_num),
    hpow (1/η) (show (0:ℝ) < 1/5 by norm_num), pow_log 4 (show (0:ℝ) < 1/5 by norm_num) 1,
    hpow (128*b^2) hδ, hpow (128*b^2*(S+1/η^2)) (show (0:ℝ) < 3/20 by norm_num)] with
    n ⟨hk, hk2, hvη, hJ, hprob⟩ hu1 hn hL hp1 hp2 hp3 hp4 hp5
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by linarith
  have : NeZero n := ⟨hn0.ne'⟩
  set v := floorAt w n with hv
  have hv1 : 1/(n:ℝ) ≤ v := le_max_right _ _
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv1
  have huv : u n/n = v := by change n*floorAt w n/n = v; field_simp; rfl
  have hnv : 1 ≤ n*v := hu1
  set L := log (n:ℝ)
  set k := denseCount A₀ (u n) n with hkdef
  set K := blocks δ n with hKdef
  set J := cells δ (u n) n
  rw [huv] at hvη hJ
  have hK1 : (n:ℝ)^(1-δ) ≤ K := Nat.le_ceil _
  have hK : 0 < K := by
    have : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hK1
    exact_mod_cast this
  obtain ⟨E, hE, hEp, hEd⟩ := hdense n K J k v hn0 hK hk hv0 hJ
  -- the empirical distribution function
  obtain ⟨E', hE', hE'p, herr'⟩ := dkw_event hf' hn hL (by rwa [pow_one] at hp3)
  set Δ := (n:ℝ)^(-(2/5):ℝ) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  refine ⟨E ∪ E', hE.union hE', ?_, fun X hX cost A t B ht hwt hA hB => ?_⟩
  · change (iidLaw (densLaw f) n).real _ ≤ _
    rw [← hf.law_ext]
    refine (measureReal_union_le _ _).trans ?_
    have h2 : (iidLaw (densLaw (ext f)) n).real E ≤ 1/(2*n) := hEp.trans hprob
    have h3 : (1:ℝ)/n = 1/(2*n)+1/(2*n) := by field_simp; norm_num
    rw [h3]
    exact add_le_add h2 hE'p
  rw [mem_union, not_or] at hX
  have hd := hEd X hX.1
  have herr := herr' X hX.2
  set τ := (n:ℝ)^(-(1/5):ℝ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hτi : τ*(n:ℝ)^(1/5:ℝ) = 1 := by rw [hτ, ← rpow_add hn']; norm_num
  have hΔτ : Δ/(η*τ) = 1/η*τ := by
    have : Δ = τ*τ := by rw [hΔ, hτ, ← rpow_add hn']; norm_num
    rw [this]; field_simp
  have hbig : Δ/(η*τ) ≤ 1 := by
    rw [hΔτ]
    calc 1/η*τ ≤ (n:ℝ)^(1/5:ℝ)*τ := mul_le_mul_of_nonneg_right hp2 hτ0.le
      _ = 1 := by rw [mul_comm]; exact hτi
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  have hKn : (n:ℝ)^(1-δ)*(n:ℝ)^δ = n := by rw [← rpow_add hn']; norm_num
  -- a cell is narrower than τ
  have hvτ : v/η ≤ τ := by
    have h1 : (1:ℝ)/(2*K) ≤ 1/(n:ℝ)^(1-δ) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1/(n:ℝ)^(1-δ) ≤ τ := by
      rw [one_div, ← rpow_neg hn'.le]
      exact rpow_le_rpow_of_exponent_le hn1 (by linarith)
    linarith
  have hfree := bins_free hη ht
  have hcount := hot_count hfree (fun e he => ⟨(hwt e he).1, (hwt e he).2.trans_lt hvη⟩) hK hv0 hJ hd
  have hheight : t.height ≤ ⌊L/κ⌋₊ := Nat.le_floor
    (branch_length hη hη1 ht hn0 hv1 fun e he => (hwt e he).1)
  have hfl : (⌊L/κ⌋₊:ℝ) ≤ L/κ := Nat.floor_le (by positivity)
  set G := A₀^2*L*η/32 with hG
  have hGC : 1 ≤ G - C*⌊L/κ⌋₊ := by
    have h1 := mul_le_mul_of_nonneg_left hfl hC0
    have h2 : G = (C/κ+1)*L := by
      rw [hG, show A₀^2*L*η/32 = A₀^2*η*L/32 by ring, hA2]; ring
    have h3 : C*(L/κ) = C/κ*L := by ring
    rw [h2]; linarith
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hksq : A₀^2*(n*v*L) ≤ (k:ℝ)^2 := by
    have h1 : A₀*√(u n*L) ≤ k := Nat.le_ceil _
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, sq_sqrt (show 0 ≤ u n*L by positivity)] at h2
  have hhot : ∀ e ∈ t.bins 0 1, Hot X k e → 2*b ≤ sampleHeight X e.1 e.2 ∧
      8*G ≤ n*((e.2-e.1)*sampleHeight X e.1 e.2^2) := by
    intro e he hh
    obtain ⟨h1, h2⟩ := hwt e he
    have h3 : 0 < e.2-e.1 := hv0.trans_le h1
    unfold Hot at hh
    have h4 : k*η/(2*(n*v)) ≤ sampleHeight X e.1 e.2 := by
      rw [sampleHeight, div_le_div_iff₀ (by positivity) h3]
      rw [le_div_iff₀ hη] at h2
      calc k*η*(e.2-e.1) = k*((e.2-e.1)*η) := by ring
        _ ≤ k*v := mul_le_mul_of_nonneg_left h2 hk0.le
        _ ≤ (2*(n*sampleMass X e.1 e.2))*v := mul_le_mul_of_nonneg_right (by linarith) hv0.le
        _ = _ := by ring
    refine ⟨hk2.trans h4, ?_⟩
    have h5 : n*((e.2-e.1)*sampleHeight X e.1 e.2^2) = (n*sampleMass X e.1 e.2)^2/(n*(e.2-e.1)) := by
      rw [sampleHeight]; field_simp
    rw [h5, le_div_iff₀ (by positivity)]
    have h6 := pow_le_pow_left₀ (by positivity) hh 2
    rw [le_div_iff₀ hη] at h2
    calc 8*G*(n*(e.2-e.1)) = A₀^2*(n*((e.2-e.1)*η)*L)/4 := by rw [hG]; ring
      _ ≤ A₀^2*(n*v*L)/4 := by gcongr
      _ ≤ (k/2)^2 := by linarith
      _ ≤ _ := h6
  set ε := (n:ℝ)^(-δ)/2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have : (n:ℝ)^(-δ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    linarith
  have hloss := hot_loss hf hfM hn0 hη (by linarith) hτ0 hτ1 hv0 hnv hΔ0.le herr (b := b)
    (by linarith) (by linarith) ht (fun e he => ⟨(hwt e he).1, (hwt e he).2.trans hvτ⟩) hhot
    hheight hβ hp hA hB hC hε0.le hε1 (by
      have h1 : (n:ℝ)*ε = (n:ℝ)^(1-δ)/2 := by
        rw [hε, mul_div_assoc']; congr 1
        nth_rw 1 [← rpow_one (n:ℝ)]
        rw [← rpow_add hn']; congr 1
      have h2 : C/(η*τ) = C/η*(n:ℝ)^(1/5:ℝ) := by
        rw [← div_div, div_eq_iff hτ0.ne', mul_assoc, mul_comm _ τ, hτi, mul_one]
      have h3 : (C/η+1)*(n:ℝ)^(1/5:ℝ) ≤ (n:ℝ)^(1-δ)/4 := by
        have h4 : (n:ℝ)^(27/40:ℝ)*(n:ℝ)^(1/5:ℝ) ≤ (n:ℝ)^(1-δ) := by
          rw [← rpow_add hn']
          exact rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have h5 := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ (n:ℝ)^(1/5:ℝ) by positivity)
        linarith
      have h6 : 1 ≤ (n:ℝ)^(1/5:ℝ) := one_le_rpow hn1 (by norm_num)
      have h7 : (K:ℝ) ≤ ((t.bins 0 1).filter (Hot X k)).card := by exact_mod_cast hcount
      have h8 := mul_le_mul h7 hGC zero_le_one (Nat.cast_nonneg _)
      rw [h1, h2]
      have h9 : 0 ≤ (n:ℝ)^(1-δ) := by positivity
      linarith)
  -- compare the orders
  rw [hΔτ] at hloss
  exact last_orders hn1 hδ1 (by linarith) hp4 hp5 hloss

end OracleCount.AllowedBins

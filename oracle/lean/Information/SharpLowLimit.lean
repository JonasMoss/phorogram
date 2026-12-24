module

public import Information.SharpLowRisk
import Mathlib.Tactic

@[expose] public section

/-! # The limit over blocks

A pointwise bound for shrinking blocks integrates to a bound for equal blocks (`block_floor`), and
`tilt_limit` turns it into a bound for the profile at a fixed tilt. -/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk

variable {f γ : ℝ → ℝ} {θ K ℓ : ℝ}

/-- Scaled length between ℓ and 2ℓ. -/
def Sz (ℓ : ℝ) (n : ℕ) (l r : ℝ) : Prop := ℓ ≤ widthScale n*(r-l) ∧ widthScale n*(r-l) ≤ 2*ℓ

open Classical in
/-- Best cost of a block below the cutoff M. Intervals of the wrong length get the cutoff. -/
def cst (f : ℝ → ℝ) (θ K ℓ : ℝ) (n : ℕ) (M l r : ℝ) : ℝ :=
  if Sz ℓ n l r then sSup {v | 0 ≤ v ∧ v ≤ M ∧ Good f θ K n l r v} else M

theorem part_len {P : Bins} (hP : PartitionOn (fun _ => True) P) : ∑ e ∈ P, (e.2-e.1) = (1:ℝ) := by
  simpa [intervalIntegral.integral_const] using
    (hP.integrate (fun i : Fin 0 => (0:ℝ)) (fun _ _ => (1 : ℝ)) (fun _ => continuous_const)).2.symm

theorem block_floor (hf : H1Density f) (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (hγ : IntervalIntegrable γ volume 0 1) (hγ0 : ∀ x, 0 ≤ γ x)
    (hc : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ l r : ℝ, 0 ≤ l → l ≤ x → x < r → r ≤ 1 → Sz ℓ n l r → 0 ≤ γ x - ε →
        Good f θ K n l r (γ x - ε)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Bins, PartitionOn (fun _ => True) P →
      (∀ e ∈ P, Sz ℓ n e.1 e.2) → ∃ v : ℝ × ℝ → ℝ, (∀ e ∈ P, Good f θ K n e.1 e.2 (v e)) ∧
        (∫ x in (0:ℝ)..1, γ x) - ε ≤ ∑ e ∈ P, (e.2-e.1)*v e := by
  classical
  have ne (n M l r) (hM : (0:ℝ) ≤ M) : (0:ℝ) ∈ {v | 0 ≤ v ∧ v ≤ M ∧ Good f θ K n l r v} :=
    ⟨le_rfl,hM,good_zero hf hθ hK n l r⟩
  have bd (n M l r) : BddAbove {v : ℝ | 0 ≤ v ∧ v ≤ M ∧ Good f θ K n l r v} := ⟨M,fun v h => h.2.1⟩
  obtain ⟨M,hM,h⟩ := floor_of_cells (c := cst f θ K ℓ) hγ (ae_of_all _ hγ0)
    (fun n M l r hM _ => by
      unfold cst; split_ifs
      · exact le_csSup (bd n M l r) (ne n M l r hM)
      · exact hM)
    (fun n M N l r hM hMN _ _ _ => by
      unfold cst; split_ifs
      · exact csSup_le_csSup (bd n N l r) ⟨0,ne n M l r hM⟩ fun v h => ⟨h.1,h.2.1.trans hMN,h.2.2⟩
      · exact hMN)
    (by
      filter_upwards [hc] with x hx ε he
      refine ⟨γ x+1, by linarith [hγ0 x], ?_⟩
      filter_upwards [hx ε he] with n hn l r h1 h2 h3 h4
      unfold cst; split_ifs with hs
      · by_cases h0 : 0 ≤ γ x - ε
        · exact le_csSup (bd n _ l r) ⟨h0,by linarith,hn l r h1 h2 h3 h4 hs h0⟩
        · exact (not_le.mp h0).le.trans (le_csSup (bd n _ l r) (ne n _ l r (by linarith [hγ0 x])))
      · linarith) (ε/2) (half_pos hε)
  filter_upwards [h] with n hn P hP hsz
  have sel (e) (he : e ∈ P) : ∃ v, Good f θ K n e.1 e.2 v ∧ cst f θ K ℓ n M e.1 e.2 - ε/2 ≤ v := by
    obtain ⟨v,hv,h1⟩ := exists_lt_of_lt_csSup ⟨0,ne n M e.1 e.2 hM.le⟩
      (sub_lt_self (sSup {v | 0 ≤ v ∧ v ≤ M ∧ Good f θ K n e.1 e.2 v}) (half_pos hε))
    refine ⟨v,hv.2.2,?_⟩
    unfold cst; rw [ite_eq_left (hsz e he)]; exact h1.le
  choose! v hv1 hv2 using sel
  refine ⟨v,hv1,?_⟩
  have h1 : ∑ e ∈ P, (e.2-e.1)*(cst f θ K ℓ n M e.1 e.2 - ε/2) ≤ ∑ e ∈ P, (e.2-e.1)*v e :=
    Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hv2 e he)
      (sub_nonneg.mpr (hP.proper e he).2.1.le)
  simp only [mul_sub] at h1
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, part_len hP] at h1
  linarith [hn P hP]

/-- Equal blocks. -/
def eqP (N : ℕ) : Bins := (Finset.range N).image fun i : ℕ => ((i:ℝ)/N, ((i:ℝ)+1)/N)

theorem eqP_part {N : ℕ} (hN : 0 < N) : PartitionOn (fun _ => True) (eqP N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have h1 : (i:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
    refine ⟨by positivity, ?_, (div_le_one hN').mpr h1⟩
    exact div_lt_div_of_pos_right (by linarith) hN'
  · intro e he g hg
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hg
    rcases lt_trichotomy i j with h | h | h
    · right; left
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) hN'.le
    · left; rw [h]
    · right; right
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) hN'.le
  · intro t ht
    have h0 : 0 ≤ t*N := mul_nonneg ht.1 hN'.le
    refine ⟨_,Finset.mem_image.mpr ⟨⌊t*N⌋₊,Finset.mem_range.mpr ?_,rfl⟩,?_,?_⟩
    · exact (Nat.floor_lt h0).mpr (mul_lt_of_lt_one_left hN' ht.2)
    · exact (div_le_iff₀ hN').mpr (Nat.floor_le h0)
    · exact (lt_div_iff₀ hN').mpr (Nat.lt_floor_add_one _)

theorem eqP_size (hℓ : 0 < ℓ) {n : ℕ} (hm : ℓ ≤ widthScale n) :
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ widthScale n/ℓ ∧ ∀ e ∈ eqP N, Sz ℓ n e.1 e.2 := by
  set m := widthScale n
  have hy : 1 ≤ m/ℓ := (one_le_div hℓ).mpr hm
  have hN : 0 < ⌊m/ℓ⌋₊ := Nat.floor_pos.mpr hy
  have h1 : (⌊m/ℓ⌋₊:ℝ) ≤ m/ℓ := Nat.floor_le (by linarith)
  have h2 := Nat.lt_floor_add_one (m/ℓ)
  have h3 : (1:ℝ) ≤ ⌊m/ℓ⌋₊ := by exact_mod_cast hN
  refine ⟨⌊m/ℓ⌋₊,hN,h1,fun e he => ?_⟩
  set N := ⌊m/ℓ⌋₊
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp he
  have hN' : (0:ℝ) < N := by linarith
  have e1 : ((i:ℝ)+1)/N - (i:ℝ)/N = 1/N := by ring
  unfold Sz
  simp only [e1, mul_one_div]
  constructor
  · rw [le_div_iff₀ hN']; rw [le_div_iff₀ hℓ] at h1; linarith
  · rw [div_le_iff₀ hN']
    have h4 : m/ℓ ≤ 2*N := by linarith
    rw [div_le_iff₀ hℓ] at h4; linarith

/-- The bound at a fixed tilt. -/
theorem tilt_limit (hf : H1Density f) {F : ℝ} (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hθ : 0 < θ)
    (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (hγ : IntervalIntegrable γ volume 0 1) (hγ0 : ∀ x, 0 ≤ γ x)
    (hc : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ l r : ℝ, 0 ≤ l → l ≤ x → x < r → r ≤ 1 → Sz ℓ n l r → 0 ≤ γ x - ε →
        Good f θ K n l r (γ x - ε)) {s L : ℝ} (hL : L ∈ attainable (fits f) s) :
    (∫ x in (0:ℝ)..1, γ x) - s/θ ≤ L := by
  obtain ⟨C,hC,h⟩ := fits_blocks hf
  have hF0 : 0 ≤ F := (hf.nonneg 0 (by simp)).trans (hF 0 (by simp))
  set I := ∫ x in (0:ℝ)..1, γ x
  have key (ε : ℝ) (he : 0 < ε) : I - ε - (s+ε)/θ ≤ L+ε := by
    let τ (n : ℕ) : ℝ := F*(2*ℓ)/widthScale n
    have hτ0 : Tendsto τ atTop (𝓝 0) := scale_top.const_div_atTop _
    have hsq : Tendsto (fun n : ℕ => √(2*(τ n+1/n)*K^2)) atTop (𝓝 0) := by
      have := (((hτ0.add tendsto_one_div_atTop_nhds_zero_nat).const_mul 2).mul_const (K^2)).sqrt
      simpa using this
    have hlim : Tendsto (fun n : ℕ => L+ε + (s+ε)/θ + (1/θ)*(Real.log (C*√n)/widthScale n) +
        (1/ℓ)*√(2*(τ n+1/n)*K^2)) atTop (𝓝 (L+ε+(s+ε)/θ + (1/θ)*0 + (1/ℓ)*0)) :=
      ((tendsto_const_nhds.add ((log_scale hC).const_mul _))).add (hsq.const_mul _)
    have hle := ge_of_tendsto hlim (b := I - ε) (by
      filter_upwards [block_floor hf hθ.le hK hγ hγ0 hc he, hL ε he, eventually_ge_atTop 4,
        scale_top.eventually_ge_atTop ℓ, hτ0.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
        with n h1 h2 hn h3 h4
      have hm : 0 < widthScale n := hℓ.trans_le h3
      obtain ⟨N,hN,hNm,hsz⟩ := eqP_size hℓ h3
      have hP := eqP_part hN
      obtain ⟨v,hv,hvI⟩ := h1 _ hP hsz
      have hmass (e) (he' : e ∈ eqP N) : (densLaw f).real (Ico e.1 e.2) ≤ τ n := by
        obtain ⟨a1,a2,a3⟩ := hP.proper e he'
        rw [dens_mass hf a1 a2.le a3, ext_mass hf a1 a2 a3]
        have b1 := intervalIntegral.integral_mono_on a2.le (μ := volume)
          (((h1_cont hf).mono (Icc_subset_Icc a1 a3)).intervalIntegrable_of_Icc a2.le)
          (intervalIntegrable_const (c := F)) fun x hx => hF x ⟨a1.trans hx.1,hx.2.trans a3⟩
        simp only [intervalIntegral.integral_const, smul_eq_mul] at b1
        refine b1.trans ?_
        unfold τ
        rw [le_div_iff₀ hm]
        calc _ = F*(widthScale n*(e.2-e.1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hsz e he').2 hF0
      have h5 := h n hn θ K _ _ (τ n) hθ hK _ hP hmass h4 v hv h2
      have hcard : ((eqP N).card:ℝ) ≤ widthScale n/ℓ := by
        refine le_trans ?_ hNm
        have : (eqP N).card ≤ N := Finset.card_image_le.trans (by simp)
        exact_mod_cast this
      have h6 : θ*(eqP N).card*√(2*(τ n+1/n)*K^2) ≤ θ*(widthScale n/ℓ)*√(2*(τ n+1/n)*K^2) := by gcongr
      have h7 := mul_le_mul_of_nonneg_left hvI (mul_pos hθ hm).le
      have h8 : I - ε ≤ (θ*widthScale n*(L+ε) + widthScale n*(s+ε) + Real.log (C*√n) +
          θ*(widthScale n/ℓ)*√(2*(τ n+1/n)*K^2))/(θ*widthScale n) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      refine h8.trans_eq ?_
      field_simp)
    linarith
  have hc : Tendsto (fun ε : ℝ => L+ε - (I - ε - (s+ε)/θ)) (𝓝[>] 0) (𝓝 (L+0 - (I - 0 - (s+0)/θ))) :=
    ((by fun_prop : Continuous fun ε : ℝ => L+ε - (I - ε - (s+ε)/θ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun ε he => sub_nonneg.mpr (key ε he))
  simp only [add_zero, sub_zero] at this
  linarith

end OracleCount.Information

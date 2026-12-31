module

public import SmallConstant.Noise
public import SharpRisk.Main
import Mathlib.Tactic

/-! # A lower bound for the kinks

`kinkLim_ge`: β ≥ 2 C^(3/2)/(3π). The slope of a partition is a step function of the path. Its
earnings are the noise, so `gain_le` bounds the noise by the kinks. The noise is near 2C/3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.SmallConstant
open SharpRisk SharpCount.Mesh PhiFinite

variable {δ : ℝ} {m : ℕ}

/-- The slope as a sequence that starts at zero. -/
def slopes (δ : ℝ) (W : ℕ → ℝ) (P : Finset ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => Slp δ W P k

/-- One path. The jumps at the two ends are charged to the noise. -/
theorem gain_slopes (hδ : 0 < δ) {q l η : ℝ} (hl : 0 < l) (hη : 0 < η) (g : ℕ → ℝ)
    {P : Finset ℕ} (h : Part P m) (hm : 0 < m) :
    (1 - q - 2*l*η) * noise δ (path δ g) P m - l * kinkSum δ g P (fun _ _ _ => True) -
        l/(2*η*δ) ≤ gain δ q l g (slopes δ (path δ g) P) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  set S := Slp δ (path δ g) P
  have e0 (k : ℕ) : path δ g (k+1) - path δ g k = √δ * g k := by
    rw [path_sub δ g k.le_succ]; simp
  have e1 : ∑ k ∈ Finset.range (n+1), slopes δ (path δ g) P (k+1) * (√δ * g k) =
      noise δ (path δ g) P (n+1) := by
    have := slope_average hδ (path δ g) (path δ g) h.1 h.2.1 (Nat.zero_le _)
    rw [Finset.range_eq_Ico, noise]
    simp only [e0] at this
    rw [show (∑ k ∈ Finset.Ico 0 (n+1), slopes δ (path δ g) P (k+1) * (√δ * g k)) = _ from
      this.symm]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ k ∈ Finset.range (n+1), δ * slopes δ (path δ g) P (k+1)^2 =
      noise δ (path δ g) P (n+1) := by rw [Finset.range_eq_Ico]; rfl
  have e3 : ∑ k ∈ Finset.range (n+1), |slopes δ (path δ g) P (k+1) - slopes δ (path δ g) P k| =
      kinkSum δ g P (fun _ _ _ => True) + |S 0| := by
    rw [Finset.sum_range_succ', kink_jumps hδ g h, Nat.add_sub_cancel]
    simp [slopes, S]
  have e4 : slopes δ (path δ g) P (n+1) = S n := rfl
  have b (k : ℕ) (hk : k ≤ n) : |S k| ≤ η * noise δ (path δ g) P (n+1) + 1/(4*η*δ) := by
    have h1 : δ * S k^2 ≤ noise δ (path δ g) P (n+1) :=
      Finset.single_le_sum (f := fun x => δ * S x^2) (fun _ _ => by positivity)
        (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
    have h2 : |S k| ≤ η * (δ * S k^2) + 1/(4*η*δ) := by
      rw [← sq_abs (S k), ← sub_nonneg]
      have : η * (δ * |S k|^2) + 1/(4*η*δ) - |S k| = (2*η*δ*|S k| - 1)^2/(4*η*δ) := by
        field_simp; ring
      rw [this]; positivity
    exact h2.trans (by gcongr)
  rw [gain, e1, e2, e3, e4]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (b 0 (Nat.zero_le _)) (b n le_rfl)) hl.le
  have h4 : l/(2*η*δ) = l*(1/(4*η*δ) + 1/(4*η*δ)) := by field_simp; norm_num
  rw [h4]
  linarith

/-- The mean noise against the mean kinks, for any partition that depends on the path. -/
theorem noise_kinks (hδ : 0 < δ) {q l η : ℝ} (hq : 0 < q) (hl : 0 < l) (hη : 0 < η) (hm : 0 < m)
    {π : (ℕ → ℝ) → Finset ℕ} (hP : ∀ g, Part (π g) m) (hM : ∀ P, MeasurableSet {g | π g = P})
    (hi : Integrable (fun g => tot (cst δ (path δ g)) (π g) 0 m) gaussLaw)
    (hk : Integrable (fun g => kinkSum δ g (π g) (fun _ _ _ => True)) gaussLaw) :
    (1 - q - 2*l*η) * ∫ g, noise δ (path δ g) (π g) m ∂gaussLaw ≤
      l * ∫ g, kinkSum δ g (π g) (fun _ _ _ => True) ∂gaussLaw + l/(2*η*δ) +
        m*δ * (Real.pi^2/(96*q*l^2)) := by
  have iN := (noise_int hδ hM hi).const_mul (1 - q - 2*l*η)
  have iK := hk.const_mul l
  have iA := (iN.sub iK).sub (integrable_const (l/(2*η*δ)))
  have h1 := (ofReal_int_le iA).trans ((lintegral_mono fun g => ENNReal.ofReal_le_ofReal
    (gain_slopes hδ (q := q) hl hη g (hP g) hm)).trans
      (gain_le hδ hq hl m (fun g => slopes δ (path δ g) (π g)) fun _ => rfl))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 := integral_sub (iN.sub iK) (integrable_const (l/(2*η*δ)))
  have h3 := integral_sub iN iK
  simp only [Pi.sub_apply, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul] at h1 h2 h3
  rw [h2, h3] at h1
  linarith

/-- **The noise share against β**, for all charges q and l. -/
theorem kinkLim_noise {q l : ℝ} (hq : 0 < q) (hq1 : q < 1) (hl : 0 < l) :
    (1-q) * (2*sharpC/3) ≤ l * kinkLim + Real.pi^2/(96*q*l^2) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC := sharpC_nonneg
  -- the parameters
  obtain ⟨ε', hε'⟩ : ∃ a, a = min 1 (ε/(4*(l+2))) := ⟨_, rfl⟩
  have a0 : 0 < ε' := hε' ▸ lt_min one_pos (by positivity)
  have a2 : (l+2)*ε' ≤ ε/4 := by
    have := hε' ▸ min_le_right 1 (ε/(4*(l+2)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨η, hη⟩ : ∃ a, a = min ((1-q)/(4*l)) (ε/(8*l*(sharpC+1))) := ⟨_, rfl⟩
  have b0 : 0 < η := hη ▸ lt_min (div_pos (by linarith) (by positivity)) (by positivity)
  have b1 : 2*l*η ≤ (1-q)/2 := by
    have := hη ▸ min_le_left ((1-q)/(4*l)) (ε/(8*l*(sharpC+1)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have b2 : 2*l*η*(sharpC+1) ≤ ε/4 := by
    have := hη ▸ min_le_right ((1-q)/(4*l)) (ε/(8*l*(sharpC+1)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨x, hx, N⟩ := noise_ge a0
  obtain ⟨e, he, he1, K⟩ := kinkLim_near ε' a0
  obtain ⟨δ₁, hδ₁, K⟩ := K e he le_rfl
  obtain ⟨δ₂, hδ₂, D⟩ := chain_mean e x he he1 hx
  obtain ⟨δ, hδ⟩ : ∃ a, a = min δ₁ δ₂ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ lt_min hδ₁ hδ₂
  obtain ⟨L₁, K⟩ := K δ d0 (hδ ▸ min_le_left _ _)
  obtain ⟨L₂, D⟩ := D δ d0 (hδ ▸ min_le_right _ _)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max L₁ L₂) (l/(2*η*δ)/(ε/4))/δ)
  rw [div_lt_iff₀ d0] at hk
  obtain ⟨m, hm⟩ : ∃ m, m = 2*(k+1) := ⟨_, rfl⟩
  have m0 : 0 < m := by omega
  have hm' : (k:ℝ)*δ ≤ δ*m := by
    have : (k:ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left this d0.le
  have T0 : 0 < δ*m := mul_pos d0 (Nat.cast_pos.2 m0)
  have hL := hk.le.trans hm'
  have l1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l3 := (le_max_right _ _).trans hL
  rw [div_le_iff₀ (by positivity)] at l3
  have hE : Even m := ⟨k+1, by omega⟩
  have hS : ∀ k ∈ (∅ : Set ℕ), Odd k := fun k hk => absurd hk (Set.notMem_empty k)
  -- the chain
  have hδe : ((1:ℕ):ℝ)*δ = δ := by rw [Nat.cast_one, one_mul]
  obtain ⟨i1, c1⟩ := fine_cost (S := ∅) d0 he one_pos m0
  rw [hδe, one_mul] at c1
  rw [one_mul] at i1
  have part (g : ℕ → ℝ) : Part (fine δ e 1 ∅ m g) m := by
    have := spread_part one_pos (chain_part ((1:ℕ)*δ) e ∅ m0 (groupSum 1 g))
    rwa [one_mul] at this
  have c2 := c1.trans (D m ∅ hE l2 hS)
  have n1 := N d0 m0 part (fine_eq_measurable δ e 1 ∅ m) i1 c2
  have i5 := fine_kink (M := m) d0 he he1 one_pos hS
  have k1 := K m ∅ hE l1 hS
  have k2 : beta δ e ∅ m =
      (∫ g, kinkSum δ g (fine δ e 1 ∅ m g) (fun _ _ _ => True) ∂gaussLaw) / (δ*m) := by
    have := beta_group d0 one_pos e ∅ m
    rw [hδe, one_mul] at this
    simp only [fine, hδe]
    exact this
  have key := noise_kinks d0 hq hl b0 m0 part (fine_eq_measurable δ e 1 ∅ m) i1 i5
  rw [k2] at k1
  have k3 := (abs_le.1 k1).2
  rw [sub_le_iff_le_add, div_le_iff₀ T0] at k3
  have r0 : 0 ≤ 1 - q - 2*l*η := by linarith
  have n2 := mul_le_mul_of_nonneg_left n1 r0
  have k4 := mul_le_mul_of_nonneg_left k3 hl.le
  refine le_of_mul_le_mul_right ?_ T0
  have s1 : (1-q)*(2*sharpC/3) - ε/2 ≤ (1 - q - 2*l*η) * (2*sharpC/3 - ε') := by
    have t1 : 2*l*η*(2*sharpC/3) ≤ 2*l*η*(sharpC+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have t2 : (1 - q - 2*l*η)*ε' ≤ 1*ε' := mul_le_mul_of_nonneg_right (by nlinarith) a0.le
    have t3 : 0 ≤ l*ε' := by positivity
    linarith
  have s2 := mul_le_mul_of_nonneg_right s1 T0.le
  have s3 : l*((ε' + kinkLim)*(δ*m)) ≤ (l*kinkLim + ε/4)*(δ*m) := by
    have : l*ε' ≤ ε/4 := by linarith
    have := mul_le_mul_of_nonneg_right this T0.le
    linarith
  linarith

/-- **The lower bound for β.** -/
theorem kinkLim_ge : 2/(3*Real.pi) * sharpC^(3/2:ℝ) ≤ kinkLim := by
  have hC : 0 < sharpC := sharpC_pos
  have hπ := Real.pi_pos
  have hr : 0 < √sharpC := Real.sqrt_pos.2 hC
  have hs : √sharpC^2 = sharpC := Real.sq_sqrt hC.le
  have h1 := kinkLim_noise (q := 1/4) (l := Real.pi/(2*√sharpC)) (by norm_num) (by norm_num)
    (by positivity)
  have h2 : sharpC^(3/2:ℝ) = sharpC*√sharpC := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hC, Real.rpow_one, Real.sqrt_eq_rpow]
  have h3 : Real.pi^2/(96*(1/4)*(Real.pi/(2*√sharpC))^2) = sharpC/6 := by
    rw [div_pow, mul_pow, hs]; field_simp; norm_num
  rw [h3] at h1
  have h4 : sharpC/3 ≤ Real.pi/(2*√sharpC) * kinkLim := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*√sharpC/Real.pi by positivity)
  have h6 : 2*√sharpC/Real.pi * (Real.pi/(2*√sharpC) * kinkLim) = kinkLim := by field_simp
  rw [h6] at h5
  rw [h2]
  refine le_trans (le_of_eq ?_) h5
  field_simp

end OracleCount.SmallConstant

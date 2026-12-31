module
public import WidthPower.InsertMany
public import Penalised.BoundaryLimit
public import Penalised.BoundaryCap
import SharpRisk.MassVar
import Mathlib.Tactic

/-! Bookkeeping for outer probabilities, and the random events used at the critical width. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w : ℕ → ℝ} {c η η' ε κ H k Y : ℝ}

/-- In large samples P fails with outer probability at most η. -/
def Ev (f : ℝ → ℝ) (η : ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real {X | ¬P n X} ≤ η

def Whp (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop := ∀ η : ℝ, 0 < η → Ev f η P

theorem law_prob (hf : H1Density f) (n : ℕ) : IsProbabilityMeasure (iidLaw (densLaw f) n) := by
  have := hf.prob; unfold iidLaw; infer_instance

variable {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop}

theorem Ev.mono (hf : H1Density f) (h : Ev f η P) (hq : ∀ᶠ n in atTop, ∀ X, P n X → Q n X) :
    Ev f η Q := by
  filter_upwards [h,hq] with n h1 h2
  have := law_prob hf n
  refine le_trans (measureReal_mono (s₂ := {X | ¬P n X}) ?_) h1
  exact fun X (hX : ¬Q n X) hP => hX (h2 X hP)

theorem Ev.and (hf : H1Density f) (h : Ev f η P) (h' : Ev f η' Q) :
    Ev f (η+η') (fun n X => P n X ∧ Q n X) := by
  filter_upwards [h,h'] with n h1 h2
  have := law_prob hf n
  refine (measureReal_mono (s₂ := {X | ¬P n X} ∪ {X | ¬Q n X}) fun X hX => ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h1 h2))
  by_cases hP : P n X
  · exact .inr fun hQ => hX ⟨hP,hQ⟩
  · exact .inl hP

theorem Whp.mono (hf : H1Density f) (h : Whp f P) (hq : ∀ᶠ n in atTop, ∀ X, P n X → Q n X) :
    Whp f Q := fun η hη => (h η hη).mono hf hq

theorem Whp.and (hf : H1Density f) (h : Whp f P) (h' : Whp f Q) :
    Whp f (fun n X => P n X ∧ Q n X) := fun η hη => by
  have := (h (η/2) (by positivity)).and hf (h' (η/2) (by positivity))
  rwa [add_halves] at this

theorem Ev.and_whp (hf : H1Density f) (hη : 0 < η) (h : Ev f (η/2) P) (h' : Whp f Q) :
    Ev f η (fun n X => P n X ∧ Q n X) := by
  have := h.and hf (h' (η/2) (by positivity))
  rwa [add_halves] at this

theorem whp_forall (hf : H1Density f) {ι : Type*} (S : Finset ι)
    {R : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : ∀ i ∈ S, Whp f (R i)) :
    Whp f (fun n X => ∀ i ∈ S, R i n X) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro η hη
    refine Eventually.of_forall fun n => ?_
    simp; exact hη.le
  | insert i S hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).and hf
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono hf (Eventually.of_forall fun n X hX j hj => ?_)
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hX.1
    · exact hX.2 j hj

/-! ### The events -/

theorem rate_two (hc : 0 < c) (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*w n^2) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  apply (ht.atTop_mul_pos (pow_pos hc 2) (hw.pow 2)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_pow,← mul_assoc,← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn']
  norm_num

theorem whp_flat (hf : H1Density f) (hc : 0 < c) (hε : 0 < ε)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Whp f (fun n X => Flat f X (w n) ε) := by
  intro η hη
  have hv : Tendsto (fun n : ℕ => 2 * Real.exp (-2 * (n:ℝ) * (ε/2*w n)^2)) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((rate_two hc hw).const_mul_atTop (by positivity : (0:ℝ) < 2*(ε/2)^2)))).const_mul (2:ℝ)
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    simp only [Function.comp_def]
    congr 2; ring
  filter_upwards [hv.eventually_lt_const hη,width_window hc zero_lt_one hw] with n he hn
  have hw0 := hn.2.1
  have : NeZero n := ⟨by have := hn.1; omega⟩
  have := hf.prob
  have := law_prob hf n
  refine le_trans (measureReal_mono ?_)
    ((dkw_intervals (n := n) (densLaw f) (by positivity : 0 ≤ ε/2*w n)).trans he.le)
  intro X hX
  change ¬ Flat f X (w n) ε at hX
  unfold Flat at hX
  push Not at hX
  obtain ⟨l,r,hl,hr,hwidth,hh⟩ := hX
  have hlr : l < r := by linarith
  refine ⟨l,r,hlr.le,?_⟩
  rw [← hf.law_ext,SharpRisk.densLaw_Ico hf.dens hl hlr.le hr,prim_sub hf.dens.cont]
  have h0 := sub_pos.mpr hlr
  have e : sampleHeight X l r-(∫ t in l..r, ext f t)/(r-l) =
      (sampleMass X l r-∫ t in l..r, ext f t)/(r-l) := by unfold sampleHeight; ring
  rw [e,abs_div,abs_of_pos h0,lt_div_iff₀ h0] at hh
  nlinarith

/-- Noise on a set of windows with small density and small total length. -/
theorem noise_tail (hf : H1Density f) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ H k Y : ℝ, 0 ≤ H → 0 ≤ k → 0 < Y → ∀ T : Set ℕ,
      (∀ i ∈ T, ∀ x ∈ Icc (lo (w n) i) (hi (w n) i), ext f x ≤ H) → Few (w n) T k →
      (iidLaw (densLaw f) n).real
        {X | ¬∃ y, NoiseBound f (w n) T X y ∧ (n:ℝ)^(2/3:ℝ)*y ≤ Y} ≤ K*(H*k)/Y := by
  obtain ⟨K,hK,h⟩ := noise_env
  refine ⟨K*(2/c),by positivity,?_⟩
  filter_upwards [width_window hc zero_lt_one hw] with n hn H k Y hH hk hY T hT hfew
  obtain ⟨hn2,hw0,-,-,-,hr⟩ := hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have := law_prob hf n
  obtain ⟨V,hV0,hVi,hVm,hVb⟩ := h hf hw0 hn0 hH hk T hT hfew
  let r := (n:ℝ)^(2/3:ℝ)
  have hr0 : 0 < r := by unfold r; positivity
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw (densLaw f) n)
    (ae_of_all _ fun X => hV0 X) hVi (Y/r)
  have hsub : (iidLaw (densLaw f) n).real {X | ¬∃ y, NoiseBound f (w n) T X y ∧ r*y ≤ Y} ≤
      (iidLaw (densLaw f) n).real {X | Y/r ≤ V X} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hVb] with X hX hbad
    by_contra hlt
    exact hbad ⟨V X,hX,by rw [← le_div_iff₀' hr0]; exact (not_le.mp hlt).le⟩
  refine hsub.trans ?_
  have h2 : (iidLaw (densLaw f) n).real {X | Y/r ≤ V X} ≤ (K*(H*k)/(n*w n))/(Y/r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine h2.trans ?_
  have e : (K*(H*k)/(n*w n))/(Y/r) = r/(n*w n)*(K*(H*k)/Y) := by field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring)

theorem boundary_energy_small (hf : H1Density f) (z : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, 0 < w → w ≤ z → z ≤ 1-w → w ≤ δ → boundaryEnergy f w z ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := boundary_small hf hε
  refine ⟨δ,hδ,fun w hw h1 h2 h3 => ?_⟩
  have := h w hw {z} ⟨fun y hy => by rw [Finset.mem_singleton.mp hy]; exact ⟨h1,h2⟩,
    fun y hy t ht hne => absurd ((Finset.mem_singleton.mp hy).trans
      (Finset.mem_singleton.mp ht).symm) hne⟩ (by simpa using h3)
  simpa [boundaryEnergy] using this

/-- Close to a fixed interior point all admissible heights agree with the density, up to an
error whose cost is o(1/w). -/
theorem whp_local (hf : H1Density f) (hc : 0 < c) (hκ : 0 < κ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Whp f (fun n X => ∃ L, LocalHeights X (w n) z (ext f z) L ∧ n*w n*L^2 ≤ κ/w n) := by
  intro η hη
  obtain ⟨K,hK,hU⟩ := boundary_random hf
  have hcub : ∀ᶠ n : ℕ in atTop, n*w n^3 ≤ (2*c)^3 := by
    filter_upwards [hw.eventually_lt_const (show c < 2*c by linarith),width_window hc zero_lt_one hw]
      with n h1 h2
    have hn' : (0:ℝ) < n := by exact_mod_cast (by have := h2.1; omega : 0 < n)
    have e : (n:ℝ)*w n^3 = ((n:ℝ)^(1/3:ℝ)*w n)^3 := by
      rw [mul_pow,← Real.rpow_mul_natCast hn'.le]; norm_num
    rw [e]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) h2.2.1.le) h1.le 3
  obtain ⟨δ,hδ,hbe⟩ := boundary_energy_small hf z (ε := κ/(24*(2*c)^3)) (by positivity)
  let ε := κ/4
  have hwin (e : ℝ) (he : 0 < e) := width_window hc he hw
  filter_upwards [hcub,hwin 1 one_pos,hwin δ hδ,hwin z hz0,hwin (1-z) (by linarith),
    hwin (η*ε/K) (by positivity)] with n h1 h2 h3 h4 h5 h6
  have hw0 := h2.2.1
  have hzI : z ∈ Icc (0:ℝ) 1 := ⟨hz0.le,hz1.le⟩
  have hn0 : 0 < n := by have := h2.1; omega
  have := law_prob hf n
  have ht := boundary_tail (Z := {z}) (ε := ε) (w := w n) hf hn0 (by positivity) (fun y hy => by
    rw [Finset.mem_singleton.mp hy]; exact hU n (w n) z hw0 h2.2.2.2.1 hzI)
  refine (measureReal_mono fun X hX => ?_).trans (ht.trans ?_)
  · rintro ⟨U,hU1,hU2⟩
    simp only [Finset.mem_singleton,forall_eq,Finset.sum_singleton] at hU1 hU2
    refine hX ⟨√(6*w n*boundaryEnergy f (w n) z)+U z/w n,?_,?_⟩
    · have := boundary_heights hf hw0 hzI hU1
      rw [ext_eq hzI]; exact this
    · rw [le_div_iff₀ hw0]
      have h7 := mul_le_mul_of_nonneg_right (boundary_height_sq f n hw0 hzI (U z)) hw0.le
      refine h7.trans ?_
      have h8 := hbe (w n) hw0 h4.2.2.1 (by linarith [h5.2.2.1]) h3.2.2.1
      have h9 : (12*n*w n^2*boundaryEnergy f (w n) z + 2*n/w n*U z^2)*w n =
        12*(n*w n^3)*boundaryEnergy f (w n) z + 2*(n*U z^2) := by field_simp
      rw [h9]
      have h10 : 12*(n*w n^3)*boundaryEnergy f (w n) z ≤ 12*(2*c)^3*(κ/(24*(2*c)^3)) := by
        have := boundaryEnergy_nonneg f hw0 hzI
        gcongr
      have h11 : 12*(2*c)^3*(κ/(24*(2*c)^3)) = κ/2 := by field_simp; norm_num
      unfold ε at hU2
      linarith
  · rw [Finset.card_singleton,Nat.cast_one,mul_one,div_le_iff₀ (by positivity)]
    have := (le_div_iff₀ hK).mp h6.2.2.1
    linarith

end OracleCount.WidthPower

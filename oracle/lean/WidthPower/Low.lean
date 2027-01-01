module
public import WidthPower.Edge
import Mathlib.Tactic

/-! Where the density is small, zeros included, the loss is small. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w Δ : ℕ → ℝ} {a p c ε η : ℝ}

/-- Integrals over {0 < f ≤ τ} vanish with τ. -/
theorem thin_set (hf : H1Density f) {φ : ℝ → ℝ} (hi : IntegrableOn φ (Ico 0 1)) (h0 : ∀ x, 0 ≤ φ x)
    (hε : 0 < ε) : ∃ τ : ℝ, 0 < τ ∧
      (∫ x in Ico (0:ℝ) 1 ∩ {x | ext f x ≠ 0 ∧ ext f x ≤ τ}, φ x) ≤ ε := by
  let S := fun j : ℕ => Ico (0:ℝ) 1 ∩ {x | ext f x ≠ 0 ∧ ext f x ≤ 1/((j:ℝ)+1)}
  have hm (j) : MeasurableSet (S j) := measurableSet_Ico.inter
    ((measurableSet_eq_fun hf.dens.cont.measurable measurable_const).compl.inter
      (measurableSet_le hf.dens.cont.measurable measurable_const))
  have hanti : Antitone S := fun i j hij x hx =>
    ⟨hx.1,hx.2.1,hx.2.2.trans (one_div_le_one_div_of_le (by positivity) (by
      have : (i:ℝ) ≤ j := by exact_mod_cast hij
      linarith))⟩
  have hempty : ⋂ j, S j = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    rw [mem_iInter] at hx
    have hpos : 0 < ext f x := (hf.dens.nonneg x).lt_of_ne' (hx 0).2.1
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hpos
    exact hj.not_ge (hx j).2.2
  have ht := tendsto_setIntegral_of_antitone (μ := volume) (f := φ) hm hanti
    ⟨0,hi.mono_set inter_subset_left⟩
  rw [hempty,setIntegral_empty] at ht
  obtain ⟨j,hj⟩ := (ht.eventually_le_const hε).exists
  exact ⟨1/((j:ℝ)+1),by positivity,hj⟩

/-- The derivative vanishes almost everywhere on the zero set. -/
theorem energy_zero (hf : H1Density f) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (h : ext f x = 0) :
    (Ioc (0:ℝ) 1).indicator (deriv f) x = 0 := by
  rw [ext_eq (Ioo_subset_Icc_self hx)] at h
  have hmin : IsLocalMin f x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact h.trans_le (hf.nonneg t (Ioo_subset_Icc_self ht))
  rw [indicator_of_mem (Ioo_subset_Ioc_self hx),hmin.deriv_eq_zero]

theorem energy_low (hf : H1Density f) {S : Set ℝ} (hS : MeasurableSet S) (hS1 : S ⊆ Ico 0 1) {τ : ℝ}
    (hτ : ∀ x ∈ S, ext f x ≤ τ) :
    (∫ x in S, ((Ioc (0:ℝ) 1).indicator (deriv f) x)^2) ≤
      ∫ x in Ico (0:ℝ) 1 ∩ {x | ext f x ≠ 0 ∧ ext f x ≤ τ},
        ((Ioc (0:ℝ) 1).indicator (deriv f) x)^2 := by
  have hN : MeasurableSet {x | ext f x ≠ 0} :=
    (measurableSet_eq_fun hf.dens.cont.measurable measurable_const).compl
  have hi := (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp (hf.dens.sq 0 1)
  have h1 : (∫ x in S, ((Ioc (0:ℝ) 1).indicator (deriv f) x)^2) =
      ∫ x in S ∩ {x | ext f x ≠ 0}, ((Ioc (0:ℝ) 1).indicator (deriv f) x)^2 := by
    rw [← setIntegral_indicator hN]
    refine setIntegral_congr_ae hS ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x h0 hx
    by_cases h : ext f x = 0
    · rw [energy_zero hf ⟨(hS1 hx).1.lt_of_ne h0.symm,(hS1 hx).2⟩ h,
        indicator_of_notMem (s := {x | ext f x ≠ 0}) (fun h' => h' h)]; norm_num
    · rw [indicator_of_mem (s := {x | ext f x ≠ 0}) h]
  rw [h1]
  exact setIntegral_mono_set (hi.mono_set inter_subset_left) (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall fun x hx => ⟨hS1 hx.1,hx.2,hτ x hx.1⟩)

/-- On a zone of low heights a near-maximiser is close to its fine refinement. -/
theorem low_gap (a p A : ℝ) (hp : 0 ≤ p) (hA : 0 < A) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {w Δ r H : ℝ}
      {q : ℝ × ℝ → Prop}, Continuous f → Scales a p w Δ r A n → Pair a p w Δ X B C →
      0 < H → H ≤ ν → w ≤ ν → w*Δ ≤ ν → (1 < a → Δ ≤ A*w^(a-2)) →
      (∀ b ∈ B, q b → sampleHeight X b.1 b.2 ≤ H ∧ ∀ e ∈ children C b, sampleHeight X e.1 e.2 ≤ H) →
      volume.real (zone B q ∩ {x | f x ≠ 0}) ≤ ν →
      r*(∫ x in zone B q, (histogram X C x-f x)^2) ≤ ν →
      r*(∫ x in zone B q, (histogram X C x-histogram X B x)^2) ≤ ε := by
  have hk := devC_pos a
  rcases le_or_gt a 1 with ha|ha
  · let G := A*(p*2+2)/devC a
    have hG : 0 < G := by unfold G; positivity
    refine ⟨min (1/2) (ε/G),by positivity,?_⟩
    intro f n X B C w Δ r H q _ hs h hH hHν _ hΔ _ hq _ _
    have h0 := fit_low hs h ha hH hq
    have h1 : (2*H)^(1-a) ≤ 1 := rpow_le_one (by positivity)
      (by linarith [hHν.trans (min_le_left _ _)]) (by linarith)
    have h2 : (2*H)^(1-a)*(w*Δ) ≤ 1*(ε/G) :=
      mul_le_mul h1 (hΔ.trans (min_le_right _ _)) (mul_nonneg hs.w0.le hs.D0) zero_le_one
    have h3 : p*(2*H) ≤ p*(2*(ε/G)) := by gcongr; exact hHν.trans (min_le_right _ _)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 h2) hA.le
    have h5 : A*(p*(2*(ε/G))+1*(ε/G)) ≤ A*(p*2+2)*(ε/G) := by
      have : 0 ≤ A*(ε/G) := by positivity
      linarith
    have h6 : A*(p*2+2)*(ε/G) = devC a*ε := by unfold G; field_simp
    exact le_of_mul_le_mul_left (h0.trans (h4.trans (h5.trans_eq h6))) hk
  · have hlim : Tendsto (fun M : ℝ => 4/devC a*(A^2*M^(1-a))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < a-1)).const_mul (A^2)).const_mul (4/devC a)
      simp only [mul_zero] at this
      refine this.congr fun M => ?_
      rw [neg_sub]
    obtain ⟨M,hM,hM1⟩ := ((hlim.eventually_le_const (by positivity : 0 < ε/5)).and
      (eventually_ge_atTop 1)).exists
    have hM0 : 0 < M := by linarith
    let L := 5*M^2*A/(2*ε)
    have hL : 0 < L := by unfold L; positivity
    let G := 4/devC a*(A*(p*((2:ℝ)^a+1)))+3*M^2*A+2*(1+L)
    have hG : 0 < G := by unfold G; positivity
    refine ⟨ε/(5*G),by positivity,?_⟩
    intro f n X B C w Δ r H q hf hs h hH hHν hwν _ hΔ hq hvol hfine
    set ν := ε/(5*G)
    have h0 := fit_null hs h hf ha.le hH.le hM1 hL (hΔ ha) (fun b hb hqb => (hq b hb hqb).1)
    have h1 : 4/devC a*(A*(p*((2:ℝ)^a*H+w))) ≤ 4/devC a*(A*(p*((2:ℝ)^a+1)))*ν := by
      have : (2:ℝ)^a*H+w ≤ ((2:ℝ)^a+1)*ν := by
        have := mul_le_mul_of_nonneg_left hHν (by positivity : 0 ≤ (2:ℝ)^a)
        linarith
      calc
        _ ≤ 4/devC a*(A*(p*(((2:ℝ)^a+1)*ν))) := by gcongr
        _ = _ := by ring
    have h2 : 3*M^2*A*volume.real (zone B q ∩ {x | f x ≠ 0}) ≤ 3*M^2*A*ν := by gcongr
    have h3 : 2*(1+L)*(r*∫ x in zone B q, (histogram X C x-f x)^2) ≤ 2*(1+L)*ν := by gcongr
    have h4 : M^2*A/(2*L) = ε/5 := by unfold L; field_simp
    have h5 : G*ν = ε/5 := by unfold ν; field_simp
    have h6 : G*ν = 4/devC a*(A*(p*((2:ℝ)^a+1)))*ν+3*M^2*A*ν+2*(1+L)*ν := by unfold G; ring
    rw [mul_add] at h0
    linarith

end OracleCount.WidthPower

module
public import WidthPower.Transfer
public import Penalised.FastEstimator
import Mathlib.Tactic

/-! The limit of the loss on an interior interval where the density is positive. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w Δ : ℕ → ℝ} {a p c ε η s t m U : ℝ}

theorem ls_regime (hc : 0 < c) (hp : 0 ≤ p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) : Regime 1 p c w (fun _ => 1) := by
  refine ⟨zero_le_one,hp,hc,hw,fun _ => zero_le_one,fun _ => ?_,fun h => (lt_irrefl _ h).elim⟩
  have h0 : Regime 1 p c w (fun _ => 0) :=
    ⟨zero_le_one,hp,hc,hw,fun _ => le_rfl,fun _ => by simp,fun h => (lt_irrefl _ h).elim⟩
  simpa using h0.width_zero

theorem power_floor (a : ℝ) (hm : 0 < m) (hU : m ≤ U) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Icc m U, lam ≤ x^(a-1) := by
  have hc : ContinuousOn (fun t : ℝ => t^(a-1)) (Icc m U) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (hm.trans_le ht.1).ne'
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hc
  exact ⟨_,rpow_pos_of_pos (hm.trans_le hx.1) _,fun _ ht => hmin ht⟩

theorem patch_floor (hf : H1Density f) (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1)
    (hpos : ∀ x ∈ Icc s t, 0 < f x) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc s t, m ≤ ext f x := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst)
    (hf.dens.cont.continuousOn (s := Icc s t))
  refine ⟨ext f x,?_,fun y hy => hmin hy⟩
  rw [ext_eq ⟨h0.trans hx.1,hx.2.trans h1⟩]; exact hpos x hx

variable {n : ℕ} {X : Fin n → ℝ} {B D : Bins} {r κ τ K L w₀ : ℝ}

theorem patch_Ico (hst : s ≤ t) (B : Bins) : (∫ x in s..t, (ext f x-histogram X B x)^2) =
    ∫ x in Ico s t, (ext f x-histogram X B x)^2 := by
  rw [intervalIntegral.integral_of_le hst,← integral_Ico_eq_integral_Ioc]

theorem patch_big (h0 : 0 ≤ s) (h1 : t ≤ 1) (hm : ∀ x ∈ Icc s t, m ≤ ext f x) :
    Ico s t ⊆ big f m := fun _ hx => ⟨Ico_subset_Ico h0 h1 hx,hm _ (Ico_subset_Icc_self hx)⟩

/-- Integrability of the three squares on an interval. -/
theorem patch_ints (hf : H1Density f) (hB : FreePartition B) (hD : FreePartition D)
    {S : Set ℝ} (hS : S ⊆ Ico 0 1) :
    IntegrableOn (fun x => (ext f x-histogram X B x)^2) S ∧
    IntegrableOn (fun x => (histogram X D x-histogram X B x)^2) S := by
  constructor
  · refine ((loss_int hf hB X).mono_set hS).congr_fun_ae (ae_of_all _ fun x => ?_)
    ring
  · exact ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
      (boundary_dist_int hD hB X)).mono_set hS

/-- The loss of B on [s,t], from the loss of D and their distance. -/
theorem patch_tri (hf : H1Density f) (hB : FreePartition B) (hD : FreePartition D) (hr : 0 ≤ r)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ico 0 1) {θ : ℝ} (hθ : 0 < θ) :
    r*(∫ x in S, (ext f x-histogram X B x)^2) ≤ (1+θ)*(r*∫ x in S, (ext f x-histogram X D x)^2) +
      (1+1/θ)*(r*∫ x in S, (histogram X D x-histogram X B x)^2) := by
  obtain ⟨i1,i2⟩ := patch_ints (X := X) hf hB hD hS
  have h := theta_tri hSm i1 (patch_ints (X := X) hf hD hB hS).1 i2 hθ
  have := mul_le_mul_of_nonneg_left h hr
  linarith

theorem dist_symm (S : Set ℝ) : (∫ x in S, (histogram X D x-histogram X B x)^2) =
    ∫ x in S, (histogram X B x-histogram X D x)^2 := by
  congr 1; ext x; ring

theorem whp_good (hf : H1Density f) (h : Regime a p c w Δ) (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (hpos : ∀ x ∈ Icc s t, 0 < f x) (hε : 0 < ε) :
    Whp f (fun n X => ∀ B, NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) B →
      |(n:ℝ)^(2/3:ℝ)*(∫ x in Ico s t, (ext f x-histogram X B x)^2) -
        Local.patchLoss f s t c p/c| ≤ ε) := by
  classical
  intro η hη
  have hη4 : 0 < η/4 := by positivity
  have hc := h.c0
  have hp := h.p0
  have h1 := ls_regime hc hp h.width
  obtain ⟨m,hm,hmf⟩ := patch_floor hf hs.le hst.le ht.le hpos
  obtain ⟨U,hU,hUb⟩ := dens_top hf
  have hmU : m ≤ U := (hmf s ⟨le_rfl,hst.le⟩).trans (hUb s)
  obtain ⟨τ,hτ,hτ1,hrisk⟩ := risk_transfer (Local.patchLoss f s t c p/c) hε
  obtain ⟨κ₀,hκ₀,hrob⟩ := ls_robust hf hs hst ht hpos hc hp h.width hτ hη4
  obtain ⟨K₁,hK₁,ht₁⟩ := loss_tight hf h hη4
  obtain ⟨K₂,hK₂,ht₂⟩ := loss_tight hf h1 hη4
  obtain ⟨A,hA,hsc⟩ := h.scales
  obtain ⟨lam,hlam,hlamb⟩ := power_floor a hm hmU
  have hE : 0 ≤ h1Energy f := energy_nonneg _
  let K := 2*K₁+2*K₂+2
  let Q := A*(14*K+4*A*h1Energy f)+p*(2*U)
  have hK : 0 < K := by unfold K; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let κ := κ₀*lam/(8*(Q+1))
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨ρ,hρ,hρm,hband⟩ := exists_band h.a0 hm hκ U
  obtain ⟨δ,hδ,-,hu⟩ := ext_uniform hf (by positivity : 0 < ρ/4)
  obtain ⟨k,z,hk,hmesh,hz0,hzk,hzs⟩ := exists_mesh hs.le hst ht.le hδ
  let κ₁ := min τ (min (κ₀/4) (κ₀*lam/(4*k)))
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hκ₁ : 0 < κ₁ := by unfold κ₁; positivity
  have q1 : κ₁ ≤ τ := min_le_left _ _
  have q2 : κ₁ ≤ κ₀/4 := (min_le_right _ _).trans (min_le_left _ _)
  have q3 : κ₁ ≤ κ₀*lam/(4*k) := (min_le_right _ _).trans (min_le_right _ _)
  let e := ρ/8
  have he : 0 < e := by unfold e; positivity
  have hem : 8*e ≤ m := by unfold e; linarith
  let Z := (Finset.range (k+1)).image z
  have hzI (i : ℕ) (hi : i ≤ k) : z i ∈ Icc s t :=
    ⟨hz0.symm.trans_le (hmesh.mono (Nat.zero_le _) hi),(hmesh.mono hi le_rfl).trans_eq hzk⟩
  have hZ : ∀ y ∈ Z, 0 < y ∧ y < 1 ∧ m ≤ ext f y := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have := hzI i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    exact ⟨hs.trans_le this.1,this.2.trans_lt ht,hmf _ this⟩
  have hZi (i : ℕ) (hi : i ≤ k) : z i ∈ Z :=
    Finset.mem_image_of_mem z (Finset.mem_range.mpr (by omega))
  have hwhp := ((whp_flat hf hc he h.width).and hf (whp_cuts hf h hm Z hZ he hem hκ₁)).and hf
    (whp_cuts hf h1 hm Z hZ he hem hκ₁)
  have hall := ((hrob.and hf ht₁).and hf ht₂).and hf (hwhp (η/4) hη4)
  rw [show η/4+η/4+η/4+η/4 = η by ring] at hall
  refine hall.mono hf ?_
  filter_upwards [hsc] with n hn X hX B hB
  obtain ⟨⟨⟨hrobX,⟨y,hy,hyK⟩,hlB⟩,-,hlE⟩,⟨hflat,hcutB⟩,hcutE⟩ := hX
  obtain ⟨hsn,hw1,-,hnw⟩ := hn
  have hw := hsn.w0
  set r := (n:ℝ)^(2/3:ℝ)
  have hr := hsn.r0
  obtain ⟨fit,-,hfit⟩ := Extreme.Fast.exists_power_fit n zero_le_one hw hw1 hp one_pos
  obtain ⟨D,Δ₀,hD,hΔ₀,hwD,hDz,hDB⟩ := hcutB B hB
  obtain ⟨E,Δ₁,hE',-,hwE,hEz,hEB⟩ := hcutE (fit X) (hfit X)
  have hSb := patch_big hs.le ht.le hmf
  have hS01 : Ico s t ⊆ Ico 0 1 := Ico_subset_Ico hs.le ht.le
  -- distances and losses restricted to [s,t)
  have dist {B D : Bins} (hB : FreePartition B) (hD : FreePartition D)
      (hd : r*(∫ x in big f m, (histogram X D x-histogram X B x)^2) ≤ κ₁) :
      r*(∫ x in Ico s t, (histogram X D x-histogram X B x)^2) ≤ κ₁ := by
    refine (mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (patch_ints (X := X) hf hB hD (inter_subset_left : big f m ⊆ Ico 0 1)).2
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hSb)) hr).trans hd
  have loss {B D : Bins} {K' : ℝ} (hB : FreePartition B) (hD : FreePartition D)
      (hl : r*histLoss f X B ≤ K')
      (hd : r*(∫ x in Ico s t, (histogram X D x-histogram X B x)^2) ≤ κ₁) :
      r*(∫ x in z 0..z k, (ext f x-histogram X D x)^2) ≤ 2*K'+2 := by
    rw [hz0,hzk,patch_Ico hst.le]
    have h2 := patch_tri (X := X) (θ := 1) hf hD hB hr measurableSet_Ico hS01 one_pos
    rw [dist_symm] at h2
    have h3 : r*(∫ x in Ico s t, (ext f x-histogram X B x)^2) ≤ K' := by
      refine (mul_le_mul_of_nonneg_left ?_ hr).trans hl
      rw [loss_Ico hf]
      refine (setIntegral_mono_set (patch_ints (X := X) hf hB hB le_rfl).1
        (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hS01)).trans_eq ?_
      congr 1; ext x; ring
    linarith
  have dB := dist hB.valid.1 hD.max.valid.1 hDB
  have dE := dist (hfit X).valid.1 hE'.max.valid.1 hEB
  have lD := loss hB.valid.1 hD.max.valid.1 (hlB B hB) dB
  have lE := loss (hfit X).valid.1 hE'.max.valid.1 (hlE _ (hfit X)) dE
  have cuts {D : Bins} (hD : HasCuts Z D) (i : ℕ) (hi : i ≤ k) : HasCuts {z i} D := fun x hx d hd => by
    rw [Finset.mem_singleton.mp hx]; exact hD _ (hZi i hi) d hd
  obtain ⟨F,hF,hFh⟩ := mesh_transfer (κ := κ) (κ₀ := κ₀) (κ₁ := κ₁) (ρ := ρ) (U₀ := 2*U) (lam := lam)
    (K := K) hf hsn.n0 hw hp hr hA.le hsn.sq hnw hmesh hk hlam (by positivity) hκ.le hκ₀
    (fun i hi => by
      have h2 : ext f (z i) ∈ Icc m U := ⟨hmf _ (hzI i hi.le),hUb _⟩
      exact ⟨hband _ h2,by linarith [h2.2],hlamb _ h2⟩)
    (fun i hi x hx => hu _ _ (by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2,hzs i hi]))
    hflat (by unfold e; linarith) hD hE' hΔ₀ (cuts hDz) (cuts hEz) hwD hwE
    (lD.trans (by unfold K; linarith)) (lE.trans (by unfold K; linarith)) hy
    (hyK.trans (by unfold K; linarith)) (by
      have e1 : (k*κ₁+κ*(2*Q))/lam ≤ κ₀/2 := by
        rw [div_le_iff₀ hlam]
        have h2 : (k:ℝ)*κ₁ ≤ κ₀*lam/4 := by
          refine (mul_le_mul_of_nonneg_left q3 hk'.le).trans_eq ?_
          field_simp
        have h3 : κ*(2*Q) ≤ κ₀*lam/4 := by
          have h4 : κ*(8*(Q+1)) = κ₀*lam := by unfold κ; field_simp
          linarith
        linarith
      change κ₁+(k*κ₁+κ*(2*Q))/lam ≤ κ₀
      linarith)
  have hFr := hrobX F hF
  have hFD : (∫ x in s..t, (f x-histogram X F x)^2) =
      ∫ x in Ico s t, (ext f x-histogram X D x)^2 := by
    rw [intervalIntegral.integral_of_le hst.le,← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    rw [hz0,hzk] at hFh
    rw [hFh x hx,ext_eq (Ico_subset_Icc_self (hS01 hx))]
  rw [hFD] at hFr
  refine hrisk _ _ (r*∫ x in Ico s t, (histogram X D x-histogram X B x)^2) ?_ ?_ ?_
    (fun θ hθ => ⟨patch_tri (X := X) hf hB.valid.1 hD.max.valid.1 hr measurableSet_Ico hS01 hθ,?_⟩)
    (dB.trans q1) hFr
  · exact mul_nonneg hr (setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _)
  · exact mul_nonneg hr (setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _)
  · exact mul_nonneg hr (setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _)
  · have := patch_tri (X := X) hf hD.max.valid.1 hB.valid.1 hr measurableSet_Ico hS01 hθ
    rwa [dist_symm] at this

end OracleCount.WidthPower

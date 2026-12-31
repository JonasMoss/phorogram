module
public import WidthPower.Cuts
public import WidthPower.Splice
public import Penalised.GluePatch
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic

/-! Least squares on an interior interval, with a tolerance that is a small multiple of 1/w. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w Δ : ℕ → ℝ} {a p c ε η s t m U κ : ℝ}

/-- If every tolerance κ/w failed for infinitely many n, one could choose a tolerance o(1/w)
that fails for infinitely many n. -/
theorem ls_robust (hf : H1Density f) (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (hpos : ∀ x ∈ Icc s t, 0 < f x) (hc : 0 < c) (hp : 0 ≤ p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (hε : 0 < ε) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ Ev f η (fun n X =>
      Local.PatchRiskOK f X (w n) p (κ/w n) s t (Local.patchLoss f s t c p/c) ε) := by
  classical
  by_contra! hno
  have hfreq (k : ℕ) : ∃ᶠ n in atTop, ¬(iidLaw (densLaw f) n).real {X | ¬Local.PatchRiskOK f X (w n) p
      (1/((k:ℝ)+1)/w n) s t (Local.patchLoss f s t c p/c) ε} ≤ η :=
    not_eventually.mp (hno (1/((k:ℝ)+1)) (by positivity))
  obtain ⟨φ,hφ,hbad⟩ := extraction_forall_of_frequently hfreq
  let k := fun n => if h : ∃ k, φ k = n then h.choose else n
  have hk (j : ℕ) : k (φ j) = j := by
    have h : ∃ i, φ i = φ j := ⟨j,rfl⟩
    simp only [k,h,↓reduceDIte]
    exact hφ.injective h.choose_spec
  have hkt : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun K => ?_
    filter_upwards [eventually_ge_atTop (φ K),eventually_ge_atTop K] with n h1 h2
    by_cases h : ∃ j, φ j = n
    · obtain ⟨j,rfl⟩ := h
      rw [hk]; exact hφ.le_iff_le.mp h1
    · simp only [k,h,↓reduceDIte]; exact h2
  have hpos' : ∀ᶠ n in atTop, 0 < w n := (width_window hc zero_lt_one hw).mono fun _ h => h.2.1
  have hd : Tendsto (fun n => w n*(1/((k n:ℝ)+1)/w n)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp hkt).congr' ?_
    filter_upwards [hpos'] with n hn
    simp only [Function.comp_def]
    field_simp
  have hgood := Local.patch_risk_limit hf hs hst ht hpos hc hp hw hd hε hη
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgood
  have h1 := hN (φ N) hφ.le_apply
  rw [hk] at h1
  exact hbad N h1

/-- Heights close to v form a band. -/
theorem exists_band (ha : 0 ≤ a) (hm : 0 < m) (hκ : 0 < κ) (U : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ m/2 ∧ ∀ v ∈ Icc m U, Band a v κ (v-ρ) (v+ρ) := by
  have hcont : ContinuousOn (fun y : ℝ => y^(a-1)) (Icc (m/2) (U+m)) :=
    continuousOn_id.rpow_const fun y hy => .inl (by have := hy.1; simp only [id]; linarith)
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨d,hd,h⟩ := hu κ hκ
  refine ⟨min (d/2) (m/2),by positivity,min_le_right _ _,fun v hv => ?_⟩
  have h1 := min_le_left (d/2) (m/2)
  have h2 := min_le_right (d/2) (m/2)
  have h3 : 0 < min (d/2) (m/2) := by positivity
  refine ⟨ha,by linarith [hv.1],by linarith,fun y hy => ?_⟩
  have := h y ⟨by linarith [hv.1,hy.1],by linarith [hv.2,hy.2]⟩ v ⟨by linarith [hv.1],by linarith [hv.2]⟩
    (by rw [Real.dist_eq]; exact (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩).trans_lt
          (by linarith : d/2 < d) |>.trans_le le_rfl)
  rw [Real.dist_eq] at this
  exact this.le

/-- An even mesh of [s,t] with small steps. -/
theorem exists_mesh (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (z : ℕ → ℝ), 0 < k ∧ Mesh z k ∧ z 0 = s ∧ z k = t ∧ ∀ i < k, z (i+1)-z i ≤ δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((t-s)/δ)
  have hts := sub_pos.mpr hst
  have hk' : (0:ℝ) < k := (by positivity : 0 ≤ (t-s)/δ).trans_lt hk
  have hk0 : 0 < k := by exact_mod_cast hk'
  have hstep (i : ℕ) : s+(t-s)*((i+1:ℕ):ℝ)/k-(s+(t-s)*(i:ℝ)/k) = (t-s)/k := by push_cast; ring
  refine ⟨k,fun i => s+(t-s)*(i:ℝ)/k,hk0,⟨by simpa using h0,?_,fun i _ => ?_⟩,by simp,?_,fun i _ => ?_⟩
  · rw [mul_div_assoc,div_self hk'.ne']; linarith
  · have := hstep i
    have : 0 < (t-s)/k := by positivity
    linarith
  · change s+(t-s)*(k:ℝ)/k = t
    rw [mul_div_assoc,div_self hk'.ne']; ring
  · rw [hstep,div_le_iff₀ hk']
    rw [div_lt_iff₀ hδ] at hk; linarith

/-- Risks of two fits that are close in squared distance. -/
theorem risk_transfer (L : ℝ) (hε : 0 < ε) : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ I V J : ℝ, 0 ≤ I → 0 ≤ V → 0 ≤ J →
    (∀ θ : ℝ, 0 < θ → I ≤ (1+θ)*V+(1+1/θ)*J ∧ V ≤ (1+θ)*I+(1+1/θ)*J) →
    J ≤ τ → |V-L| ≤ τ → |I-L| ≤ ε := by
  let θ := ε/(4*(2*|L|+4))
  have hθ : 0 < θ := by unfold θ; positivity
  let τ := min 1 (min (ε/4) (ε/(4*(1+1/θ))))
  have hτ : 0 < τ := by unfold τ; positivity
  have t1 : τ ≤ 1 := min_le_left _ _
  have t2 : τ ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : τ ≤ ε/(4*(1+1/θ)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ,hτ,t1,fun I V J hI hV hJ h hJτ hVL => ?_⟩
  obtain ⟨h1,h2⟩ := h θ hθ
  obtain ⟨h3,-⟩ := h 1 one_pos
  have h4 := abs_le.mp hVL
  have h5 := le_abs_self L
  have hV2 : V ≤ 2*|L|+4 := by linarith [abs_nonneg L]
  have hI2 : I ≤ 2*|L|+4+0 := by
    have : V ≤ |L|+1 := by linarith
    linarith
  have h6 : (1+1/θ)*J ≤ ε/4 := by
    refine (mul_le_mul_of_nonneg_left (hJτ.trans t3) (by positivity)).trans_eq ?_
    field_simp
  have h7 : θ*(2*|L|+4) = ε/4 := by unfold θ; field_simp
  have h8 := mul_le_mul_of_nonneg_left hV2 hθ.le
  have h9 := mul_le_mul_of_nonneg_left hI2 hθ.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem theta_tri {S : Set ℝ} (hS : MeasurableSet S) {u v g : ℝ → ℝ}
    (hu : IntegrableOn (fun x => (g x-u x)^2) S) (hv : IntegrableOn (fun x => (g x-v x)^2) S)
    (huv : IntegrableOn (fun x => (v x-u x)^2) S) {θ : ℝ} (hθ : 0 < θ) :
    (∫ x in S, (g x-u x)^2) ≤ (1+θ)*(∫ x in S, (g x-v x)^2) + (1+1/θ)*∫ x in S, (v x-u x)^2 := by
  have := setIntegral_mono_on hu ((hv.const_mul (1+θ)).add (huv.const_mul (1+1/θ))) hS (fun x _ => by
    simp only [Pi.add_apply]
    have h := mul_nonneg (by positivity : 0 ≤ 1/θ) (sq_nonneg (θ*(g x-v x)-(v x-u x)))
    have e : 1/θ*(θ*(g x-v x)-(v x-u x))^2 =
      θ*(g x-v x)^2+1/θ*(v x-u x)^2-2*(g x-v x)*(v x-u x) := by field_simp; ring
    linarith)
  rwa [integral_add' (hv.const_mul (1+θ)) (huv.const_mul (1+1/θ)),integral_const_mul,
    integral_const_mul] at this

end OracleCount.WidthPower

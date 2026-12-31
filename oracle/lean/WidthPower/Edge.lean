module
public import WidthPower.Good
import Mathlib.Tactic

/-! Short intervals of positive density, up to the endpoints of the unit interval. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w Δ : ℕ → ℝ} {a p c ε η m w₀ s t : ℝ}

theorem few_between (hw : 0 < w₀) (hst : s ≤ t) {T : Set ℕ}
    (h : ∀ i ∈ T, s-w₀ ≤ i*w₀ ∧ i*w₀ ≤ t) : Few w₀ T (t-s+2*w₀) := by
  intro N hN
  rcases N.eq_empty_or_nonempty with rfl|hne
  · simp; linarith
  have hsub : N ⊆ Finset.Icc (N.min' hne) (N.max' hne) := fun i hi =>
    Finset.mem_Icc.mpr ⟨N.min'_le i hi,N.le_max' i hi⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : N.min' hne ≤ N.max' hne := N.min'_le _ (N.max'_mem hne)
  have h3 : (N.card:ℝ) + N.min' hne ≤ N.max' hne + 1 := by exact_mod_cast (by omega)
  have h4 := (h _ (hN _ (N.min'_mem hne)).1).1
  have h5 := (h _ (hN _ (N.max'_mem hne)).1).2
  nlinarith

/-- The energy of the derivative on short intervals. -/
theorem energy_short (hf : H1Density f) (hε : 0 < ε) : ∃ θ : ℝ, 0 < θ ∧ ∀ s t, 0 ≤ s → s ≤ t →
    t ≤ 1 → t-s ≤ θ → (∫ x in Ico s t, ((Ioc (0:ℝ) 1).indicator (deriv f) x)^2) ≤ ε := by
  let P := fun x => ∫ y in (0:ℝ)..x, ((Ioc (0:ℝ) 1).indicator (deriv f) y)^2
  have hc : Continuous P := intervalIntegral.continuous_primitive (fun a b => hf.dens.sq a b) 0
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn (s := Icc (0:ℝ) 1))
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨d,hd,h⟩ := hu ε hε
  refine ⟨d/2,by positivity,fun s t h0 hst h1 hd' => ?_⟩
  have h2 := h t ⟨h0.trans hst,h1⟩ s ⟨h0,hst.trans h1⟩ (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]; linarith)
  rw [Real.dist_eq] at h2
  have h3 : P t-P s = ∫ x in s..t, ((Ioc (0:ℝ) 1).indicator (deriv f) x)^2 :=
    intervalIntegral.integral_interval_sub_left (hf.dens.sq 0 t) (hf.dens.sq 0 s)
  rw [h3,intervalIntegral.integral_of_le hst,← integral_Ico_eq_integral_Ioc] at h2
  exact (le_abs_self _).trans h2.le

theorem zone_cuts {D : Bins} (hD : FreePartition D) (hz : HasCuts {s,t} D) (h0 : 0 ≤ s) (h1 : t ≤ 1) :
    zone D (fun b => s ≤ b.1 ∧ b.2 ≤ t) = Ico s t := by
  ext x
  constructor
  · rintro ⟨b,-,⟨h2,h3⟩,hx⟩
    exact ⟨h2.trans hx.1,hx.2.trans_le h3⟩
  · intro hx
    obtain ⟨b,hb,hxb⟩ := hD.covers x ⟨h0.trans hx.1,hx.2.trans_le h1⟩
    exact ⟨b,hb,(Finset.mem_filter.mp (inside_cuts hz hb (hx.1.trans_lt hxb.2)
      (hxb.1.trans_lt hx.2))).2,hxb⟩

theorem ev_edge (hf : H1Density f) (h : Regime a p c w Δ) (hm : 0 < m) (hε : 0 < ε) (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ s t, 0 ≤ s → s < t → t ≤ 1 → t-s ≤ θ → (∀ x ∈ Icc s t, m ≤ ext f x) →
      Ev f η (fun n X => ∀ B, NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) B →
        (n:ℝ)^(2/3:ℝ)*(∫ x in Ico s t, (ext f x-histogram X B x)^2) ≤ ε) := by
  classical
  obtain ⟨U,hU,hUb⟩ := dens_top hf
  obtain ⟨A,hA,hsc⟩ := h.scales
  obtain ⟨κ,hκ,hsq⟩ := dev_square (a := a) (m := m/2) h.a0 (by positivity) (2*U)
  obtain ⟨K₀,hK₀,hnoise⟩ := noise_tail hf h.c0 h.width
  have hp := h.p0
  let ν := ε/40
  have hν : 0 < ν := by unfold ν; positivity
  obtain ⟨θ₁,hθ₁,hen⟩ := energy_short hf (ε := ν/(4*A)) (by positivity)
  let G := A*(p*(2*U)^a+1)/κ
  have hG : 0 < G := by have := h.p0; unfold G; positivity
  let θ := min θ₁ (min (ν/G) (η*ν/(6*K₀*U)))
  have hθ : 0 < θ := by unfold θ; positivity
  have t1 : θ ≤ θ₁ := min_le_left _ _
  have t2 : θ ≤ ν/G := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : θ ≤ η*ν/(6*K₀*U) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ,hθ,fun s t h0 hst h1 hsθ hmf => ?_⟩
  have hmU : m ≤ U := (hmf s ⟨le_rfl,hst.le⟩).trans (hUb s)
  let Z := ({s,t} : Finset ℝ).filter fun x => 0 < x ∧ x < 1
  have hZ : ∀ z ∈ Z, 0 < z ∧ z < 1 ∧ m ≤ ext f z := by
    intro z hz
    obtain ⟨h2,h3,h4⟩ := Finset.mem_filter.mp hz
    refine ⟨h3,h4,hmf z ?_⟩
    rcases Finset.mem_insert.mp h2 with h|h
    · rw [h]; exact ⟨le_rfl,hst.le⟩
    · rw [Finset.mem_singleton.mp h]; exact ⟨hst.le,le_rfl⟩
  have hκ₁ : 0 < min ν θ := by positivity
  let T := fun n => {i : ℕ | s-w n ≤ i*w n ∧ i*w n ≤ t}
  have hN : Ev f (η/2) (fun n X => ∃ y, NoiseBound f (w n) (T n) X y ∧ (n:ℝ)^(2/3:ℝ)*y ≤ ν) := by
    filter_upwards [hnoise,h.pos,h.width_zero.eventually_le_const hθ] with n h2 h3 h4
    refine (h2 U (3*θ) ν hU.le (by positivity) hν (T n) (fun _ _ x _ => hUb x) ?_).trans ?_
    · intro N hNT
      exact (few_between h3 hst.le (fun i hi => hi) N hNT).trans (by linarith)
    · rw [div_le_iff₀ hν]
      rw [le_div_iff₀ (by positivity)] at t3
      linarith
  refine (hN.and_whp hf hη ((whp_flat hf h.c0 (by positivity : 0 < m/8) h.width).and hf
    (whp_cuts hf h hm Z hZ (by positivity : 0 < m/8) (by linarith) hκ₁))).mono hf ?_
  filter_upwards [hsc] with n hn X hX B hB
  obtain ⟨⟨y,hy,hyν⟩,hflat,hcut⟩ := hX
  obtain ⟨hs,-,-,-⟩ := hn
  have hw := hs.w0
  have hr := hs.r0
  obtain ⟨D,Δ',hD,hΔ',hwΔ,hDz,hDB⟩ := hcut B hB
  have hDv := hD.max.valid
  have hz : HasCuts {s,t} D := by
    intro z hz e he
    obtain ⟨h2,-,h3⟩ := hDv.1.proper e he
    by_cases h01 : 0 < z ∧ z < 1
    · exact hDz z (Finset.mem_filter.mpr ⟨hz,h01⟩) e he
    · rcases Finset.mem_insert.mp hz with h|h
      · right
        have : s ≤ 0 := by by_contra! h'; exact h01 ⟨h ▸ h',h ▸ hst.trans_le h1⟩
        rw [h]; linarith
      · left
        have h := Finset.mem_singleton.mp h
        have : 1 ≤ t := by by_contra! h'; exact h01 ⟨h ▸ h0.trans_lt hst,h ▸ h'⟩
        rw [h]; linarith
  obtain ⟨C,hC,hCs,hr'⟩ := exists_fine hDv hw
  have hs' : Scales a p (w n) Δ' ((n:ℝ)^(2/3:ℝ)) A n :=
    ⟨hs.n0,hs.a0,hs.p0,hs.w0,hs.r0,hs.A0,hΔ',hs.sq,hs.inv,hs.small⟩
  have hP : Pair a p (w n) Δ' X D C := ⟨hD.max,hC,hr'⟩
  let q := fun b : ℝ × ℝ => s ≤ b.1 ∧ b.2 ≤ t
  have hzone : zone D q = Ico s t := zone_cuts hDv.1 hz h0 h1
  have hcap {E : Bins} (hE : Valid (w n) E) {e} (he : e ∈ E) : sampleHeight X e.1 e.2 ≤ 2*U :=
    (hflat.cap hf hw hUb (hE.1.proper e he).1 (hE.1.proper e he).2.2 (hE.2 e he)).trans (by linarith)
  have g1 := fit_mid (q := q) (κ := κ) (M := 2*U) hs' hP (by positivity) (by
    intro b hb hqb e he
    have hec := (Finset.mem_filter.mp he).1
    obtain ⟨h2,h3,h4⟩ := hDv.1.proper b hb
    have h5 := abs_le.mp (hflat.near (x := b.1) hf hw h2 h4 (hDv.2 b hb)
      fun x hx => hD.osc b hb x hx b.1 ⟨le_rfl,h3.le⟩)
    have h6 := hmf b.1 ⟨hqb.1,h3.le.trans hqb.2⟩
    exact ⟨hcap hC hec,hsq _ ⟨height_nonneg hw hC hec,hcap hC hec⟩ _ ⟨by linarith,hcap hDv hb⟩⟩)
  have g2 := fine_zone (q := q) hf hw hDv.1 hC hr' hCs hy (by
    intro b hb hqb e he
    obtain ⟨hec,h2,h3⟩ := Finset.mem_filter.mp he
    obtain ⟨h4,h5,h6⟩ := hC.1.proper e hec
    have h7 : (slot (w n) e:ℝ)*w n ≤ e.1 :=
      (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg h4 hw.le))
    have h8 : e.1 < ((slot (w n) e:ℝ)+1)*w n := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
    exact ⟨by linarith [hqb.1],by linarith [hqb.2]⟩)
  rw [hzone] at g1 g2
  have hvol : volume.real (Ico s t) = t-s := by simp [hst.le]
  rw [hvol] at g1
  have hS01 : Ico s t ⊆ Ico 0 1 := Ico_subset_Ico h0 h1
  set r := (n:ℝ)^(2/3:ℝ)
  have k1 : r*(∫ x in Ico s t, (histogram X C x-histogram X D x)^2) ≤ ν := by
    have h2 : A*(p*(2*U)^a*(t-s)+w n*Δ') ≤ A*(p*(2*U)^a+1)*θ := by
      have h3 : p*(2*U)^a*(t-s) ≤ p*(2*U)^a*θ := by gcongr
      have h4 := hwΔ.trans (min_le_right _ _)
      have := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hA.le
      linarith
    have h5 : G*θ ≤ ν := by rw [mul_comm]; exact (le_div_iff₀ hG).mp t2
    have h6 : A*(p*(2*U)^a+1)*θ = κ*(G*θ) := by unfold G; field_simp
    rw [h6] at h2
    exact (le_of_mul_le_mul_left (g1.trans h2) hκ).trans h5
  have k2 : r*(∫ x in Ico s t, (ext f x-histogram X C x)^2) ≤ 2*ν := by
    have e1 : (∫ x in Ico s t, (ext f x-histogram X C x)^2) =
        ∫ x in Ico s t, (histogram X C x-ext f x)^2 := by congr 1; ext x; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left g2 hr
    have h3 := hen s t h0 hst.le h1 (hsθ.trans t1)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4*(r*w n^2))
    have h5 : 4*(r*w n^2)*(ν/(4*A)) ≤ 4*A*(ν/(4*A)) := by gcongr; exact hs.sq
    have h6 : 4*A*(ν/(4*A)) = ν := by field_simp
    linarith
  have k3 : r*(∫ x in Ico s t, (histogram X D x-histogram X B x)^2) ≤ ν :=
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (patch_ints (X := X) hf hB.valid.1 hDv.1 (inter_subset_left : big f m ⊆ Ico 0 1)).2
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall (patch_big h0 h1 hmf))) hr).trans
      (hDB.trans (min_le_left _ _))
  have l1 := patch_tri (X := X) hf hDv.1 hC.1 hr measurableSet_Ico hS01 one_pos
  have l2 := patch_tri (X := X) hf hB.valid.1 hDv.1 hr measurableSet_Ico hS01 one_pos
  have : ν = ε/40 := rfl
  linarith

end OracleCount.WidthPower

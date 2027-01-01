module
public import WidthPower.Noise
import Mathlib.Tactic

/-! Bounds that hold on the whole interval, and small oscillation of the density on every
selected bin. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {a p w Δ r A H M ε : ℝ} {f : ℝ → ℝ}

/-- The size of the tolerance: O(1/w) for a at most one, O(w^(a-2)) above one. -/
def Tol (a w Δ A : ℝ) : Prop := (a ≤ 1 → w*Δ ≤ A) ∧ (1 < a → Δ ≤ A*w^(a-2))

/-- The squared distance between a near-maximiser and its refinement has the right order. -/
theorem crude_gap (a p A H : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (hA : 0 ≤ A) (hH : 0 < H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {w Δ r : ℝ},
      Scales a p w Δ r A n → w ≤ 1 → Tol a w Δ A → HeightCap X w H → Pair a p w Δ X B C →
      r*(∫ x in Ico (0:ℝ) 1, (histogram X C x-histogram X B x)^2) ≤ K := by
  have hk := devC_pos a
  refine ⟨A*(p*(2*H)+(2*H)^(1-a)*A)/devC a +
    (2/devC a*(A*(p*((2:ℝ)^a*H+1))+A^2) + A),by positivity,?_⟩
  intro n X B C w Δ r hs hw1 htol hcap h
  have hw := hs.w0
  have hBh (b) (hb : b ∈ B) : sampleHeight X b.1 b.2 ≤ H :=
    hcap _ _ (h.max.valid.1.proper b hb).1 (h.max.valid.1.proper b hb).2.2 (h.max.valid.2 b hb)
  have hCh (b) (hb : b ∈ C) : sampleHeight X b.1 b.2 ≤ H :=
    hcap _ _ (h.fine.1.proper b hb).1 (h.fine.1.proper b hb).2.2 (h.fine.2 b hb)
  rw [← zone_true h.max.valid.1]
  rcases le_or_gt a 1 with ha1|ha1
  · have hl := fit_low (q := fun _ => True) hs h ha1 hH (fun b hb _ => ⟨hBh b hb,fun e he =>
      hCh e (Finset.mem_filter.mp he).1⟩)
    have h1 : A*(p*(2*H)+(2*H)^(1-a)*(w*Δ)) ≤ A*(p*(2*H)+(2*H)^(1-a)*A) := by
      gcongr; exact htol.1 ha1
    have h2 := (le_div_iff₀' hk).mpr (hl.trans h1)
    refine h2.trans (le_add_of_nonneg_right (by positivity))
  · have hl := fit_high (q := fun _ => True) hs h ha1.le hH.le le_rfl (htol.2 ha1)
      (fun b hb _ => hBh b hb)
    simp only [one_mul,one_rpow,mul_one] at hl
    let I := ∫ x in zone B (fun _ => True), if w ≤ histogram X C x+histogram X B x then
      (histogram X C x-histogram X B x)^2 else 0
    have h1 : r*I ≤ 2/devC a*(A*(p*((2:ℝ)^a*H+1))+A^2) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hk]
      have : A*(p*((2:ℝ)^a*H+w)) ≤ A*(p*((2:ℝ)^a*H+1)) := by gcongr
      change devC a/2*(r*I) ≤ _ at hl
      linarith
    have h2 : (∫ x in zone B (fun _ => True), (histogram X C x-histogram X B x)^2) ≤ I+w^2 := by
      have i1 := pair_zone (q := fun _ => True) h fun u g => (u-g)^2
      have i2 := pair_zone (q := fun _ => True) h fun u g => if w ≤ u+g then (u-g)^2 else 0
      have hfin : volume (zone B fun _ => True) ≠ ⊤ := by rw [zone_true h.max.valid.1]; simp
      have i3 : IntegrableOn (fun _ : ℝ => w^2) (zone B fun _ => True) := integrableOn_const hfin
      have := setIntegral_mono_on i1 (i2.add i3) (zone_meas _ _) (fun x hx => by
        have hx' := zone_sub h.max.valid.1 hx
        obtain ⟨b,hb,-,hxb⟩ := hx
        obtain ⟨e,he,hxe⟩ := h.fine.1.covers x hx'
        have h1 := (height_nonneg (X := X) hw h.fine he).trans_eq (h.fine.1.histogram_eq X he hxe).symm
        have h2 := (height_nonneg (X := X) hw h.max.valid hb).trans_eq
          (h.max.valid.1.histogram_eq X hb hxb).symm
        simp only [Pi.add_apply]
        split_ifs <;> nlinarith [mul_nonneg h1 h2])
      rw [integral_add' i2 i3,setIntegral_const,zone_true h.max.valid.1] at this
      rw [zone_true h.max.valid.1]
      unfold I
      rw [zone_true h.max.valid.1]
      simpa using this
    have h3 := mul_le_mul_of_nonneg_left h2 hs.r0
    have h4 := hs.sq
    have h5 : 0 ≤ A*(p*(2*H)+(2*H)^(1-a)*A)/devC a := by positivity
    linarith

/-- The histogram loss as an integral over [0,1). -/
theorem loss_Ico (hf : H1Density f) (X : Fin n → ℝ) (B : Bins) :
    histLoss f X B = ∫ x in Ico (0:ℝ) 1, (histogram X B x-ext f x)^2 := by
  rw [histLoss_ext,histLoss,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc]

theorem loss_int (hf : H1Density f) (hB : FreePartition B) (X : Fin n → ℝ) :
    IntegrableOn (fun x => (histogram X B x-ext f x)^2) (Ico 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
    (hB.integrate X (fun c x => (c-ext f x)^2)
      (fun c => (continuous_const.sub hf.dens.cont).pow 2)).1

/-- Triangle inequality on a measurable subset. -/
theorem loss_tri (hf : H1Density f) {D : Bins} (hB : FreePartition B) (hD : FreePartition D)
    (X : Fin n → ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hS' : S ⊆ Ico 0 1) :
    (∫ x in S, (histogram X B x-ext f x)^2) ≤ 2*(∫ x in S, (histogram X D x-ext f x)^2) +
      2*∫ x in S, (histogram X D x-histogram X B x)^2 := by
  have i1 := (loss_int hf hB X).mono_set hS'
  have i2 := (loss_int hf hD X).mono_set hS'
  have i3 : IntegrableOn (fun x => (histogram X D x-histogram X B x)^2) S :=
    ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
      (boundary_dist_int hD hB X)).mono_set hS'
  have := setIntegral_mono_on i1 ((i2.const_mul 2).add (i3.const_mul 2)) hS (fun x _ => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg ((histogram X D x-ext f x)+(histogram X D x-histogram X B x))])
  rw [integral_add' (i2.const_mul 2) (i3.const_mul 2),integral_const_mul,integral_const_mul] at this
  exact this

/-- The whole loss of a near-maximiser. -/
theorem crude_loss (hf : H1Density f) (hs : Scales a p w Δ r A n) {K y : ℝ}
    (hB : NearMax w Δ (Extreme.Fast.criterion a p X) B)
    (hK : ∀ C, Pair a p w Δ X B C →
      r*(∫ x in Ico (0:ℝ) 1, (histogram X C x-histogram X B x)^2) ≤ K)
    (hy : ∀ C : Bins, Valid w C → (∀ e ∈ C, e.2-e.1 ≤ 2*w) →
      (∑ e ∈ C, massErr (ext f) X e.1 e.2^2/(e.2-e.1)) ≤ y) :
    r*histLoss f X B ≤ 8*A*h1Energy f + 2*r*y + 2*K := by
  obtain ⟨C,hC,hfine,hr⟩ := exists_fine hB.valid hs.w0
  have h1 := fine_risk hf.dens hC hs.w0 hfine X
  have h0 : ise (ext f) X C = histLoss f X C := by
    rw [histLoss_ext,hC.1.histLoss_cont X hf.dens.cont]; rfl
  rw [h0,loss_Ico hf] at h1
  have h2 := loss_tri hf hB.valid.1 hC.1 X measurableSet_Ico le_rfl
  rw [← loss_Ico hf] at h2
  have h3 := hK C ⟨hB,hC,hr⟩
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right (hy C hC hfine) _)) zero_le_two) _)) hs.r0
  have h5 := mul_le_mul_of_nonneg_right hs.sq (energy_nonneg ((Ioc (0:ℝ) 1).indicator (deriv f)))
  unfold h1Energy
  nlinarith

/-- The density varies by at most ε on every bin. -/
def Osc (f : ℝ → ℝ) (ε : ℝ) (B : Bins) : Prop :=
  ∀ b ∈ B, ∀ x ∈ Icc b.1 b.2, ∀ y ∈ Icc b.1 b.2, |ext f x-ext f y| ≤ ε

theorem Osc.mono (h : Osc f ε B) (hr : Refines C B) : Osc f ε C := by
  intro e he x hx y hy
  obtain ⟨b,hb,h1,h2⟩ := hr e he
  exact h b hb x ⟨h1.trans hx.1,hx.2.trans h2⟩ y ⟨h1.trans hy.1,hy.2.trans h2⟩

theorem ext_uniform (hf : H1Density f) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x y, |x-y| ≤ δ → |ext f x-ext f y| ≤ ε := by
  have hu : UniformContinuous (ext f) := by
    have h1 : UniformContinuousOn (ext f) (Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf.dens.cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at h1
    rw [Metric.uniformContinuous_iff]
    intro e he
    obtain ⟨d,hd,h⟩ := h1 e he
    refine ⟨d,hd,fun {x y} hxy => ?_⟩
    have hc (x : ℝ) : ext f x = ext f (max 0 (min x 1)) := by rw [ext_eq (clip_mem x)]; rfl
    rw [hc x,hc y]
    refine h _ (clip_mem x) _ (clip_mem y) (lt_of_le_of_lt ?_ hxy)
    rw [Real.dist_eq,Real.dist_eq]
    have h1 := abs_max_sub_max_le_max 0 (min x 1) 0 (min y 1)
    have h2 := abs_min_sub_min_le_max x 1 y 1
    simp only [sub_self,abs_zero] at h1 h2
    exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le le_rfl (abs_nonneg _))))
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨min (d/2) 1,by positivity,min_le_right _ _,fun x y hxy => ?_⟩
  exact (h (by rw [Real.dist_eq]; linarith [min_le_left (d/2) 1])).le

/-- A small loss forces a small oscillation on every bin. -/
theorem osc_of_loss (hf : H1Density f) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} {X : Fin n → ℝ} {B : Bins}, FreePartition B →
      histLoss f X B ≤ κ → Osc f ε B := by
  obtain ⟨δ,hδ,-,hu⟩ := ext_uniform hf (by positivity : 0 < ε/8)
  refine ⟨δ/2*(ε/4)^2/2,by positivity,?_⟩
  intro n X B hB hloss b hb x hx y hy
  by_contra! hxy
  obtain ⟨h0,hlt,h1⟩ := hB.proper b hb
  let g := sampleHeight X b.1 b.2
  have hwide : δ < b.2-b.1 := by
    by_contra! h
    have := hu x y (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)
    linarith
  obtain ⟨z,hz,hzg⟩ : ∃ z ∈ Icc b.1 b.2, ε/2 < |ext f z-g| := by
    by_contra! h
    have := abs_sub_le (ext f x) g (ext f y)
    rw [abs_sub_comm g] at this
    linarith [h x hx,h y hy]
  obtain ⟨l,hl1,hl2,hl3,hl4⟩ : ∃ l, b.1 ≤ l ∧ l+δ/2 ≤ b.2 ∧ l ≤ z ∧ z ≤ l+δ/2 := by
    rcases le_total (z+δ/2) b.2 with h|h
    · exact ⟨z,hz.1,h,le_rfl,by linarith⟩
    · exact ⟨z-δ/2,by linarith,by linarith [hz.2],by linarith,by linarith⟩
  have hsub : Ico l (l+δ/2) ⊆ Ico 0 1 := Ico_subset_Ico (h0.trans hl1) (hl2.trans h1)
  have h2 : ∫ _x in Ico l (l+δ/2), (ε/4)^2 ≤ ∫ x in Ico l (l+δ/2), (histogram X B x-ext f x)^2 := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) ((loss_int hf hB X).mono_set hsub)
      measurableSet_Ico fun t ht => ?_
    rw [hB.histogram_eq X hb ⟨hl1.trans ht.1,ht.2.trans_le hl2⟩]
    change (ε/4)^2 ≤ (g-ext f t)^2
    have h3 := hu z t (abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    have h4 := abs_sub_le (ext f z) (ext f t) g
    rw [← sq_abs (g-ext f t),abs_sub_comm g]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 := setIntegral_mono_set (loss_int hf hB X) (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall hsub)
  rw [← loss_Ico hf] at h3
  rw [setIntegral_const,smul_eq_mul] at h2
  have h4 : volume.real (Ico l (l+δ/2)) = δ/2 := by simp; positivity
  rw [h4] at h2
  have : 0 < δ/2*(ε/4)^2 := by positivity
  linarith

end OracleCount.WidthPower

module
public import WidthPower.Low
import Mathlib.Tactic

/-! The loss where the density is small, for all near-maximisers at once. No positivity is used. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w Δ : ℕ → ℝ} {a p c ε η : ℝ}

theorem ev_low (hf : H1Density f) (h : Regime a p c w Δ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧
      Ev f η (fun n X => ∀ B, NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) B →
        (n:ℝ)^(2/3:ℝ)*(∫ x in Ico 0 1 ∩ {x | ext f x < τ}, (ext f x-histogram X B x)^2) ≤ ε) := by
  classical
  obtain ⟨A,hA,hsc⟩ := h.scales
  obtain ⟨ν₀,hν₀,hgap⟩ := low_gap a p A h.p0 hA (by positivity : 0 < ε/4)
  obtain ⟨K₀,hK₀,hnoise⟩ := noise_tail hf h.c0 h.width
  let ν := min ν₀ (ε/4)
  have hν : 0 < ν := by unfold ν; positivity
  have n1 : ν ≤ ν₀ := min_le_left _ _
  have n2 : ν ≤ ε/4 := min_le_right _ _
  have hgi := (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp (hf.dens.sq 0 1)
  obtain ⟨τ₁,hτ₁,he1⟩ := thin_set hf hgi (fun _ => sq_nonneg _) (by positivity : 0 < ν/(8*A))
  obtain ⟨τ₂,hτ₂,he2⟩ := thin_set hf (φ := fun _ => 1) (integrableOn_const (by simp))
    (fun _ => zero_le_one) hν
  let τ := min (min τ₁ τ₂/2) (min (ν/3) (η*(ν/2)/(12*K₀)))
  have hτ : 0 < τ := by unfold τ; positivity
  have t0 : τ ≤ min τ₁ τ₂/2 := min_le_left _ _
  have t1 : 2*τ ≤ τ₁ := by linarith [min_le_left τ₁ τ₂]
  have t2 : 2*τ ≤ τ₂ := by linarith [min_le_right τ₁ τ₂]
  have t3 : τ ≤ ν/3 := (min_le_right _ _).trans (min_le_left _ _)
  have t4 : τ ≤ η*(ν/2)/(12*K₀) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ,hτ,?_⟩
  have hτ8 : 0 < τ/8 := by positivity
  let T := fun n => {i : ℕ | ∀ x ∈ Icc (lo (w n) i) (hi (w n) i), ext f x ≤ 3*τ}
  have hN : Ev f (η/2) (fun n X => ∃ y, NoiseBound f (w n) (T n) X y ∧ (n:ℝ)^(2/3:ℝ)*y ≤ ν/2) := by
    filter_upwards [hnoise,h.pos,h.width_zero.eventually_le_const one_pos] with n h2 h3 h4
    refine (h2 (3*τ) 2 (ν/2) (by positivity) zero_le_two (by positivity) (T n)
      (fun i hi => hi) fun N hNT => (few_all h3 (T n) N hNT).trans (by linarith)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at t4
    linarith
  refine (hN.and_whp hf hη ((whp_flat hf h.c0 hτ8 h.width).and hf (whp_osc hf h hτ8))).mono hf ?_
  filter_upwards [hsc,h.slow hf hτ8,h.width_zero.eventually_le_const hν,
    h.tol_zero.eventually_le_const hν] with n hn hsl hwν hΔν X hX B hB
  obtain ⟨⟨y,hy,hyν⟩,hflat,hosc⟩ := hX
  obtain ⟨hs,-,htol,-⟩ := hn
  have hw := hs.w0
  have hr := hs.r0
  have hO := (hosc B hB).osc
  have hBv := hB.valid
  obtain ⟨C,hC,hCs,hr'⟩ := exists_fine hBv hw
  have hP : Pair a p (w n) (Δ n) X B C := ⟨hB,hC,hr'⟩
  let q := fun b : ℝ × ℝ => ∃ x ∈ Icc b.1 b.2, ext f x < τ
  have hlow (b) (hb : b ∈ B) (hqb : q b) (x) (hx : x ∈ Icc b.1 b.2) : ext f x ≤ 9/8*τ := by
    obtain ⟨x₀,hx₀,h0⟩ := hqb
    have := (abs_le.mp (hO b hb x hx x₀ hx₀)).2
    linarith
  have hhB (b) (hb : b ∈ B) (hqb : q b) : sampleHeight X b.1 b.2 ≤ 3*τ := by
    obtain ⟨h2,h3,h4⟩ := hBv.1.proper b hb
    have h5 := (abs_le.mp (hflat.near (x := b.1) hf hw h2 h4 (hBv.2 b hb)
      fun x hx => hO b hb x hx b.1 ⟨le_rfl,h3.le⟩)).2
    linarith [hlow b hb hqb b.1 ⟨le_rfl,h3.le⟩]
  have hhC (b) (hb : b ∈ B) (hqb : q b) (e) (he : e ∈ children C b) :
      sampleHeight X e.1 e.2 ≤ 3*τ := by
    obtain ⟨hec,h6,h7⟩ := Finset.mem_filter.mp he
    obtain ⟨h2,h3,h4⟩ := hC.1.proper e hec
    have h5 := (abs_le.mp (hflat.near (x := e.1) hf hw h2 h4 (hC.2 e hec)
      fun x hx => (hO.mono hr') e hec x hx e.1 ⟨le_rfl,h3.le⟩)).2
    linarith [hlow b hb hqb e.1 ⟨h6,h3.le.trans h7⟩]
  have hzm := zone_meas B q
  have hz01 := zone_sub (q := q) hBv.1
  have hzl (x) (hx : x ∈ zone B q) : ext f x ≤ 2*τ := by
    obtain ⟨b,hb,hqb,hxb⟩ := hx
    linarith [hlow b hb hqb x (Ico_subset_Icc_self hxb)]
  set r := (n:ℝ)^(2/3:ℝ)
  have k1 : r*(∫ x in zone B q, (histogram X C x-ext f x)^2) ≤ ν := by
    have g := fine_zone (q := q) hf hw hBv.1 hC hr' hCs hy (by
      intro b hb hqb e he x hx
      obtain ⟨hec,h6,h7⟩ := Finset.mem_filter.mp he
      obtain ⟨h2,h3,h4⟩ := hC.1.proper e hec
      obtain ⟨h8,h9⟩ := slot_window hw hC hCs hec
      obtain ⟨-,-,-,h10⟩ := lo_hi hw (slot (w n) e)
      have h11 := (abs_le.mp (hsl x e.1 (abs_le.mpr
        ⟨by linarith [hx.1],by linarith [hx.2]⟩))).2
      linarith [hlow b hb hqb e.1 ⟨h6,h3.le.trans h7⟩])
    have g1 := (energy_low hf hzm hz01 fun x hx => (hzl x hx).trans t1).trans he1
    have g2 := mul_le_mul_of_nonneg_left g hr
    have g3 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ 4*(r*w n^2))
    have g4 : 4*(r*w n^2)*(ν/(8*A)) ≤ 4*A*(ν/(8*A)) := by gcongr; exact hs.sq
    have g5 : 4*A*(ν/(8*A)) = ν/2 := by field_simp; norm_num
    linarith
  have hvol : volume.real (zone B q ∩ {x | ext f x ≠ 0}) ≤ ν := by
    simp only [setIntegral_const,smul_eq_mul,mul_one] at he2
    refine (measureReal_mono ?_ ((measure_mono inter_subset_left).trans_lt
      (by simp : volume (Ico (0:ℝ) 1) < ⊤)).ne).trans he2
    exact fun x hx => ⟨hz01 hx.1,hx.2,(hzl x hx.1).trans t2⟩
  have k2 := hgap hf.dens.cont hs hP (by positivity : 0 < 3*τ) (by linarith) (hwν.trans n1)
    (hΔν.trans n1) htol.2 (fun b hb hqb => ⟨hhB b hb hqb,hhC b hb hqb⟩) (hvol.trans n1) (k1.trans n1)
  have k3 := patch_tri (X := X) hf hBv.1 hC.1 hr hzm hz01 one_pos
  have e1 : (∫ x in zone B q, (ext f x-histogram X C x)^2) =
      ∫ x in zone B q, (histogram X C x-ext f x)^2 := by congr 1; ext x; ring
  rw [e1] at k3
  have hsub : Ico (0:ℝ) 1 ∩ {x | ext f x < τ} ⊆ zone B q := by
    rintro x ⟨hx,hxτ⟩
    obtain ⟨b,hb,hxb⟩ := hBv.1.covers x hx
    exact ⟨b,hb,⟨x,Ico_subset_Icc_self hxb,hxτ⟩,hxb⟩
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (patch_ints (X := X) hf hBv.1 hBv.1 hz01).1 (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall hsub)) hr).trans ?_
  linarith

end OracleCount.WidthPower

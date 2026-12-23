module

public import H1Counts.Lower

/-! Existence of the setup at a Lebesgue point, and the lower bound. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
open H1Counts (Near)
variable {f g : ℝ → ℝ}

theorem exists_wide {a hi H : ℝ} (ha : a ≠ 0) (hh : 1 ≤ hi) (hH : 1 ≤ H) :
    ∃ L, Wide a hi H L ∧ hi ≤ L := by
  have ha' := abs_pos.mpr ha
  let L := hi + 32*H*hi^2/|a|
  have h0 : 0 < 32*H*hi^2/|a| := by positivity
  have h1 : 32*H*hi^2 ≤ |a| * L := by
    have : |a| * L = |a| * hi + 32*H*hi^2 := by unfold L; field_simp
    rw [this]; have : 0 ≤ |a| * hi := by positivity
    linarith
  have hL : 1 ≤ L := by unfold L; linarith
  refine ⟨L, ⟨ha, hL, hh, hH, ?_, ?_⟩, by unfold L; linarith⟩
  · have : 16*hi^2*1 ≤ 32*hi^2*H := by nlinarith [sq_nonneg hi]
    linarith
  · refine h1.trans ?_
    have : L ≤ L^2 := by nlinarith
    gcongr

/-- **Lower bound with high probability.** -/
theorem Dens.lower (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c > 0, ∀ δ' > 0, ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E, ∃ ε > 0, ∀ P, Near f X P ε →
        c*(n:ℝ)^(2/3:ℝ) ≤ occupied X P := by
  obtain ⟨x₀, hx⟩ := hD.exists_good hne
  set a := g x₀ with ha
  have ha0 : a ≠ 0 := hx.slope
  have ha' := abs_pos.mpr ha0
  have hf0 := hx.pos
  let lo := f x₀/2
  let hi := 1 + 2*f x₀
  have hlo : 0 < lo := by positivity
  have hhi1 : 1 ≤ hi := by unfold hi; linarith
  have hhi : 0 < hi := by linarith
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuous_iff.mp hD.cont x₀ (f x₀/2) (by positivity)
  obtain ⟨A₀, η, β, δ₁, hA₀, hη, hβ, hδ₁, hblock⟩ := block_off
  obtain ⟨L, hwide, hL⟩ := exists_wide (H := A₀+130+1) ha0 hhi1 (by linarith)
  have hL1 := hwide.one
  let V := 2*a^2*((8*L+2)/lo) + 2
  obtain ⟨d, ρ, γ, κ, hpar, hκ⟩ := exists_par (V := V) hwide hlo hL hη (by positivity)
  have hd := hpar.hd
  obtain ⟨q₀, N₀, hq₀, hlaw⟩ := hblock L d γ (by linarith) hd hpar.hd1 hpar.hγ
  let q := min q₀ 1
  let δ := min δ₁ 1
  have hq : 0 < q := lt_min hq₀ one_pos
  have hδ : 0 < δ := lt_min hδ₁ one_pos
  let W := 2*(8*L+2*(8*L+2*d))
  have hW : 0 < W := by positivity
  let θ' := q*lo/(256*W)
  have hθ' : 0 < θ' := by positivity
  let K := hi/(δ*d)*(32/|a|) + 1
  have hK : 0 < K := by positivity
  let t := min 1 (min (|a|/8) (θ'/K))
  have ht : 0 < t := by positivity
  obtain ⟨δ₂, hδ₂, hmean⟩ := hx.mean hD (sq_pos_of_pos ht)
  -- the interval
  let r := min (min δ₀ δ₂) (min x₀ (1-x₀))/2
  have hx1 := hx.mem
  have hr : 0 < r := by
    have := sub_pos.mpr hx1.2; have := hx1.1; positivity
  have r1 : r < δ₀ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    unfold r; linarith
  have r2 : r < δ₂ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    unfold r; linarith
  have r3 : r ≤ x₀ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ x₀ := (min_le_right _ _).trans (min_le_left _ _)
    unfold r; linarith [hx1.1]
  have r4 : r ≤ 1-x₀ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ 1-x₀ := (min_le_right _ _).trans (min_le_right _ _)
    unfold r; linarith [hx1.2]
  let A := x₀-r
  let B := x₀+r
  have hAB : A < B := by unfold A B; linarith
  have hsp : Spot f lo hi A B := by
    have hb (x) (h : x ∈ Icc A B) : |f x - f x₀| < f x₀/2 := by
      have := hcont x (by
        rw [Real.dist_eq, abs_lt]
        have h1 := h.1; have h2 := h.2
        unfold A at h1; unfold B at h2
        constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨by unfold A; linarith, hAB, by unfold B; linarith, hlo, fun x h => ?_, fun x h => ?_⟩
    · have := (abs_lt.mp (hb x h)).1; unfold lo; linarith
    · have := (abs_lt.mp (hb x h)).2; unfold hi; linarith
  have hsq : (∫ x in A..B, (g x - a)^2) ≤ t^2*(B-A) :=
    hmean A B (by unfold A; linarith) (by unfold B; linarith) (by unfold A; linarith)
      (by unfold B; linarith)
  have habs : (∫ x in A..B, |g x - a|) ≤ t*(B-A) := by
    have h1 := integral_cauchy hAB (hD.dev_int a A B) (by
      simp only [sq_abs]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB.le).mpr
        ((win_int hD hAB.le).mono_set Ioc_subset_Icc_self))
    simp only [sq_abs] at h1
    refine abs_le_of_sq_le_sq' (h1.trans ?_) (by have := sub_pos.mpr hAB; positivity) |>.2
    calc _ ≤ (B-A)*(t^2*(B-A)) := mul_le_mul_of_nonneg_left hsq (sub_pos.mpr hAB).le
      _ = _ := by ring
  obtain ⟨O, hO, hcalm, hvol⟩ := hD.exists_calm ha0 hAB.le
  obtain ⟨c₀, hc₀, hins⟩ := inside_of_cheap hD hsp (a := a) (by
    have h1 : t ≤ |a|/8 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hAB).le
    have h3 : 0 < |a| * (B-A) := mul_pos ha' (sub_pos.mpr hAB)
    linarith)
  have hS : Setup f g a lo hi A B A₀ L d ρ γ V κ η β δ q (2*hi + 4*(lo*η^2)/β) W
      (prim f (B-(B-A)/4) - prim f (A+(B-A)/4)) c₀ O := by
    refine ⟨hsp, hcalm, hO, hpar, rfl, hA₀, hκ, hβ, hδ, min_le_right _ _, hq, min_le_right _ _,
      rfl, rfl, rfl, hc₀, hins, ?_⟩
    have hw := sub_pos.mpr hAB
    have h1 := (hsp.time hD.cont zero_le_one (show A ≤ A+(B-A)/4 by linarith)
      (show A+(B-A)/4 ≤ B-(B-A)/4 by linarith) (by linarith)).1
    have h2 : lo*((B-A)/2) ≤ prim f (B-(B-A)/4) - prim f (A+(B-A)/4) := by
      rw [one_mul, one_mul, one_mul] at h1; linarith
    have h3 : volume.real (O ∩ Icc A B) ≤ 32/|a| * (t*(B-A)) := by
      have hI : 0 ≤ ∫ x in A..B, |g x - a| :=
        intervalIntegral.integral_nonneg_of_forall hAB.le fun _ => abs_nonneg _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left habs (by positivity))
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono inter_subset_left).trans hvol)
    have h4 : t^2 ≤ t := by nlinarith [min_le_left 1 (min (|a|/8) (θ'/K))]
    have h5 : t*K ≤ θ' := (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_right _ _))
    calc _ ≤ hi/(δ*d)*(32/|a| * (t*(B-A))) + t*(B-A) := by
          refine add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) (hsq.trans ?_)
          gcongr
      _ = t*K*(B-A) := by unfold K; ring
      _ ≤ θ'*(B-A) := by gcongr
      _ = q/(128*W)*(lo*((B-A)/2)) := by unfold θ'; field_simp; norm_num
      _ ≤ q/(128*W)*(prim f (B-(B-A)/4) - prim f (A+(B-A)/4)) := by gcongr
      _ = _ := by ring
  refine hS.probability hD (N₀ := N₀) fun n T R p h1 h2 h3 h4 h5 h6 D hDs => ?_
  obtain ⟨E, e1, e2, e3⟩ := hlaw n T R p h1 h2 h3 h4 h5 h6 D
    ⟨hDs.meas, hDs.weight, hDs.small.trans (min_le_left _ _)⟩
  exact ⟨E, e1, (min_le_left _ _).trans e2, e3⟩

end OracleCount

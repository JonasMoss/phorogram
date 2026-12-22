module

public import Count.Margins
public import Count.SignMoments

/-! Simultaneous robust crossings of all small curves on the unit interval. -/

open MeasureTheory Set Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

universe v

private lemma crossing_failure :
    12 * exp (-16) + 12 * exp (-16) + 4 * exp (-16) ≤ (1:ℝ)/512 := by
  have hhalf : exp (-1) ≤ (1/2:ℝ) := by
    rw [exp_neg, ← one_div, one_div_le_one_div (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1:ℝ)]
  have h := pow_le_pow_left₀ (exp_pos _).le hhalf 16
  rw [← exp_natCast_mul, show ((16:ℕ):ℝ)*(-1) = -16 by norm_num] at h
  linarith only [h]

private lemma crossing_probability {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E G W : Set Ω}
    (he : MeasurableSet E) (hg : MeasurableSet G) (hw : MeasurableSet W)
    (hp : 1/256 ≤ P.real E) (hq : P.real Gᶜ ≤ 12*exp (-16) + 12*exp (-16))
    (hr : P.real Wᶜ ≤ 4*exp (-16)) :
    1/512 ≤ P.real (E ∩ G ∩ W) := by
  have h := measureReal_union_le (μ := P) (E ∩ G)ᶜ Wᶜ
  rw [← compl_inter, measureReal_compl ((he.inter hg).inter hw), compl_inter, probReal_univ] at h
  have h' := measureReal_union_le (μ := P) Eᶜ Gᶜ
  rw [measureReal_compl he, probReal_univ] at h'
  linarith only [h,h',hp,hq,hr,crossing_failure]

private lemma crossing_scale {θ : ℝ} (ht : 0 < θ) :
    ∃ l : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, C * width (J+l) = width J ∧
      ∀ ε : ℝ, width J ≤ 2*ε → width (J+l) ≤ θ*ε/4 := by
  obtain ⟨l,hl⟩ : ∃ l : ℕ, width l < θ/8 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually_lt_const (show 0 < θ/8 by positivity)).exists
  refine ⟨l, 1 / width l, (le_div_iff₀ (width_pos _)).mpr ?_, fun J => ?_⟩
  · rw [one_mul]
    exact (width_anti.antitone (Nat.zero_le l)).trans_eq (by simp [width])
  rw [show width (J+l) = width J * width l by rw [width,width,width,pow_add]]
  constructor
  · have := width_pos l
    field_simp
  · intro ε he
    linarith only [mul_le_mul_of_nonneg_left hl.le (width_pos J).le,
      mul_le_mul_of_nonneg_right he ht.le]

/-- Lemma 2. All constants precede the probability space and jump size.
The event has probability at least 1/512 and controls the whole curve class.
The separate bounds on amplitude and energy allow a larger class than the
sum constraint in the paper. -/
theorem robust_crossings :
    ∃ η β ε₀ : ℝ, 0 < η ∧ 0 < β ∧ 0 < ε₀ ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ε : ℝ} {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ 1/512 ≤ P.real G ∧
      ∀ w ∈ G, (∀ t ∈ Icc (0:ℝ) 1, |postState ε (τ w) t| ≤ 129) ∧
        ∀ u, HasEnergyOn u 0 1 (η^2) → (∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ η) →
          β / ε ≤ ((crossings ε β (τ w) u).card : ℝ) := by
  let B := tubeFactor * (16:ℝ)^12
  have hB : 0 < B := mul_pos (zero_lt_one.trans_le tubeFactor_ge) (by norm_num)
  let θ := min (1/8:ℝ) ((1/32)/(4*B))
  have ht : 0 < θ := lt_min (by norm_num) (by positivity)
  have ht' : θ ≤ 1/4 := (min_le_left _ _).trans (by norm_num)
  have hbudget : 4*B*θ ≤ 1/32 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*B)).mp (min_le_right _ _)
  obtain ⟨l,C,hC,hscale⟩ := crossing_scale ht
  have hy : (1:ℝ) ≤ 16 := by norm_num
  obtain ⟨m,hm⟩ := joint_shift_event.{v} l hC hy hy (by norm_num : (0:ℝ) < 1/32)
  let η := min (width m) (1/512)
  let β := min (θ/4) (1/32)
  have hη : 0 < η := lt_min (width_pos _) (by norm_num)
  refine ⟨η,β,min (width m / 2) (1/512),hη,lt_min (by positivity) (by norm_num),
    lt_min (half_pos (width_pos _)) (by norm_num),?_⟩
  intro Ω _ P _ ε τ h hsmall
  obtain ⟨he₀,he₁⟩ := lt_min_iff.mp hsmall
  have he := h.positive
  obtain ⟨J,hJ,hJ'⟩ := covering_radius he h.small
  have hj : m < J+l := by
    have : m < J := by
      by_contra! hn
      linarith only [width_anti.antitone hn,hJ',he₀]
    omega
  obtain ⟨hc,hs⟩ := hscale J
  have hb : |-θ*ε| ≤ C*width (J+l) := by
    rw [abs_mul,abs_neg,abs_of_pos ht, abs_of_pos he,hc]
    exact (mul_le_of_le_one_left he.le (by linarith)).trans hJ
  obtain ⟨G,hg,hq,hG⟩ := hm J (-θ*ε) ε τ hj hJ (hc.symm ▸ hJ) hb h
  obtain ⟨E,he',hp,hE⟩ := h.positive_excursion
  obtain ⟨W,hw,hr,hW⟩ := window_event
    (preState_windowTail he h.measurable h.law h.independent h.times) hy
  refine ⟨E ∩ G ∩ W, (he'.inter hg).inter hw, crossing_probability he' hg hw hp hq hr, ?_⟩
  rintro w ⟨⟨we,wg⟩,ww⟩
  obtain ⟨hτ,hpos⟩ := hE w we
  obtain ⟨htube,hd⟩ := hG w wg
  constructor
  · intro t hmem
    have hz := (hW w ww).global hy h.small (preState_zero hτ) hmem
    rw [postState_eq]
    refine (abs_add_le _ _).trans ?_
    split
    · rw [abs_of_pos he]; linarith only [hz,h.small]
    · rw [abs_zero]; linarith only [hz]
  · intro u hu ha
    have hη' : η ≤ 1/512 := min_le_right _ _
    have hu' := hu.mono le_rfl le_rfl (pow_le_one₀ hη.le (by linarith))
    exact crossings_lower he he₁.le ht ht' hbudget (min_le_left _ _) (min_le_right _ _)
      hη.le hη' (hs ε hJ') hτ hpos hu ha
      (htube u hu' (2*ε) ⟨by linarith,by linarith⟩)
      (hd u hu' (fun t ht => (ha t ht).trans (min_le_left _ _)))

/-- The paper's amplitude plus square-root energy constraint, written
pointwise in t to avoid any convention for an unbounded supremum. -/
theorem robust_crossings_absolute :
    ∃ η β ε₀ : ℝ, 0 < η ∧ 0 < β ∧ 0 < ε₀ ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ε : ℝ} {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ 1/512 ≤ P.real G ∧
      ∀ w ∈ G, (∀ t ∈ Icc (0:ℝ) 1, |postState ε (τ w) t| ≤ 129) ∧
        ∀ u : ℝ → ℝ, AbsolutelyContinuousOnInterval u 0 1 →
        IntervalIntegrable (fun t => deriv u t ^ 2) volume 0 1 →
        (∀ t ∈ Icc (0:ℝ) 1, |u t| + √(∫ x in (0:ℝ)..1, deriv u x ^ 2) ≤ η) →
        β / ε ≤ (((τ w).filter fun t => preState ε (τ w) t - u t < -β*ε ∧
          β*ε < postState ε (τ w) t - u t).card : ℝ) := by
  obtain ⟨η,β,ε₀,hη,hβ,he,hm⟩ := robust_crossings.{v}
  refine ⟨η,β,ε₀,hη,hβ,he,?_⟩
  intro Ω _ P _ ε τ h hsmall
  obtain ⟨G,hg,hp,hG⟩ := hm h hsmall
  refine ⟨G,hg,hp,fun w hw => ⟨(hG w hw).1,?_⟩⟩
  intro u hu hi ha
  apply (hG w hw).2 u
  · apply HasEnergyOn.of_absolute zero_le_one hu hi
    exact (Real.sqrt_le_iff.mp ((le_add_of_nonneg_left (abs_nonneg (u 0))).trans
      (ha 0 (left_mem_Icc.mpr zero_le_one)))).2
  · exact fun t ht => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (ha t ht)

end OracleCount

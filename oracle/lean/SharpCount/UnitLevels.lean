module

public import SharpCount.UnitRounding

/-! Lemma 5, steps 2 to 4 together. On one event of large probability, the number of up-crossings
of every curve u + h with |h| at most a quarter of a coarse scale is close to one and the same
coarse quantity. This holds with and without robustness, and with any fixed weight D. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {ε C y θ B b δ : ℝ} {s : Finset ℝ} {u : ℝ → ℝ} {D : Set ℝ} {J l m : ℕ}

theorem ind_univ : ind (univ : Set ℝ) = fun _ => 1 := by funext t; simp [ind]

theorem weight_univ : Weight (ind univ) := by
  rw [ind_univ]
  refine ⟨by simp, ?_⟩
  convert countable_empty
  simp [continuousAt_const]

/-- What the event has to provide for one path run in one direction. -/
structure PathGood (ε θ y δ : ℝ) (J l m : ℕ) (s : Finset ℝ) (D : Set ℝ) : Prop where
  interior : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1
  bound : ∀ t ∈ Icc (0:ℝ) 1, |preState ε s t| ≤ 8*y
  tube : ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
    tubeMass ε s u a ≤ tubeFactor * y^12 * a
  shift : ∀ b ∈ ({θ*ε/4, -(2*θ*ε)} : Set ℝ), ∀ u, HasEnergyOn u 0 1 1 →
    ∀ v, Rounded u (J+l) v → ∀ v₀, Rounded u m v₀ →
    |realization ε s (fun t => ind D t * if b < preState ε s t - v t then 1 else 0) -
      realization ε s (fun t => ind D t * if 0 < preState ε s t - v₀ t then 1 else 0)| < δ

theorem pathGood_event (l : ℕ) (hC : 1 ≤ C) (hy : 1 ≤ y) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {ε θ : ℝ} {τ : Ω → Finset ℝ} (_ : MeshLaws P ε τ) (J : ℕ),
      m < J+l → ε ≤ width J → ε ≤ C * width (J+l) → 0 < θ → 2*θ*ε ≤ C * width (J+l) →
      ∀ D, Weight (ind D) → ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 36 * exp (-y) ∧
        ∀ w ∈ G, PathGood ε θ y δ J l m (τ w) D := by
  have hB : 1 ≤ tubeFactor * y^12 :=
    one_le_mul_of_one_le_of_one_le tubeFactor_ge (one_le_pow₀ hy)
  obtain ⟨m₀, hm⟩ := rounded_shift l hC hy hB hδ
  refine ⟨m₀, ?_⟩
  intro m hmm Ω _ P _ ε θ τ h J hj hJ hεC hθ hθC D hD
  have he := h.positive
  have h0 : 0 < θ*ε := by positivity
  obtain ⟨T, t1, p1, q1⟩ := h.tube_event hy
  obtain ⟨W₁, t2, p2, q2⟩ := weighted_event h hD hy hC (g := terminalSign (J+l) (θ*ε/4))
    (fun _ => fewBreaks_sign _)
  obtain ⟨W₂, t3, p3, q3⟩ := weighted_event h hD hy hC (g := terminalSign (J+l) (-(2*θ*ε)))
    (fun _ => fewBreaks_sign _)
  refine ⟨(T ∩ W₁) ∩ W₂, (t1.inter t2).inter t3, ?_, ?_⟩
  · rw [compl_inter, compl_inter]
    have := measureReal_union_le (μ := P) (Tᶜ ∪ W₁ᶜ) W₂ᶜ
    have := measureReal_union_le (μ := P) Tᶜ W₁ᶜ
    linarith
  · rintro w ⟨⟨g1, g2⟩, g3⟩
    obtain ⟨hτ, e1⟩ := q2 w g2
    obtain ⟨_, e2⟩ := q3 w g3
    have hz := preState_zero (ε := ε) hτ
    have ht := timePeak_le_of_tubeMass hB hJ (q1 w g1)
    refine ⟨hτ, fun t ht => e1.windows.global hy h.small hz ht, q1 w g1, ?_⟩
    rintro b (rfl | rfl) u hu v hv v₀ hv₀
    · exact hm m hmm J _ ε (τ w) _ (ind D) hj h.small hεC
        (by rw [abs_of_pos (by positivity)]; linarith) hD hτ hz (measurable_preState _ _) e1 ht
        u hu v hv v₀ hv₀
    · exact hm m hmm J _ ε (τ w) _ (ind D) hj h.small hεC
        (by rw [abs_neg, abs_of_pos (by linarith)]; exact hθC) hD hτ hz
        (measurable_preState _ _) e2 ht u hu v hv v₀ hv₀

/-- Reversal of the energy bound. -/
theorem energy_reflect (hu : HasEnergyOn u 0 1 1) (c : ℝ) :
    HasEnergyOn (fun t => c - u (1-t)) 0 1 1 := hu.reflect c

theorem sign_integrable (hu : HasEnergyOn u 0 1 1) {v : ℝ → ℝ} {j : ℕ} (hv : Rounded u j v)
    (ε : ℝ) (s : Finset ℝ) (b : ℝ) :
    IntervalIntegrable (fun t => if b < preState ε s t - v t then (1:ℝ) else 0) volume 0 1 :=
  hv.rule_integrable (g := fun x => if b < x then 1 else 0) hu
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const) (by intro x; split <;> simp) (measurable_preState _ _)

/-- The deterministic conclusion for one path that is good in both directions. -/
theorem ups_near_edge (he : 0 < ε) (hθ : 0 < θ) (hθ1 : θ ≤ 1/6)
    (hθδ : 192 * (tubeFactor * y^12) * θ ≤ δ/4) (hεδ : ε ≤ δ/48) (hε2 : 2*ε ≤ 1)
    (hw : width (J+l) ≤ θ*ε/4) (hD : Weight (ind D))
    (h : PathGood ε θ y (δ/4) J l m s D)
    (h' : PathGood ε θ y (δ/4) J l m (reflect s) ((fun t : ℝ => 1 - t) ⁻¹' D))
    (hu : HasEnergyOn u 0 1 1) {v v' : ℝ → ℝ}
    (hv : Rounded u m v) (hv1 : ∀ x ∈ Icc (0:ℝ) 1, |u x - v x| ≤ 3*width m/4)
    (hv' : Rounded (fun t => preState ε s 1 - u (1-t)) m v')
    (hv1' : ∀ x ∈ Icc (0:ℝ) 1, |(preState ε s 1 - u (1-x)) - v' x| ≤ 3*width m/4)
    {a : ℝ} (ha : |a| ≤ width m / 4) :
    edge ε s D 0 v v' - δ ≤ ε * unitUps ε θ s (fun t => u t + a) D ∧
      ε * unitUps ε 0 s (fun t => u t + a) D ≤ edge ε s D 0 v v' + δ := by
  have hu1 := energy_add hu a
  have hU1 : HasEnergyOn (fun t => preState ε s 1 - (u (1-t) + a)) 0 1 1 :=
    energy_reflect hu1 _
  have r1 := rounded_add hv hv1 ha
  have r2 : Rounded (fun t => preState ε s 1 - (u (1-t) + a)) m v' := by
    have := rounded_add hv' hv1' (h := -a) (by rwa [abs_neg])
    refine cast ?_ this
    congr 1; funext t; ring
  obtain ⟨f, hf⟩ := exists_rounded hu1 (J+l)
  obtain ⟨f', hf'⟩ := exists_rounded hU1 (J+l)
  have key := ups_sandwich (D := D) he hθ h.interior hD hu1
    (fun t ht => (hf.approx t ht).trans hw) (fun t ht => (hf'.approx t ht).trans hw)
    (sign_integrable hu1 hf ε s) (sign_integrable hU1 hf' ε (reflect s))
  have ht : volume.real (timeTubeSet (preState ε s) (fun t => u t + a) (3*θ*ε)) / ε ≤ δ/2 := by
    have := passage_time (r := 3*θ*ε) hu1 he (by positivity) (by nlinarith) h.interior
      (h.tube _ hu1 (2*ε) ⟨by linarith, hε2⟩)
    refine (div_le_div_of_nonneg_right this he.le).trans ?_
    have h1 : (64*(tubeFactor*y^12)*(3*θ*ε) + 8*(3*θ*ε)*ε + 8*ε^2)/ε =
        192*(tubeFactor*y^12)*θ + 24*θ*ε + 8*ε := by field_simp; ring
    rw [h1]
    nlinarith
  have near (b : ℝ) (hb : b ∈ ({θ*ε/4, -(2*θ*ε)} : Set ℝ)) :
      |edge ε s D b f f' - edge ε s D 0 v v'| ≤ δ/2 := by
    have h1 := abs_lt.mp (h.shift b hb _ hu1 f hf v r1)
    have h2 := h'.shift b hb _ hU1 f' hf' v' r2
    rw [ind_reflect] at h2
    have h2 := abs_lt.mp h2
    unfold edge
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have n1 := abs_le.mp (near (-(2*θ*ε)) (by simp))
  have n2 := abs_le.mp (near (θ*ε/4) (by simp))
  constructor <;> linarith [key.1, key.2, n1.1, n1.2, n2.1, n2.2]

universe w

/-- Steps 2 to 4: one coarse quantity serves all small translates of a curve. -/
theorem level_event {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) :
    ∃ θ y : ℝ, ∃ m₀ : ℕ, 0 < θ ∧ 1 ≤ y ∧ ∀ m ≥ m₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ε : ℝ} {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∀ D : Set ℝ, Weight (ind D) →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G,
      (∀ t ∈ τ ω, t ∈ Ico (0:ℝ) 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, |preState ε (τ ω) t| ≤ 8*y) ∧
      ∀ u, HasEnergyOn u 0 1 1 → ∀ v v', Rounded u m v →
        (∀ x ∈ Icc (0:ℝ) 1, |u x - v x| ≤ 3*width m/4) →
        Rounded (fun t => preState ε (τ ω) 1 - u (1-t)) m v' →
        (∀ x ∈ Icc (0:ℝ) 1, |(preState ε (τ ω) 1 - u (1-x)) - v' x| ≤ 3*width m/4) →
        ∀ a : ℝ, |a| ≤ width m / 4 →
        edge ε (τ ω) D 0 v v' - δ ≤ ε * unitUps ε θ (τ ω) (fun t => u t + a) D ∧
          ε * unitUps ε 0 (τ ω) (fun t => u t + a) D ≤ edge ε (τ ω) D 0 v v' + δ := by
  obtain ⟨y, hy, hy'⟩ := exp_small 72 hν
  let B := tubeFactor * y^12
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le tubeFactor_ge (one_le_pow₀ hy)
  let θ := min (1/6) (δ/(768*B))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1/6 := min_le_left _ _
  have hθδ : 192*B*θ ≤ δ/4 := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_right (1/6) (δ/(768*B)))
    change θ*(768*B) ≤ δ at this
    linarith
  obtain ⟨l, C, hC, hscale⟩ := fine_scale hθ
  obtain ⟨m₀, hm⟩ := pathGood_event.{w} l hC hy (by positivity : 0 < δ/4)
  refine ⟨θ, y, m₀, hθ, hy, fun m hmm => ?_⟩
  have hwm := width_pos m
  refine ⟨min (width m/2) (min (δ/48) (1/2)), by positivity, ?_⟩
  intro Ω _ P _ ε τ h hsmall D hD
  obtain ⟨he₀, he₁⟩ := lt_min_iff.mp hsmall
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp he₁
  have he := h.positive
  obtain ⟨J, hJ, hJ'⟩ := covering_radius he h.small
  have hj : m < J+l := by
    have : m < J := by
      by_contra! hn
      linarith only [width_anti.antitone hn, hJ', he₀]
    omega
  obtain ⟨hc, hs⟩ := hscale J
  have hεC : ε ≤ C * width (J+l) := hc.symm ▸ hJ
  have hθC : 2*θ*ε ≤ C * width (J+l) := by nlinarith
  obtain ⟨G₀, hg₀, hp₀, σ, hσ, hσ'⟩ := h.reverse
  have hD' : Weight (ind ((fun t : ℝ => 1 - t) ⁻¹' D)) := by
    rw [ind_reflect]; exact hD.reflect
  obtain ⟨G₁, hg₁, hp₁, hG₁⟩ := hm m hmm h J hj hJ hεC hθ hθC D hD
  obtain ⟨G₂, hg₂, hp₂, hG₂⟩ := hm m hmm hσ J hj hJ hεC hθ hθC _ hD'
  refine ⟨(G₀ ∩ G₁) ∩ G₂, (hg₀.inter hg₁).inter hg₂, ?_, ?_⟩
  · have hp0 : P.real G₀ᶜ = 0 := by simp [measureReal_def, hp₀]
    rw [compl_inter, compl_inter]
    have := measureReal_union_le (μ := P) (G₀ᶜ ∪ G₁ᶜ) G₂ᶜ
    have := measureReal_union_le (μ := P) G₀ᶜ G₁ᶜ
    linarith
  · rintro ω ⟨⟨g0, g1⟩, g2⟩
    have h1 := hG₁ ω g1
    have h2 := hG₂ ω g2
    rw [hσ' ω g0] at h2
    refine ⟨h1.interior, h1.bound, ?_⟩
    intro u hu v v' hv hv1 hv' hv1' a ha
    exact ups_near_edge he hθ hθ1 hθδ he₁.le (by linarith) (hs ε hJ') hD h1 h2 hu hv hv1
      hv' hv1' ha

/-- Lemma 5(2): few up-crossings are not robust. -/
theorem unit_robust {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ β₀ ε₀ : ℝ, 0 < β₀ ∧ 0 < ε₀ ∧
    ∀ β : ℝ, 0 < β → β ≤ β₀ →
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
      {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, ∀ u, HasEnergyOn u 0 1 1 →
      ε * ((unitUps ε 0 (τ ω) u univ : ℝ) - unitUps ε β (τ ω) u univ) ≤ δ := by
  obtain ⟨θ, y, m, hθ, -, h⟩ := level_event.{w} (half_pos hδ) hν
  obtain ⟨ε₀, hε₀, h⟩ := h m le_rfl
  refine ⟨θ, ε₀, hθ, hε₀, ?_⟩
  intro β hβ hβθ Ω _ P _ ε τ hM hε
  obtain ⟨G, hg, hp, hG⟩ := h hM hε univ weight_univ
  refine ⟨G, hg, hp, fun ω hω u hu => ?_⟩
  obtain ⟨-, -, h1⟩ := hG ω hω
  obtain ⟨v, hv, hv1⟩ := exists_rounded_strong hu m
  obtain ⟨v', hv', hv1'⟩ := exists_rounded_strong (energy_reflect hu (preState ε (τ ω) 1)) m
  have h2 := h1 u hu v v' hv hv1 hv' hv1' 0
    (by rw [abs_zero]; exact div_nonneg (width_pos m).le (by norm_num))
  simp only [add_zero] at h2
  have h3 : (unitUps ε θ (τ ω) u univ : ℝ) ≤ unitUps ε β (τ ω) u univ := by
    exact_mod_cast unitUps_anti hβθ hθ hM.positive.le
  have h4 := mul_le_mul_of_nonneg_left h3 hM.positive.le
  linarith [h2.1, h2.2]

end OracleCount.SharpCount

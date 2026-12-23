module

public import PhiFinite.BadKinks
public import PhiFinite.KinkPeak
public import PhiFinite.Quiet
public import PhiFinite.UnderCount
public import PriceLimit.Sure
public import PriceLimit.Walk

/-! # A point is a good knot with a probability of at most Kδ

Stage 8, part C, in `oracle/notes/phi-law-finite.md`, 9.3. The path is under a wedge on both sides
of a good knot, and `under_count` bounds the probability of this for a window of two cells. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- A sum over knots with terms that depend on the point p only. -/
theorem knotSum_points {P A : Finset ℕ} {f : ℕ → ℕ → ℕ → ℝ} {F : ℕ → ℝ} (hF : ∀ p ∈ A, 0 ≤ F p)
    (h : ∀ i p j, Next P i p → Next P p j → f i p j ≤ 0 ∨ (p ∈ A ∧ f i p j ≤ F p)) :
    knotSum P f ≤ ∑ p ∈ A, F p := by
  classical
  unfold knotSum
  obtain ⟨D, hD⟩ : ∃ D, D = (P ×ˢ P ×ˢ P).filter fun x : ℕ × ℕ × ℕ =>
    Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 := ⟨_, rfl⟩
  have hmem {x : ℕ × ℕ × ℕ} (hx : x ∈ D) : Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 := by
    rw [hD] at hx; exact (Finset.mem_filter.1 hx).2
  suffices ∑ x ∈ D, f x.1 x.2.1 x.2.2 ≤ ∑ p ∈ A, F p by rw [hD] at this; convert this
  have h1 : ∑ x ∈ D, f x.1 x.2.1 x.2.2 ≤ ∑ x ∈ D.filter (fun x => x.2.1 ∈ A), F x.2.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨h2, h3⟩ := hmem hx
    split_ifs with hp
    · rcases h _ _ _ h2 h3 with h4 | h4
      · exact h4.trans (hF _ hp)
      · exact h4.2
    · exact (h _ _ _ h2 h3).resolve_right fun h4 => hp h4.1
  have inj : Set.InjOn (fun x : ℕ × ℕ × ℕ => x.2.1) (D.filter fun x => x.2.1 ∈ A) := by
    rintro ⟨i, p, j⟩ hx ⟨i', p', j'⟩ hy hxy
    obtain ⟨h2, h3⟩ := hmem (Finset.mem_filter.1 hx).1
    obtain ⟨h2', h3'⟩ := hmem (Finset.mem_filter.1 hy).1
    dsimp only at hxy h2 h3 h2' h3'
    subst hxy
    rw [h2.left_eq h2', h3.right_eq h3']
  refine h1.trans ?_
  rw [← Finset.sum_image (f := F) inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ => hF p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  exact (Finset.mem_filter.1 hx).2

/-- The highest point of a window of two cells. -/
theorem high_two (a : ℕ) (g : ℕ → ℝ) : high a 2 g = max 0 (g a) := by
  have h1 : psum (stepsFrom a g) 1 = g a := by simp [psum, stepsFrom]
  refine le_antisymm (top_le_iff.2 ⟨le_max_left _ _, fun j hj => ?_⟩)
    (max_le (high_nonneg a 2 g) ?_)
  · interval_cases j
    · rw [psum_zero]; exact le_max_left _ _
    · rw [h1]; exact le_max_right _ _
  · rw [← h1]; exact le_top le_rfl

theorem step_sq_mean (k : ℕ) : ∫⁻ g, ENNReal.ofReal (g k ^ 2) ∂gaussLaw = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (PriceLimit.sq_integrable k)
    (ae_of_all _ fun g => sq_nonneg _),
    PriceLimit.sq_mean, ENNReal.ofReal_one]

/-- The path is under a wedge at a given place with a probability of at most Kδ. -/
theorem under_two_rare : ∀ K w : ℝ, 0 < K → 0 < w → ∃ K₁ δ₀ : ℝ, 0 < K₁ ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (a : ℕ), 0 < δ → δ ≤ δ₀ → Even a →
      gaussLaw {g | Under δ K w a 2 g} ≤ ENNReal.ofReal (K₁ * δ) := by
  intro K w hK hw
  obtain ⟨K₁, δ₀, hK₁, hδ₀, H⟩ := under_count K w hK hw
  refine ⟨K₁*8, δ₀, by positivity, hδ₀, fun δ a hδ hδ' ha => ?_⟩
  have h1 := H δ a 2 1 hδ hδ' ha two_pos even_two measurable_one fun _ _ _ => rfl
  rw [lintegral_indicator_one (under_measurable δ K w a 2)] at h1
  have h2 (g : ℕ → ℝ) : (1 : (ℕ → ℝ) → ℝ≥0∞) g * ENNReal.ofReal ((1 + high a 2 g) *
      (1 + max 0 (high a 2 g - (MeshExcess.psum g (a+2) - MeshExcess.psum g a)))) ≤
        ENNReal.ofReal 3 + ENNReal.ofReal 4 * ENNReal.ofReal (g a ^ 2) +
          ENNReal.ofReal (g (a+1) ^ 2) := by
    rw [Pi.one_apply, one_mul, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : MeshExcess.psum g (a+2) - MeshExcess.psum g a = g a + g (a+1) := by
      simp only [MeshExcess.psum, Finset.sum_range_succ]; ring
    have x1 : max 0 (g a) ≤ |g a| := max_le (abs_nonneg _) (le_abs_self _)
    have x2 : max 0 (max 0 (g a) - (g a + g (a+1))) ≤ 2*|g a| + |g (a+1)| :=
      max_le (by positivity) (by linarith [neg_abs_le (g a), neg_abs_le (g (a+1))])
    rw [high_two, e1, ← sq_abs (g a), ← sq_abs (g (a+1))]
    calc _ ≤ (1 + |g a|) * (1 + (2*|g a| + |g (a+1)|)) := by gcongr
      _ ≤ _ := by
        nlinarith [sq_nonneg (|g a| - 1), sq_nonneg (|g (a+1)| - 1),
          sq_nonneg (|g a| - |g (a+1)|)]
  have m1 (k : ℕ) : Measurable fun g : ℕ → ℝ => ENNReal.ofReal (g k ^ 2) :=
    ((measurable_pi_apply k).pow_const 2).ennreal_ofReal
  refine h1.trans ?_
  calc _ ≤ ENNReal.ofReal (K₁*δ) * ∫⁻ g, (ENNReal.ofReal 3 +
        ENNReal.ofReal 4 * ENNReal.ofReal (g a ^ 2) + ENNReal.ofReal (g (a+1) ^ 2)) ∂gaussLaw :=
        mul_le_mul_right (lintegral_mono h2) _
    _ = ENNReal.ofReal (K₁*δ) * ENNReal.ofReal 8 := by
        rw [lintegral_add_right _ (m1 _), lintegral_add_right _ ((m1 _).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, step_sq_mean, step_sq_mean,
          lintegral_const, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- The step sizes near a quiet window. -/
theorem quiet_small {s : ℝ} (hs : 0 < s) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    √δ * δ^(-(1/16) : ℝ) ≤ s := by
  refine ⟨s^(16/7 : ℝ), by positivity, fun δ hδ hδ' => ?_⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ]
  calc _ ≤ (s^(16/7 : ℝ))^(1/2 + -(1/16) : ℝ) :=
        Real.rpow_le_rpow hδ.le hδ' (by norm_num)
    _ = s := by rw [← Real.rpow_mul hs.le]; norm_num

/-- A path under a wedge at p, and the window of two cells with the point p. -/
theorem wedge_under {δ K w w' : ℝ} {g : ℕ → ℝ} {p : ℕ} (hK : 0 < K) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : w' + δ ≤ δ * p) (hw : w' + 2*δ ≤ w)
    (key : ∀ t : ℕ, Even t → δ * |(t:ℝ) - p| ≤ w →
      psum g t - psum g p ≤ K * (1 + √δ * |(t:ℝ) - p|)) : Under δ (3*K) w' (2*(p/2)) 2 g := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hr1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
  obtain ⟨a, ha⟩ : ∃ a, a = 2*(p/2) := ⟨_, rfl⟩
  rw [← ha]
  have hap : (a:ℝ) ≤ p := by exact_mod_cast (by omega : a ≤ p)
  have hap' : (p:ℝ) ≤ a + 1 := by exact_mod_cast (by omega : p ≤ a+1)
  have hhigh : psum g p - psum g a ≤ high a 2 g := by
    rw [high_two]
    rcases (by omega : p = a ∨ p = a+1) with h | h
    · rw [h, sub_self]; exact le_max_left _ _
    · rw [h, show psum g (a+1) - psum g a = g a by
        simp only [MeshExcess.psum, Finset.sum_range_succ]; ring]
      exact le_max_right _ _
  -- a point at distance x from the window and at distance y from p
  have fin {t : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : y ≤ x + 2) (h : psum g t - psum g p ≤
      K * (1 + √δ * y)) : psum g t - psum g a ≤ high a 2 g + 3*K * (1 + √δ * x) := by
    have h1 : √δ * y ≤ √δ * x + 2 := by nlinarith
    have h2 : 0 ≤ √δ * x := mul_nonneg hr.le hx
    have h3 : K * (1 + √δ * y) ≤ K * (3 * (1 + √δ * x)) :=
      mul_le_mul_of_nonneg_left (by linarith) hK.le
    linarith
  refine ⟨?_, fun t ht => ⟨fun hta htw => ?_, fun hta htw => ?_⟩⟩
  · nlinarith
  · have hta' : (t:ℝ) ≤ a := by exact_mod_cast hta
    have h4 : |(t:ℝ) - p| = p - t := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    have h5 := key t ht (by rw [h4]; nlinarith)
    rw [h4] at h5
    exact fin (by linarith) (by linarith) h5
  · have hta' : (a:ℝ) + 2 ≤ t := by exact_mod_cast hta
    push_cast at htw ⊢
    have h4 : |(t:ℝ) - p| = t - p := abs_of_nonneg (by linarith)
    have h5 := key t ht (by rw [h4]; nlinarith)
    rw [h4] at h5
    exact fin (by linarith) (by linarith) h5

/-- The window of two cells with the point p. -/
theorem good_under : ∀ e ρ σ Y : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < σ → 0 < Y →
    ∃ K w δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < δ₀ ∧ ∀ (δ U : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p j : ℕ),
      0 < δ → δ ≤ δ₀ → Site b → Next (pts (finCost δ e b g) M) i p →
        Next (pts (finCost δ e b g) M) p j → GoodKnot δ ρ σ U Y g i p j → Quiet δ 1 (2*(p/2)) g →
          Under δ K w (2*(p/2)) 2 g ∨ Under δ K w (2*(p/2)) 2 (fun l => -g l) := by
  intro e ρ σ Y he he1 hρ hσ hY
  obtain ⟨K, w, s, d₁, δ₁, hK, hw, hs, hd₁, hδ₁, H⟩ := peak_of_cluster e Y σ ρ he he1 hY hσ hρ
  obtain ⟨δ₂, hδ₂, hq⟩ := quiet_small hs
  obtain ⟨w', hw', hwl⟩ := small_all [w/2, ρ/2] (by simp [hw, hρ])
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, w/4, ρ/2, 1] (by simp [hδ₁, hδ₂, hw, hρ])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hwl hδl
  refine ⟨3*K, w', δ₀, by positivity, hw', hδ₀, ?_⟩
  -- a positive kink
  have pos (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p j : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ δ₀) (hb : Site b)
      (h1 : Next (pts (finCost δ e b g) M) i p) (h2 : Next (pts (finCost δ e b g) M) p j)
      (hn : ρ ≤ δ * ((p:ℝ) - i)) (hn' : ρ ≤ δ * ((j:ℝ) - p)) (hl : δ * ((j:ℝ) - i) ≤ Y)
      (hs1 : |MeshExcess.slope g i p| ≤ Y * √δ) (hs2 : |MeshExcess.slope g p j| ≤ Y * √δ)
      (hκ : σ * √δ ≤ MeshExcess.slope g p j - MeshExcess.slope g i p) (hcalm : Calm δ s g p) :
      Under δ (3*K) w' (2*(p/2)) 2 g := by
    have hr : 0 < √δ := Real.sqrt_pos.2 hδ
    have hr2 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
    have hd1 := hδ'.trans hδl.2.2.1
    have hd2 := hδ'.trans hδl.2.2.2.1
    have hY1 : δ * ((p:ℝ) - i) ≤ Y := by
      have : (p:ℝ) ≤ j := by exact_mod_cast h2.2.2.1.le
      exact le_trans (by gcongr) hl
    have hY2 : δ * ((j:ℝ) - p) ≤ Y := by
      have : (i:ℝ) ≤ p := by exact_mod_cast h1.2.2.1.le
      exact le_trans (by gcongr) hl
    have key (t : ℕ) (ht : Even t) (htw : δ * |(t:ℝ) - p| ≤ w) :
        psum g t - psum g p ≤ K * (1 + √δ * |(t:ℝ) - p|) := by
      have h3 := H δ M b g i p p j hδ (hδ'.trans hδl.1) hb h1 h2 le_rfl
        (by rw [sub_self, mul_zero]; exact hd₁.le) hn hY1 hn' hY2 hs1 hs2 hκ hcalm t ht htw
      refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hr
      rw [sub_self, mul_zero, zero_add]
      linear_combination -(K * |(t:ℝ) - p|) * hr2
    refine wedge_under hK hδ (hδ'.trans hδl.2.2.2.2) ?_ ?_ key
    · have : 0 ≤ δ * (i:ℝ) := by positivity
      linarith
    · linarith
  intro δ U M b g i p j hδ hδ' hb h1 h2 ⟨a1, a2, a3, a4, a5, a6, a7⟩ hQ
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hcalm : Calm δ s g p := fun k hk => by
    have hap : ((2*(p/2) : ℕ):ℝ) ≤ p := by exact_mod_cast (by omega : 2*(p/2) ≤ p)
    have hap' : (p:ℝ) ≤ (2*(p/2) : ℕ) + 1 := by exact_mod_cast (by omega : p ≤ 2*(p/2)+1)
    have h3 : |(k:ℝ) - (2*(p/2) : ℕ)| ≤ |(k:ℝ) - p| + 1 := by
      refine (abs_sub_le _ (p:ℝ) _).trans ?_
      gcongr
      rw [abs_of_nonneg (by linarith)]; linarith
    have h4 := hQ k (by have := hδ'.trans hδl.2.2.2.2; nlinarith)
    exact (mul_le_mul_of_nonneg_left h4 hr.le).trans (hq δ hδ (hδ'.trans hδl.2.1))
  rw [kink_abs hδ, le_div_iff₀ hr] at a6
  rcases le_abs.1 a6 with hκ | hκ
  · exact .inl (pos δ M b g i p j hδ hδ' hb h1 h2 a1 a2 a3 a4 a5 hκ hcalm)
  · refine .inr (pos δ M b _ i p j hδ hδ' hb ?_ ?_ a1 a2 a3 ?_ ?_ ?_ hcalm.minus)
    · rwa [fin_minus]
    · rwa [fin_minus]
    · rwa [slope_minus, abs_neg]
    · rwa [slope_minus, abs_neg]
    · rw [slope_minus, slope_minus]; linarith

theorem good_count : ∀ e ρ σ Y : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < σ → 0 < Y →
    ∃ K δ₀ : ℝ, 0 < K ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ) (A : Finset ℕ) (U : ℝ), 0 < δ →
      δ ≤ δ₀ → Even M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
          if p ∈ A ∧ GoodKnot δ ρ σ U Y g i p j then 1 else 0)) ∂gaussLaw ≤
            ENNReal.ofReal (K * δ * A.card) := by
  classical
  intro e ρ σ Y he he1 hρ hσ hY
  obtain ⟨K, w, δ₁, hK, hw, hδ₁, H⟩ := good_under e ρ σ Y he he1 hρ hσ hY
  obtain ⟨K₁, δ₂, hK₁, hδ₂, H₁⟩ := under_two_rare K w hK hw
  obtain ⟨δ₃, hδ₃, H₂⟩ := quiet_prob 1 one_pos
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, 1] (by simp [hδ₁, hδ₂, hδ₃])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hδl
  refine ⟨K₁+K₁+1, δ₀, by positivity, hδ₀, fun δ M S A U hδ hδ' hM hS => ?_⟩
  let E (p : ℕ) : Set (ℕ → ℝ) := {g | Under δ K w (2*(p/2)) 2 g} ∪
    {g | Under δ K w (2*(p/2)) 2 fun l => -g l} ∪ {g | ¬ Quiet δ 1 (2*(p/2)) g}
  let T (p : ℕ) := toMeasurable gaussLaw (E p)
  have hTm (p : ℕ) : MeasurableSet (T p) := measurableSet_toMeasurable _ _
  have hTp (p : ℕ) : gaussLaw (T p) ≤ ENNReal.ofReal ((K₁+K₁+1)*δ) := by
    have ha : Even (2*(p/2)) := even_two_mul _
    have k1 := H₁ δ _ hδ (hδ'.trans hδl.2.1) ha
    have k2 : gaussLaw {g | Under δ K w (2*(p/2)) 2 fun l => -g l} ≤ ENNReal.ofReal (K₁*δ) := by
      refine le_trans (le_of_eq ?_) k1
      exact PriceLimit.neg_law.measure_preimage (under_measurable δ K w _ 2).nullMeasurableSet
    have k3 : gaussLaw {g | ¬ Quiet δ 1 (2*(p/2)) g} ≤ ENNReal.ofReal δ := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ((H₂ δ _ hδ (hδ'.trans hδl.2.2.1)).trans ?_)
      exact pow_le_of_le_one hδ.le (hδ'.trans hδl.2.2.2) (by norm_num)
    rw [measure_toMeasurable]
    calc _ ≤ ENNReal.ofReal (K₁*δ) + ENNReal.ofReal (K₁*δ) + ENNReal.ofReal δ :=
          (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add k1 k2)) k3)
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hpath (g : ℕ → ℝ) : ENNReal.ofReal (knotSum (chain δ e S M g) fun i p j =>
      if p ∈ A ∧ GoodKnot δ ρ σ U Y g i p j then 1 else 0) ≤ ∑ p ∈ A, (T p).indicator 1 g := by
    have h1 : knotSum (chain δ e S M g) (fun i p j =>
        if p ∈ A ∧ GoodKnot δ ρ σ U Y g i p j then (1:ℝ) else 0) ≤
          ∑ p ∈ A, if g ∈ T p then (1:ℝ) else 0 := by
      refine knotSum_points (fun p _ => by positivity) fun i p j h2 h3 => ?_
      split_ifs with h4 h5
      · exact .inr ⟨h4.1, le_rfl⟩
      · refine absurd (subset_toMeasurable _ _ ?_) h5
        by_cases hQ : Quiet δ 1 (2*(p/2)) g
        · exact .inl (H δ U M _ g i p j hδ (hδ'.trans hδl.1) (wall_site hδ he hS M g) h2 h3 h4.2 hQ)
        · exact .inr hQ
      · exact .inl le_rfl
      · exact .inl le_rfl
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h5 : g ∈ T p <;> simp [h5]
  calc _ ≤ ∫⁻ g, ∑ p ∈ A, (T p).indicator 1 g ∂gaussLaw := lintegral_mono hpath
    _ = ∑ p ∈ A, gaussLaw (T p) := by
        rw [lintegral_finsetSum _ fun p _ => measurable_one.indicator (hTm p)]
        exact Finset.sum_congr rfl fun p _ => lintegral_indicator_one (hTm p)
    _ ≤ ∑ _p ∈ A, ENNReal.ofReal ((K₁+K₁+1)*δ) := Finset.sum_le_sum fun p _ => hTp p
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

end OracleCount.PhiFinite

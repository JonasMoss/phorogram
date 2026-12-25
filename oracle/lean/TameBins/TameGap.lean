module

public import TameBins.TameEnds
public import TameBins.ExampleEnds

/-!
# Definable densities at their ends

`tame_gapEnds`. Let `θ` be the order of `f` at an end, and `f` positive near it.

* If `t f` increases towards the end, then `f ≥ c / t` is not integrable. This excludes `lim θ < 1`
  at the ends of the line and `lim θ > 1` at a pole.
* In the other cases with `lim θ ≠ 1`, and if `f` falls towards a point, `t ^ γ f` is monotone and
  bounded for some `γ` for which `t ^ (-γ)` is integrable. So `t ^ γ |f'|` is integrable, and
  `√|f'|` is at most `t ^ γ |f'| + t ^ (-γ)` (`sqrt_integrable`).
* If `lim θ = 1`, put `ψ = t f` and `χ = t ψ' / ψ = 1 - θ → 0`, with derivatives in `t`. Then
  `t² ψ'' / ψ = t χ' + χ² - χ`. The definable function `t χ'` has a limit, and the limit is zero,
  since `χ'` is integrable and `1 / t` is not (`tendsto_zero_of_bounded`).
-/

open Set FirstOrder Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins

universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {f g t : ℝ → ℝ} {l : Filter ℝ}
  {σ τ γ κ : ℝ}

/-- The criterion for the first alternative. -/
theorem sqrt_integrable (hl : IsEnd l t) (hd : Dir l τ) (ht : ∀ᶠ x in l, 0 < t x ∧ HasDerivAt t σ x)
    (hγ : ((l = atTop ∨ l = atBot) ∧ 1 < γ) ∨ (∃ z, l = 𝓝[>] z ∨ l = 𝓝[<] z) ∧ γ < 1) (hκ : 0 < κ)
    (hf : ∀ᶠ x in l, DifferentiableAt ℝ f x ∧ 0 < f x)
    (h : ∀ᶠ x in l, τ * (t x ^ (γ - 1) * (γ * σ * f x + t x * deriv f x)) ≤
      -(κ * (t x ^ γ * |deriv f x|))) :
    IntegrableAtFilter (fun x => √|deriv f x|) l := by
  have key : ∀ᶠ x in l, HasDerivAt (fun x => t x ^ γ * f x)
      (t x ^ (γ - 1) * (γ * σ * f x + t x * deriv f x)) x := by
    filter_upwards [ht, hf] with x h1 h2
    refine ((h1.2.rpow_const (p := γ) (Or.inl h1.1.ne')).mul h2.1.hasDerivAt).congr_deriv ?_
    have h3 : t x ^ γ = t x ^ (γ - 1) * t x := by
      rw [← Real.rpow_add_one h1.1.ne']; ring_nf
    rw [h3]; ring
  have h1 : IntegrableAtFilter (deriv fun x => t x ^ γ * f x) l := by
    refine hd.integrable_of_lower (B := 0) ?_ ?_
    · filter_upwards [key, h, ht] with x h1 h2 h3
      refine ⟨h1.differentiableAt, ?_⟩
      rw [h1.deriv]
      have := Real.rpow_nonneg h3.1.le γ
      exact h2.trans (neg_nonpos.2 (by positivity))
    · filter_upwards [ht, hf] with x h1 h2
      exact mul_nonneg (Real.rpow_nonneg h1.1.le _) h2.2.le
  have h2 : IntegrableAtFilter
      (fun x => κ⁻¹ * |deriv (fun x => t x ^ γ * f x) x| + t x ^ (-γ)) l := by
    obtain ⟨s, hs, h3⟩ := h1
    exact IntegrableAtFilter.add ⟨s, hs, h3.abs.const_mul κ⁻¹⟩ (hl.integrable_rpow hγ)
  refine hl.side.integrable_of_le (measurable_deriv f).abs.sqrt ?_ h2
  have hτ : |τ| = 1 := by rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  filter_upwards [key, h, ht] with x h3 h4 h5
  rw [h3.deriv]
  set G := t x ^ (γ - 1) * (γ * σ * f x + t x * deriv f x)
  have p1 : 0 < t x ^ γ := Real.rpow_pos_of_pos h5.1 _
  have h6 : t x ^ γ * |deriv f x| ≤ κ⁻¹ * |G| := by
    rw [inv_mul_eq_div, le_div_iff₀ hκ]
    have : -(τ * G) ≤ |G| := (neg_le_abs _).trans (by rw [abs_mul, hτ, one_mul])
    linarith
  refine le_trans ?_ (add_le_add_left h6 _)
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_neg h5.1.le]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h7 : t x ^ γ * |deriv f x| * (t x ^ γ)⁻¹ = |deriv f x| := by field_simp
  have h8 : 0 ≤ t x ^ γ * |deriv f x| := by positivity
  have h9 : 0 ≤ (t x ^ γ)⁻¹ := by positivity
  nlinarith [sq_nonneg (t x ^ γ * |deriv f x|), sq_nonneg (t x ^ γ)⁻¹]

/-- If `t f` increases towards the end, then `f` is not integrable. -/
theorem not_increasing (hl : IsEnd l t) (hd : Dir l τ) (ht : ∀ᶠ x in l, 0 < t x ∧ HasDerivAt t σ x)
    (hf : ∀ᶠ x in l, DifferentiableAt ℝ f x ∧ 0 < f x) (hi : Integrable f)
    (h : ∀ᶠ x in l, 0 ≤ τ * (σ * f x + t x * deriv f x)) : False := by
  have hne := hl.side.neBot
  have h1 := hd.lower (g := fun x => t x * f x) (by
    filter_upwards [ht, hf, h] with x h1 h2 h3
    have h4 : HasDerivAt (fun x => t x * f x) _ x := h1.2.mul h2.1.hasDerivAt
    exact ⟨h4.differentiableAt, by rwa [h4.deriv]⟩)
  obtain ⟨x₀, h2, h3, h4⟩ := (h1.and (ht.and hf)).exists
  refine hl.not_integrable (mul_pos h3.1 h4.2) ?_ (hi.integrableAtFilter l)
  filter_upwards [h2, hf] with x h5 h6
  rwa [abs_of_pos h6.2]

/-- If a definable function `g` has the limit zero, then so has `t g'`. -/
theorem tendsto_zero_of_bounded (hL : OMinimal L) (hl : IsEnd l t) (hd : Dir l τ)
    (ht : ∀ᶠ x in l, 0 < t x) (hg : DFun L g) (h0 : Tendsto g l (𝓝 0)) :
    Tendsto (fun x => t x * deriv g x) l (𝓝 0) := by
  have hdt := hl.dfun hL
  have hdg := hg.deriv hL
  have hD := hg.eventually_differentiableAt hL hl.side
  have hB : ∀ᶠ x in l, |g x| < 1 := by
    have := h0.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const one_pos
  have hτ : τ = 1 ∨ τ = -1 := by rcases hd with h | h <;> simp [h.1]
  -- `g'` is integrable, since it has a constant sign
  have hint : IntegrableAtFilter (deriv g) l := by
    have h1 : Def L fun x => 0 ≤ deriv g x := by definable
    have up : (∀ᶠ x in l, 0 ≤ τ * deriv g x) → IntegrableAtFilter (deriv g) l := fun h =>
      hd.integrable_of_upper (hD.and h) (hB.mono fun x hx => (abs_lt.1 hx).2.le)
    have lo : (∀ᶠ x in l, τ * deriv g x ≤ 0) → IntegrableAtFilter (deriv g) l := fun h =>
      hd.integrable_of_lower (hD.and h) (hB.mono fun x hx => (abs_lt.1 hx).1.le)
    rcases h1.side hL hl.side with h | h <;> rcases hτ with rfl | rfl
    · exact up (h.mono fun x hx => by linarith)
    · exact lo (h.mono fun x hx => by linarith)
    · exact lo (h.mono fun x hx => by linarith [not_le.1 hx])
    · exact up (h.mono fun x hx => by linarith [not_le.1 hx])
  -- so `t |g'|` is below each positive number
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun x => ha.trans_le (abs_nonneg _),
    fun a ha => ?_⟩
  have h2 : Def L fun x => |t x * deriv g x| < a := by definable
  refine (h2.side hL hl.side).resolve_right fun h => hl.not_integrable ha ?_ hint
  filter_upwards [h, ht] with x h3 h4
  rw [← abs_of_pos h4, ← abs_mul]
  exact not_lt.1 h3

/-- At an end where the order tends to 1 and `f` falls with the distance, `t² ψ'' / ψ → 0`. -/
theorem second_order (hL : OMinimal L) (hl : IsEnd l t) (hd : Dir l τ) (hσ : σ = 1 ∨ σ = -1)
    (ht : ∀ᶠ x in l, 0 < t x ∧ HasDerivAt t σ x) (hf : DFun L f) (h0 : ∀ᶠ x in l, 0 < f x)
    (hs : ∀ᶠ x in l, σ * deriv f x < 0) (h1 : Tendsto (order f t) l (𝓝 1)) :
    Tendsto (fun x => t x ^ 2 * deriv (deriv fun y => t y * f y) x / (t x * f x)) l (𝓝 0) := by
  have hdt := hl.dfun hL
  have hψ : DFun L fun y => t y * f y := by definable
  have hψ' := hψ.deriv hL
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set ψ := fun y => t y * f y with hψdef
  set χ := fun x => σ * t x * deriv ψ x / ψ x with hχdef
  have hχ : DFun L χ := by
    have h2 : DFun L fun x => σ * t x * deriv ψ x / (t x * f x) := by definable
    exact h2
  -- `χ = 1 - θ`
  have h2 : Tendsto χ l (𝓝 0) := by
    have h3 : Tendsto (fun x => 1 - order f t x) l (𝓝 (1 - 1)) := h1.const_sub 1
    rw [sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [ht, h0, hs, hf.eventually_differentiableAt hL hl.side] with x a b c d
    have e1 : deriv ψ x = σ * f x + t x * deriv f x := (a.2.mul d.hasDerivAt).deriv
    have e2 : |deriv f x| = -(σ * deriv f x) := by
      rcases hσ with rfl | rfl
      · rw [abs_of_neg (by linarith)]; ring
      · rw [abs_of_pos (by linarith)]; ring
    have a1 := a.1.ne'
    have b1 := b.ne'
    simp only [hχdef, hψdef, TameBins.order]
    rw [show deriv (fun y => t y * f y) x = _ from e1, e2]
    field_simp
    linear_combination -(f x) * hσ2
  have h3 := tendsto_zero_of_bounded hL hl hd (ht.mono fun x hx => hx.1) hχ h2
  have h4 : Tendsto (fun x => σ * (t x * deriv χ x) + χ x ^ 2 - χ x) l (𝓝 0) := by
    simpa using ((h3.const_mul σ).add (h2.pow 2)).sub h2
  refine h4.congr' ?_
  filter_upwards [ht, h0, hψ.eventually_differentiableAt hL hl.side,
    hψ'.eventually_differentiableAt hL hl.side] with x a b c d
  have b2 : ψ x ≠ 0 := (mul_pos a.1 b).ne'
  have e1 : deriv χ x = ((σ * σ * deriv ψ x + σ * t x * deriv (deriv ψ) x) * ψ x -
      σ * t x * deriv ψ x * deriv ψ x) / ψ x ^ 2 :=
    (((a.2.const_mul σ).mul d.hasDerivAt).div c.hasDerivAt b2).deriv
  change _ = t x ^ 2 * deriv (deriv ψ) x / ψ x
  rw [e1]
  simp only [hχdef]
  field_simp
  linear_combination (t x * deriv ψ x * ψ x * σ + t x ^ 2 * deriv (deriv ψ) x * ψ x) * hσ2

/-- **The hypothesis of the gap theorem holds for definable densities**, if definable functions are
analytic off finite sets. -/
theorem tame_gapEnds : TameGapEnds.{u, v} := by
  intro L _ hL hA f hf' hdens l t hl
  have hf := hf'.dfun
  have hdf := hf.deriv hL
  have hdt := hl.dfun hL
  have hne := hl.side.neBot
  obtain ⟨σ, τ, hd, hσ, hτ, ht⟩ := hl.dir
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hD := hf.eventually_differentiableAt hL hl.side
  -- `f` vanishes near the end
  rcases (Def.side (P := fun x => f x = 0) hL (by definable) hl.side) with hz | hz
  · rcases hl with ⟨h, rfl⟩ | ⟨z, h, rfl⟩
    exacts [(GoodEnd.of_zero h hz).gap, (GoodEnd.of_const h hz).gap]
  have h0 : ∀ᶠ x in l, 0 < f x := hz.mono fun x hx => (hdens.nonneg x).lt_of_ne' hx
  have hD0 := hD.and h0
  obtain ⟨M, hM⟩ := (hf.order hL hdt).exists_lim hL hl.side
  have noInc := not_increasing hl hd ht hD0 hdens.integrable
  -- the order is 1, and `f` falls with the distance
  have crit : (∀ᶠ x in l, σ * deriv f x < 0) → M = 1 →
      IntegrableAtFilter (fun x => √|deriv f x|) l ∨
    ((∀ᶠ x in l, AnalyticAt ℝ f x) ∧
      ((∀ᶠ x in l, 0 ≤ deriv (deriv fun y => t y * f y) x) ∨
        ∀ᶠ x in l, deriv (deriv fun y => t y * f y) x ≤ 0) ∧
      Tendsto (fun x => t x ^ 2 * deriv (deriv fun y => t y * f y) x / (t x * f x)) l (𝓝 0)) := by
    intro hs h
    have h1 : Tendsto (order f t) l (𝓝 1) := EReal.tendsto_coe.1 (by simpa [h] using hM)
    have hψ : DFun L fun y => t y * f y := by definable
    have hψ2 := (hψ.deriv hL).deriv hL
    refine Or.inr ⟨(hl.side.eventually_notMem (hA f hf')).mono fun _ => not_not.1, ?_,
      second_order hL hl hd hσ ht hf h0 hs h1⟩
    exact (Def.side (P := fun x => 0 ≤ deriv (deriv fun y => t y * f y) x) hL (by definable)
      hl.side).imp_right fun h => h.mono fun x hx => (not_le.1 hx).le
  have hA' : ∀ x, σ * deriv f x < 0 → deriv f x = -(σ * |deriv f x|) := fun x hx => by
    rcases hσ with rfl | rfl
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hA0 : ∀ x, ¬σ * deriv f x < 0 → deriv f x = σ * |deriv f x| := fun x hx => by
    rcases hσ with rfl | rfl
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  have above : ∀ β : ℝ, (β : EReal) < M → ∀ᶠ x in l, β * f x ≤ t x * |deriv f x| := fun β hβ => by
    filter_upwards [hM.eventually_const_lt hβ, h0] with x h1 h2
    exact ((lt_div_iff₀ h2).1 (EReal.coe_lt_coe_iff.1 h1)).le
  have below : ∀ β : ℝ, M < (β : EReal) → ∀ᶠ x in l, t x * |deriv f x| ≤ β * f x := fun β hβ => by
    filter_upwards [hM.eventually_lt_const hβ, h0] with x h1 h2
    exact ((div_lt_iff₀ h2).1 (EReal.coe_lt_coe_iff.1 h1)).le
  have pow : ∀ γ : ℝ, ∀ x, 0 < t x → t x ^ γ = t x ^ (γ - 1) * t x := fun γ x hx => by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  have hsd : Def L fun x => σ * deriv f x < 0 := by definable
  rcases hτ with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · -- the ends of the line
    rcases hsd.side hL hl.side with hs | hs
    · rcases lt_trichotomy M 1 with h | h | h
      · refine (noInc ?_).elim
        filter_upwards [below 1 (by simpa using h), hs] with x h1 h2
        rw [hA' x h2]
        linear_combination h1 - (f x - t x * |deriv f x|) * hσ2
      · exact crit hs h
      · obtain ⟨β, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
        have h1 : 1 < β := by exact_mod_cast h1
        have hβ : 0 < β := one_pos.trans h1
        refine Or.inl (sqrt_integrable (γ := (1 + β) / 2) (κ := 1 - (1 + β) / 2 / β) hl hd ht
          (Or.inl ⟨hi, by linarith⟩) ?_ hD0 ?_)
        · rw [sub_pos, div_lt_one hβ]; linarith
        filter_upwards [above β h2, hs, ht] with x h3 h4 h5
        rw [pow ((1 + β) / 2) x h5.1]
        have h6 : (1 + β) / 2 * f x ≤ (1 + β) / 2 / β * (t x * |deriv f x|) := by
          have h8 : (1 + β) / 2 / β * β = (1 + β) / 2 := div_mul_cancel₀ _ hβ.ne'
          have h9 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 + β) / 2 / β by positivity)
          rwa [← mul_assoc, h8] at h9
        have h7 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg h5.1.le ((1 + β) / 2 - 1))
        generalize t x ^ ((1 + β) / 2 - 1) = p at h7 ⊢
        generalize (1 + β) / 2 / β = q at h7 ⊢
        have h8 := hA' x h4
        generalize |deriv f x| = A at h7 h8 ⊢
        rw [h8]
        linear_combination h7 + p * ((1 + β) / 2 * f x - t x * A) * hσ2
    · refine (noInc ?_).elim
      filter_upwards [hs, h0, ht] with x h1 h2 h3
      have h4 : 0 ≤ t x * |deriv f x| := mul_nonneg h3.1.le (abs_nonneg _)
      rw [hA0 x h1]
      linear_combination h2 + h4 - (f x + t x * |deriv f x|) * hσ2
  · -- a side of a point
    rcases hsd.side hL hl.side with hs | hs
    · rcases lt_trichotomy M 1 with h | h | h
      · obtain ⟨β', h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
        have h2 : β' < 1 := by exact_mod_cast h2
        obtain ⟨β, hβ', hβ, hβ1⟩ : ∃ β, β' ≤ β ∧ 0 < β ∧ β < 1 :=
          ⟨max β' (1 / 2), le_max_left _ _, by positivity, max_lt h2 (by norm_num)⟩
        refine Or.inl (sqrt_integrable (γ := (1 + β) / 2) (κ := (1 + β) / 2 / β - 1) hl hd ht
          (Or.inr ⟨hi, by linarith⟩) ?_ hD0 ?_)
        · rw [sub_pos, one_lt_div hβ]; linarith
        filter_upwards [below β (h1.trans_le (by exact_mod_cast hβ')), hs, ht] with x h3 h4 h5
        rw [pow ((1 + β) / 2) x h5.1]
        have h6 : (1 + β) / 2 / β * (t x * |deriv f x|) ≤ (1 + β) / 2 * f x := by
          have h8 : (1 + β) / 2 / β * β = (1 + β) / 2 := div_mul_cancel₀ _ hβ.ne'
          have h9 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 + β) / 2 / β by positivity)
          rwa [← mul_assoc _ β, h8] at h9
        have h7 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg h5.1.le ((1 + β) / 2 - 1))
        generalize t x ^ ((1 + β) / 2 - 1) = p at h7 ⊢
        generalize (1 + β) / 2 / β = q at h7 ⊢
        have h8 := hA' x h4
        generalize |deriv f x| = A at h7 h8 ⊢
        rw [h8]
        linear_combination h7 - p * ((1 + β) / 2 * f x - t x * A) * hσ2
      · exact crit hs h
      · refine (noInc ?_).elim
        filter_upwards [above 1 (by simpa using h), hs] with x h1 h2
        rw [hA' x h2]
        linear_combination h1 + (f x - t x * |deriv f x|) * hσ2
    · refine Or.inl (sqrt_integrable (γ := 1 / 2) (κ := 1) hl hd ht
        (Or.inr ⟨hi, by norm_num⟩) one_pos hD0 ?_)
      filter_upwards [hs, h0, ht] with x h1 h2 h3
      rw [pow (1 / 2) x h3.1]
      have h4 := mul_nonneg (Real.rpow_nonneg h3.1.le (1 / 2 - 1)) h2.le
      generalize t x ^ ((1 : ℝ) / 2 - 1) = p at h4 ⊢
      have h5 := hA0 x h1
      generalize |deriv f x| = A at h5 ⊢
      rw [h5]
      linear_combination 1 / 2 * h4 - p * (1 / 2 * f x + t x * A) * hσ2

end TameBins

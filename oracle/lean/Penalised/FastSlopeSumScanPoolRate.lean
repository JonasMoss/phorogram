module
public import Penalised.FastSlopeSumScanPoolKeep
public import Penalised.FastRawBracket
import Mathlib.Tactic

/-! Match the sharp coefficients of the tilted scans to one frozen
coefficient per optimisation tile. See oracle/notes/response-profile.md,
Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolRate
open Real Set Filter Topology MeasureTheory ScanPooled ScanBlocks
open EventApply EventMeas EventCoeff SlopeSumScanPoolSharp

variable {n : ℕ} {fit : (Fin n → ℝ) → Bins} {μ : Measure (Fin n → ℝ)}
  {y h τ L z z₀ γ D ρ ρ₀ R η ε a₁ a₂ x q U α : ℝ}
  {V : ℕ → ℝ} {ι : Type} {o : ι → ℝ}

private theorem adjust (hL : Tendsto V atTop atTop) (R : ℝ) (he : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ᶠ i in atTop,
      ∀ r ∈ Icc 0 R, ∀ s, |s-r| ≤ δ → ∀ t, |t| ≤ δ →
      ∀ a ∈ Icc 0 (kappa R+6*cStar), |a-kappa r| ≤ 6*cStar*δ →
      ∀ u ∈ ({EventApply.shift (V i),(EventApply.shift (V i))⁻¹} : Set ℝ),
      |a*exp t*u-kappa s| ≤ ε := by
  let g := fun p : ℝ × ℝ => (kappa R+6*cStar)*|exp p.1*p.2-1|
  have hc : ContinuousAt g (0,1) := by unfold g; fun_prop
  have hg : g (0,1) = 0 := by simp [g]
  obtain ⟨b,hb,hg'⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos he)
  let δ := min 1 (min (b/2) (ε/2/(7*cStar)))
  have hc' := star_pos
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < b := ((min_le_right ..).trans (min_le_left ..)).trans_lt (half_lt_self hb)
  have hε : δ*(7*cStar) ≤ ε/2 :=
    (le_div_iff₀ (by positivity : 0 < 7*cStar)).mp ((min_le_right ..).trans (min_le_right ..))
  have hh := EventTile.shift_one hL
  have hh' := hh.inv₀ one_ne_zero
  rw [inv_one] at hh'
  refine ⟨δ,⟨hδ,min_le_left ..⟩,?_⟩
  filter_upwards [hh.eventually (Metric.ball_mem_nhds _ hb),hh'.eventually (Metric.ball_mem_nhds _ hb)]
    with i h₁ h₂ r hr s hs t ht a ha hdev u hu
  have hu' : dist u 1 < b := by
    rcases hu with h|h
    · rwa [h]
    rw [mem_singleton_iff] at h
    rwa [h]
  have hg₀ := hg' (x := (t,u)) (by
    rw [Prod.dist_eq]
    exact max_lt (by simpa only [Real.dist_eq,sub_zero] using ht.trans_lt hδ') hu')
  rw [hg,Real.dist_eq,sub_zero] at hg₀
  have hf : |a*exp t*u-a| ≤ ε/2 := by
    rw [show a*exp t*u-a = a*(exp t*u-1) by ring, abs_mul,abs_of_nonneg ha.1]
    exact (mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _)).trans
      ((le_abs_self (g (t,u))).trans hg₀.le)
  have hsr : |kappa r-kappa s| ≤ δ*cStar := by
    rw [kappa_eq,kappa_eq,show 2*r/3*cStar-2*s/3*cStar = (2/3)*(r-s)*cStar by ring,
      abs_mul,abs_mul,abs_of_pos hc',abs_of_pos (by norm_num : (0:ℝ)<2/3),abs_sub_comm]
    gcongr
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (2:ℝ)/3 ≤ 1)).trans hs
  refine (abs_sub_le _ a _).trans ?_
  have ha' := (abs_sub_le a (kappa r) (kappa s)).trans (add_le_add hdev hsr)
  linarith only [hf,ha',hε]


/-- R is a fixed upper bound on all window radii. The reference radius
and reference offset are fixed for a tile and may change between tiles. -/
theorem freeze (hL : Tendsto V atTop atTop) (R : ℝ) (he : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ᶠ i in atTop, ∀ {η γ ρ ρ₀ z z₀ : ℝ},
      η ∈ Icc 0 δ → γ ∈ Icc 0 δ → ρ ∈ Icc (10*η) R → |ρ-ρ₀| ≤ δ → |z-z₀| ≤ δ →
      (kappa ρ + 6*cStar*η) * rare (z-γ) / EventApply.shift (V i) ≤
        (kappa ρ₀+ε)*rare z₀ ∧
      (kappa ρ₀-ε)*rare z₀ ≤
        (kappa ρ - 6*cStar*η) * rare (z+γ) * EventApply.shift (V i) := by
  obtain ⟨δ,hδ,h⟩ := adjust hL R he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with i hi η γ ρ ρ₀ z z₀ hη hγ hρ hr hz
  have hρ' : 0 ≤ ρ := by linarith only [hρ.1,hη.1]
  rw [abs_sub_comm] at hr
  obtain ⟨hl,hu⟩ := RawBracket.coefficients (r := fun _ => ρ) (y := 0)
    hρ.2 ⟨hη.1,hη.2.trans hδ.2⟩ hρ.1
  have h₀ := star_pos
  have h₁ := hη.1
  have hsmall := mul_le_mul_of_nonneg_left hη.2 (by positivity : 0 ≤ 6*cStar)
  have hi' := hi ρ ⟨hρ',hρ.2⟩ ρ₀ hr
  have hu' := hi' ((z₀-z+γ)/2)
    (by rw [abs_le]; constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2,hγ.1,hγ.2])
    _ hu (by unfold RawBracket.a₂; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; exact hsmall)
    _ (Or.inr (mem_singleton _))
  have hl' := hi' ((z₀-z-γ)/2)
    (by rw [abs_le]; constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2,hγ.1,hγ.2])
    _ hl (by unfold RawBracket.a₁; rw [sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_nonneg (by positivity)]; exact hsmall)
    _ (Or.inl rfl)
  have hup : rare (z-γ) = exp ((z₀-z+γ)/2)*rare z₀ := by
    unfold rare
    rw [← exp_add]
    ring_nf
  have hlow : rare (z+γ) = exp ((z₀-z-γ)/2)*rare z₀ := by
    unfold rare
    rw [← exp_add]
    ring_nf
  have hp : 0 ≤ rare z₀ := (exp_pos _).le
  unfold RawBracket.a₂ at hu'
  unfold RawBracket.a₁ at hl'
  rw [hup,hlow,div_eq_mul_inv]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hu').2 hp]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hl').1 hp]


/-- The two deterministic errors are uniform in the alignment of the
windows, even if the retained cut probability is smaller than D/L^6. -/
theorem compare (hb : Bounds μ fit y h τ L z γ a₁ a₂ D o) (hD : 0 ≤ D)
    {A B : ℝ} (hA : 0 ≤ A)
    (hu : a₂ * rare (z-γ) / EventApply.shift L ≤ B)
    (hl : A ≤ a₁ * rare (z+γ) * EventApply.shift L) :
    μ.real (marks fit (h/L^6) y h (interior L o)) ≤
      B * μ.real (cuts fit (h/L^6) y h (Ioo 0 τ)) + (1+B)*(D/L^6) ∧
    A * μ.real (cuts fit (h/L^6) y h (interior L o)) ≤
      μ.real (marks fit (h/L^6) y h (Ioo 0 τ)) + (1+A)*(D/L^6) := by
  have ht : 0 ≤ D/L^6 := by positivity
  constructor
  · apply hb.1.trans
    refine (add_le_add (mul_le_mul_of_nonneg_right hu (add_nonneg measureReal_nonneg ht))
      le_rfl).trans_eq ?_
    ring
  rcases le_total (D/L^6) (μ.real (cuts fit (h/L^6) y h (interior L o))) with hn|hn
  · linarith only [hb.2,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hn)]
  have hp : 0 ≤ μ.real (marks fit (h/L^6) y h (Ioo 0 τ)) := measureReal_nonneg
  linarith only [hp,ht,mul_le_mul_of_nonneg_left hn hA]

theorem sharp (hL : Tendsto V atTop atTop) (R : ℝ) (he : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ᶠ i in atTop, ∀ {η γ ρ ρ₀ z z₀ : ℝ},
      η ∈ Icc 0 δ → γ ∈ Icc 0 δ → ρ ∈ Icc (10*η) R → |ρ-ρ₀| ≤ δ → |z-z₀| ≤ δ →
      ε ≤ kappa ρ₀ →
      ∀ {n : ℕ} {fit : (Fin n → ℝ) → Bins} {μ : Measure (Fin n → ℝ)} {y h τ D : ℝ},
      0 ≤ D → Bounds μ fit y h τ (V i) z γ (kappa ρ-6*cStar*η) (kappa ρ+6*cStar*η)
        D (EventGrid.origin τ (V i)) →
      let A := (kappa ρ₀-ε)*rare z₀
      let B := (kappa ρ₀+ε)*rare z₀
      let cut := h/(V i)^6
      μ.real (marks fit cut y h (EventGrid.grid τ (V i))) ≤
        B * μ.real (cuts fit cut y h (Ioo 0 τ)) + (1+B)*(D/(V i)^6) ∧
      A * μ.real (cuts fit cut y h (EventGrid.grid τ (V i))) ≤
        μ.real (marks fit cut y h (Ioo 0 τ)) + (1+A)*(D/(V i)^6) := by
  obtain ⟨δ,hδ,h⟩ := freeze hL R he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with i hi η γ ρ ρ₀ z z₀ hη hγ hρ hr hz hk n fit μ y h τ D hD hb
  obtain ⟨hu,hl⟩ := hi hη hγ hρ hr hz
  exact compare hb hD (mul_nonneg (sub_nonneg.mpr hk) (exp_pos _).le) hu hl

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolRate

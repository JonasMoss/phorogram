module
public import Penalised.FastSlopeSumScanPool
public import Penalised.FastEventCoeff
import Mathlib.Tactic

/-! Uniform sharp bounds for the tilted scan. The surcharge can vary
with every window on a logarithmic scale. See oracle/notes/rare-exterior.md,
Tilted fits on an interior window. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolSharp
open Real Set Filter Topology MeasureTheory ScanPooled ScanBlocks
open EventApply EventMeas EventCoeff SlopeSumScanPool

variable {n : ℕ} {f F : ℝ → ℝ} {y h τ σ κ c L z Z H d e tol lo up l u : ℝ}
  {fit : (Fin n → ℝ) → Bins} {E : Set (Fin n → ℝ)}
  {s : ScanPooled.Setup f F y h τ σ κ c L n} {ht : 0 < OuterGain.core L}

theorem relax (h : Covered s fit E z Z H d e tol lo up ht) (hl : l ≤ lo) (hu : up ≤ u) :
    Covered s fit E z Z H d e tol l u ht := by
  intro I μ k
  obtain ⟨tab,hpar,hok⟩ := h I μ k
  refine ⟨tab,hpar,?_⟩
  filter_upwards [hok] with ω hω hX hm hex
  have hsrc := hω hX hm hex
  refine ⟨hsrc.select,?_,hsrc.inverse,?_⟩
  · intro o ho hend good t ht a b r hc hn
    obtain ⟨h₀,i,v,k,S,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hsrc.expose o ho hend good t ht a b r hc hn
    exact ⟨h₀,i,v,k,S,h₁,h₂,h₃,h₄,h₅,hl.trans h₆⟩
  intro o ho hend good hdec
  refine (hsrc.forced o ho hend good hdec).imp_right ?_
  rintro ⟨i,k,S,h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨i,k,S,h₁,h₂,h₃,h₄,h₅.trans hu⟩

def Bounds {ι : Type} (μ : Measure (Fin n → ℝ)) (fit : (Fin n → ℝ) → Bins)
    (y h τ L z γ a₁ a₂ D : ℝ) (o : ι → ℝ) : Prop :=
  let cut := h/L^6
  let M := fun I => μ.real (marks fit cut y h I)
  let N := fun I => μ.real (cuts fit cut y h I)
  let bad := D/L^6
  let S := interior L o
  M S ≤ a₂ * rare (z-γ) / EventApply.shift L * (N (Ioo 0 τ) + bad) + bad ∧
    a₁ * rare (z+γ) * EventApply.shift L * (N S - bad) - bad ≤ M (Ioo 0 τ)

theorem bracket {ι : Type} {μ : Measure (Fin n → ℝ)} {γ a₁ a₂ D : ℝ} {o : ι → ℝ}
    (he : Bounds μ fit y h τ L z γ a₁ a₂ D o) (hD : 0 ≤ D)
    (hl : 0 ≤ l) (hl' : l ≤ a₁) (hu : a₂ ≤ u) :
    Bounds μ fit y h τ L z γ l u D o := by
  have hq : 0 ≤ EventApply.shift L := (exp_pos _).le
  have ht : 0 ≤ D/L^6 := by positivity
  dsimp only [Bounds] at he ⊢
  constructor
  · refine he.1.trans ?_
    have : 0 ≤ rare (z-γ) := (exp_pos _).le
    gcongr
  let R := μ.real (cuts fit (h/L^6) y h (interior L o)) - D/L^6
  rcases le_total 0 R with hp|hp
  · refine le_trans ?_ he.2
    have : 0 ≤ rare (z+γ) := (exp_pos _).le
    gcongr
  have hnon := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hl (show 0 ≤ rare (z+γ) from (exp_pos _).le)) hq) hp
  exact ((sub_le_self _ ht).trans hnon).trans measureReal_nonneg

variable {V x : ℕ → ℝ} {a₁ a₂ η γ : ℝ}

/-- Since the scan estimate applies to every sequence of levels, one
row threshold works throughout each logarithmic band. -/
theorem bands (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0)) (b : ℝ)
    {P : ℕ → ℝ → Prop}
    (hP : ∀ y : ℕ → ℝ, Tendsto y atTop atTop →
      Tendsto (fun i => y i / V i) atTop (𝓝 0) → ∀ᶠ i in atTop, P i (y i)) :
    ∀ᶠ i in atTop, ∀ z ∈ Icc (x i) (x i+b*log (V i)), P i z := by
  classical
  let A (i : ℕ) := Icc (x i) (x i+b*log (V i))
  have h (i) : ∃ y, x i ≤ y ∧ y ≤ x i+|b| * |log (V i)| ∧ (P i y → ∀ z ∈ A i, P i z) := by
    by_cases h₀ : ∀ z ∈ A i, P i z
    · exact ⟨x i,le_rfl,le_add_of_nonneg_right (by positivity),fun _ => h₀⟩
    push Not at h₀
    obtain ⟨z,hz,hz'⟩ := h₀
    exact ⟨z,hz.1,hz.2.trans (add_le_add le_rfl (by rw [← abs_mul]; exact le_abs_self _)),
      fun hp => (hz' hp).elim⟩
  choose y h₁ h₂ h₃ using h
  have hy := tendsto_atTop_mono h₁ hx
  have hlog : Tendsto (fun i => log (V i)/V i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have htop := hs.add (hlog.abs.const_mul |b|)
  simp only [abs_zero,mul_zero,add_zero] at htop
  have hz : Tendsto (fun i => y i/V i) atTop (𝓝 0) := by
    have hp := hL.eventually (eventually_gt_atTop 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs htop ?_ ?_
    · filter_upwards [hp] with i hi
      exact div_le_div_of_nonneg_right (h₁ i) hi.le
    filter_upwards [hp] with i hi
    rw [abs_div,abs_of_pos hi,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (h₂ i) hi.le
  filter_upwards [hP y hy hz] with i hi using h₃ i hi


/-- Comparison at a single scan offset and a fixed bracket for both
anchor coefficients. D/L^6 pays for the exception and both couplings. -/
def At (L z H γ lo up a₁ a₂ : ℝ) : Prop :=
  ∀ {n : ℕ} {f F : ℝ → ℝ} {y h τ σ κ c : ℝ}
    {s : ScanPooled.Setup f F y h τ σ κ c L n}
    {Z d e tol D : ℝ} {fit : (Fin n → ℝ) → Bins} {E : Set (Fin n → ℝ)}
    {ht : 0 < OuterGain.core L},
    Covered s fit E z Z H d e tol lo up ht →
    0 < d → 0 < ScanMargin.margin L → 4*ScanMargin.margin L ≤ OuterGain.core L →
    Z*log L ≤ (log L)^2 → tol+3*e < γ → Observable fit (data f n) → MeasurableSet E →
    (data f n).real E + charge κ τ L + 2/L^6 ≤ D/L^6 →
    ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ L o →
      Bounds (data f n) fit y h τ L z γ a₁ a₂ D o

theorem fixed (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0)) (H γ : ℝ)
    (hl : 0 < lo) (hu : 0 < up) (ha : 0 ≤ a₁)
    (ha' : a₁ < 16*cStar/up^2) (hb : 16*cStar/lo^2 < a₂) :
    ∀ᶠ i in atTop, At (V i) (x i) H γ lo up a₁ a₂ := by
  filter_upwards [SlopeSumScanPool.upper hL hx hs hl tendsto_const_nhds hb H γ,
    SlopeSumScanPool.lower hL hx hs hu tendsto_const_nhds ha ha' H γ]
    with i hi hj n f F y h τ σ κ c s Z d e tol D fit E ht cover hd hm hr hZ he obs hE hbad
      ι hι o pack
  have hu' := hi cover hd hm hZ he obs hE pack
  have hl' := hj cover hm hr he.le obs hE pack
  have hbad' := (le_add_of_nonneg_right (by positivity : 0 ≤ 2/(V i)^6)).trans hbad
  have hpos' : 0 < a₂ := lt_trans (by unfold cStar; positivity) hb
  have hnon : 0 ≤ a₂ * rare (x i-γ) / EventApply.shift (V i) := by
    unfold rare EventApply.shift ScanTile.penalty
    positivity
  have hnon' : 0 ≤ a₁ * rare (x i+γ) * EventApply.shift (V i) := by
    unfold rare EventApply.shift ScanTile.penalty
    positivity
  dsimp only [Bounds] at hu' hl' ⊢
  constructor
  · linarith only [hu',hbad,mul_le_mul_of_nonneg_left hbad' hnon]
  · linarith only [hl',hbad',mul_le_mul_of_nonneg_left hbad hnon']

/-- The window can be chosen after the row, and the score threshold
after the window. The same pair of sharp coefficients works at every
shift in the logarithmic range. -/
theorem uniform (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0)) (hη : 0 < η) (R H γ b : ℝ) :
    ∀ᶠ i in atTop, ∀ z ∈ Icc (x i) (x i+b*log (V i)),
      ∀ ρ ∈ Icc (10*η) R, ∀ a > (0:ℝ), a^2*ρ^3 = 6 →
        At (V i) z H γ (a*(2*ρ-3*η)) (a*(2*ρ+3*η))
          (kappa ρ - 6*cStar*η) (kappa ρ + 6*cStar*η) := by
  obtain ⟨S,lo,up,a₁,a₂,hpos,hcover⟩ :=
    finite_cover hη (isCompact_Icc (a := 10*η) (b := R)) (fun _ hr => hr.1)
  apply bands hL hx hs b
  intro Y hy hy'
  have he := (eventually_all_finset S).mpr fun r hr =>
    fixed hL hy hy' H γ (hpos r hr).1 (hpos r hr).2.1
      (hpos r hr).2.2.1 (hpos r hr).2.2.2.1 (hpos r hr).2.2.2.2
  filter_upwards [he,hL.eventually (eventually_ge_atTop 1)]
    with i hi hlevel ρ hρ a ha heq n f F y h τ σ κ c s Z d e tol D fit E ht cover hd hm hr
      hZ herr obs hE hbad ι hι o pack
  obtain ⟨r,hr',hc⟩ := hcover ρ hρ
  obtain ⟨hl,hu,h₁,h₂⟩ := hc a ha heq
  have hmin : 0 ≤ kappa ρ - 6*cStar*η := by
    rw [kappa_eq]
    linarith only [mul_le_mul_of_nonneg_left hρ.1 star_pos.le,mul_pos star_pos hη]
  have hD : 0 ≤ D := by
    have hp := zero_lt_one.trans_le hlevel
    have hq : 0 ≤ charge κ τ (V i) := by
      exact add_nonneg s.cost_nonneg (OuterPool.extra_nonneg s)
    have h : 0 ≤ D/(V i)^6 := (show 0 ≤ (data f n).real E + charge κ τ (V i) + 2/(V i)^6
      by positivity).trans hbad
    simpa only [zero_mul] using (le_div_iff₀ (pow_pos hp _)).mp h
  exact bracket (hi r hr' (relax cover hl hu) hd hm hr hZ herr obs hE hbad pack)
    hD hmin h₁ h₂

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolSharp

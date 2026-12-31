import Survey.Basic
import Threshold.Final
import EdgePlaces.Share
import SmallClaims.Curve
import PriceLaw.Gain
import FewKnots.Main
import PhiFinite.LawFinal
import MenuSharp.Main
import MenuOrder.Upper
import Information.Positive

/-! # Curves of loss per natural length

The words for `Survey/Edges.lean`, and the links to the libraries. They serve the statements of oracle/entries/oracle-loss.md about limited numbers of bins and about lists of
allowed edges, called menus. They have one form. A *natural length* at x is (f/(n f'²))^(1/3). An oracle
with r bins, or allowed edges, per natural length has a least loss ψ(r) per natural length, and its
whole loss is n^(-2/3) times the integral of θ f ψ(r). The curve ψ depends on the kind of oracle only. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Survey
variable {f ρ : ℝ → ℝ}

/-! ## Definitions -/

/-- θ(x) = (f'²/f)^(1/3). There are θ(x) n^(1/3) natural lengths per unit of length at x. It is 0
where f' = 0 or f = 0. -/
def natural (f : ℝ → ℝ) (x : ℝ) : ℝ := (deriv f x^2 / f x)^(1/3:ℝ)

/-- ∫ θ f ψ(r): the limit of n^(2/3) times the loss, if a natural length with `r` edges costs `ψ r`. -/
def total (f : ℝ → ℝ) (ψ : ℝ → ℝ≥0∞) (r : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (natural f x * f x) * ψ (r x)

/-- The curve φ of the menus. `phi r` is the least mean cost per unit of length in the model of
`Survey.constant`, when the edges must lie on a grid with `r` points per unit of length. No statement
in this folder proves that description. -/
def menuCurve (r : ℝ) : ℝ≥0∞ :=
  if 0 < r then ENNReal.ofReal (OracleCount.GridGeneral.phi r) else ⊤

/-- The curve E of the oracle with a limited number of bins. `priceP s` is the least mean cost per unit
of length in the same model when each bin costs `s` more, and E(r) is the largest of
`priceP s - r s` over s ≥ 0. No statement in this folder proves that description. -/
def binCurve (r : ℝ) : ℝ≥0∞ := OracleCount.EdgePlaces.freeE r

/-- `ρ` is a density on [0,1], used to place edges. -/
structure EdgeDensity (ρ : ℝ → ℝ) : Prop where
  integrable : IntegrableOn ρ (Icc 0 1)
  nonneg : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), 0 ≤ ρ x
  mass : ∫ x in Icc (0:ℝ) 1, ρ x = 1

/-- The menu of `G` cells with the density `ρ`: the integral of `ρ` over each cell is 1/G. If ρ is 0 on an
interval, more points than needed are allowed. The theorems take ρ ≥ c > 0. -/
def menu (ρ : ℝ → ℝ) (G : ℕ) : Set ℝ :=
  {x | x ∈ Icc (0:ℝ) 1 ∧ ∃ i ≤ G, ∫ t in (0:ℝ)..x, ρ t = i / G}

/-- The menus with `K` cells: sets of K + 1 allowed edges, the points 0 and 1 among them. -/
def menus (K : ℕ) : Set (Finset ℝ) := {M | (M : Set ℝ) ⊆ Icc 0 1 ∧ 0 ∈ M ∧ 1 ∈ M ∧ M.card = K + 1}

/-- The number of edges per natural length, if there are `l n^(1/3)` edges with the density `ρ`. -/
def perLength (f ρ : ℝ → ℝ) (l x : ℝ) : ℝ := l * ρ x / natural f x

/-- The least total loss with `l n^(1/3)` edges, over all densities of the edges. -/
def least (f : ℝ → ℝ) (ψ : ℝ → ℝ≥0∞) (l : ℝ) : ℝ≥0∞ :=
  ⨅ ρ : {ρ : ℝ → ℝ // EdgeDensity ρ}, total f ψ (perLength f ρ l)

/-- I_p = ∫ θ f^(1/(1+p)). -/
def powerSum (f : ℝ → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (natural f x * f x^(1/(1+p)))

/-- The curve ψ ends at C with an excess of `c r^(-p)`, and then the least total loss ends at C J(f)
with an excess of `c l^(-p) I_p^(1+p)`. -/
structure Tail (ψ : ℝ → ℝ≥0∞) (p c : ℝ) : Prop where
  curve : Tendsto (fun r : ℝ => r^p * ((ψ r).toReal - C)) atTop (𝓝 c)
  total : ∀ {f : ℝ → ℝ}, Density f → NotUniform f → powerSum f p ≠ ⊤ →
    Tendsto (fun l : ℝ => l^p * ((least f ψ l).toReal - C * J f)) atTop
      (𝓝 (c * (powerSum f p).toReal^(1+p)))

/-! ## Links to the libraries -/

open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.EdgePlaces

theorem natural_eq (f : ℝ → ℝ) : natural f = theta f := by
  funext x; rw [natural, theta, sq_abs]

theorem edgeDensity_iff : EdgeDensity ρ ↔ GridGeneral.Alloc ρ := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
  · rw [← unit_eq]; exact h.integrable
  · rw [← unit_eq]; exact h.nonneg
  · rw [← unit_eq]; exact h.mass
  · rw [IntegrableOn, unit_eq]; exact h.int
  · rw [unit_eq]; exact h.nonneg
  · rw [unit_eq]; exact h.mass

theorem EdgeDensity.placement (h : EdgeDensity ρ) {c : ℝ}
    (hc : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), c ≤ ρ x) : GridGeneral.Placement ρ c where
  int := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr h.integrable
  low := by rwa [← unit_eq]
  mass := by
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]; exact h.mass

theorem total_bins (f r : ℝ → ℝ) : total f binCurve r = shareLoss f r := by
  rw [total, unit_eq, natural_eq]; rfl

/-- The cost of a menu, point by point. -/
theorem total_menu (hf : Density f) {l : ℝ} :
    total f menuCurve (perLength f ρ l) = GridGeneral.placeRisk f (deriv f) ρ l := by
  rw [total, unit_eq, GridGeneral.placeRisk]
  refine lintegral_congr_ae ((ScoreWeight.h1_ae hf.h1).mono fun x ⟨h1, h2⟩ => ?_)
  dsimp only
  have hu : natural f x = GridGeneral.unitOf |deriv f x| (f x) := by
    rw [natural, GridGeneral.unitOf, sq_abs]
  by_cases ha : |deriv f x| = 0
  · rw [hu, ha, GridGeneral.placeCost_flat h1, GridGeneral.unitOf_zero, zero_mul, ENNReal.ofReal_zero,
      zero_mul]
  have hb : 0 < f x := h1.lt_of_ne fun h => ha (h2 h.symm)
  have ha : 0 < |deriv f x| := (abs_nonneg _).lt_of_ne' ha
  have ht := GridGeneral.unitOf_pos ha hb
  rw [perLength, hu, menuCurve]
  by_cases hs : 0 < l * ρ x
  · rw [ite_eq_left (div_pos hs ht), GridGeneral.placeCost_pos _ _ hs,
      ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← GridGeneral.gridC_phi ha hb (div_pos hs ht),
      mul_div_cancel₀ _ ht.ne']
  · rw [ite_eq_right (fun h => hs ((div_pos_iff_of_pos_right ht).mp h)),
      GridGeneral.placeCost_none ha hb (not_lt.mp hs),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']

theorem total_placed (hf : Density f) {c l : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hr : GridGeneral.Placement ρ c) : total f menuCurve (perLength f ρ l) =
      ENNReal.ofReal (GridGeneral.placedConst f (deriv f) ρ l) := by
  rw [total_menu hf, ← GridGeneral.ext_placeRisk, hr.placeRisk_eq hf.h1.dens hc hl,
    GridGeneral.ext_placedConst]

/-- More bins never cost more. -/
theorem binCurve_anti {r r' : ℝ} (h : r ≤ r') : binCurve r' ≤ binCurve r :=
  iSup_mono fun s => ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right h s.2])

/-- The bins that are left over can be spread evenly. So the least total loss is that of the library,
where at most `l n^(1/3)` bins are shared in any way. -/
theorem least_bins (hf : Density f) {l : ℝ} (hl : 0 < l) :
    least f binCurve l = ENNReal.ofReal (Budget.budgetG f l) ∧
      ∃ ρ, EdgeDensity ρ ∧ total f binCurve (perLength f ρ l) = least f binCurve l := by
  have hθ := theta_nonneg hf.h1
  have low (ρ : ℝ → ℝ) (hρ : EdgeDensity ρ) :
      ENNReal.ofReal (Budget.budgetG f l) ≤ total f binCurve (perLength f ρ l) := by
    have ha := edgeDensity_iff.mp hρ
    have hle : ∀ᵐ x ∂unitVol, 0 ≤ theta f x * perLength f ρ l x ∧
        theta f x * perLength f ρ l x ≤ l * ρ x := by
      filter_upwards [hθ, ha.nonneg] with x h1 h2
      rw [perLength, natural_eq]
      rcases h1.eq_or_lt with h | h
      · rw [← h, zero_mul]; exact ⟨le_rfl, by positivity⟩
      · rw [mul_div_cancel₀ _ h.ne']; exact ⟨by positivity, le_rfl⟩
    have hm : AEStronglyMeasurable (fun x => theta f x * perLength f ρ l x) unitVol := by
      have h3 := theta_meas hf.h1
      simp only [perLength, natural_eq]
      exact (h3.mul ((ha.int.aemeasurable.const_mul l).div h3)).aestronglyMeasurable
    have hi : Integrable (fun x => theta f x * perLength f ρ l x) unitVol :=
      (ha.int.const_mul l).mono' hm (hle.mono fun x h => by
        rw [Real.norm_of_nonneg h.1]; exact h.2)
    rw [total_bins]
    refine share_lower hf.h1 hl ⟨?_, hi, ?_⟩
    · filter_upwards [hθ, ha.nonneg] with x h1 h2
      rw [perLength, natural_eq]; positivity
    · refine (integral_mono_ae hi (ha.int.const_mul l) (hle.mono fun x h => h.2)).trans_eq ?_
      rw [integral_const_mul, ha.mass, mul_one]
  obtain ⟨⟨r, hr, h⟩, -⟩ := share_least hf.h1 hl
  set m := ∫ x, theta f x * r x ∂unitVol
  have hρ : GridGeneral.Alloc fun x => theta f x * r x / l + (1 - m / l) := by
    have hm := hr.mass
    refine ⟨(hr.int.div_const l).add (integrable_const _), ?_, ?_⟩
    · filter_upwards [hθ, hr.nonneg] with x h1 h2
      have := (div_le_one hl).mpr hm
      have : 0 ≤ theta f x * r x / l := by positivity
      linarith
    · rw [integral_add (hr.int.div_const l) (integrable_const _), integral_div, integral_const]
      have h1 : unitVol.real univ = 1 := by simp [measureReal_def, unitVol]
      rw [h1]
      simp [m]
  have hle : total f binCurve (perLength f (fun x => theta f x * r x / l + (1 - m / l)) l) ≤
      ENNReal.ofReal (Budget.budgetG f l) := by
    rw [h, ← total_bins, total, total, unit_eq]
    refine lintegral_mono_ae (hθ.mono fun x h1 => ?_)
    rw [natural_eq]
    rcases h1.eq_or_lt with h2 | h2
    · simp [← h2]
    · refine mul_le_mul_right (binCurve_anti ?_) _
      rw [perLength, natural_eq, le_div_iff₀ h2, mul_add, mul_div_cancel₀ _ hl.ne']
      have := (div_le_one hl).mpr hr.mass
      nlinarith [mul_nonneg hl.le (sub_nonneg.mpr this)]
  have hE := edgeDensity_iff.mpr hρ
  have he : least f binCurve l = ENNReal.ofReal (Budget.budgetG f l) :=
    le_antisymm ((iInf_le (fun ρ : {ρ // EdgeDensity ρ} => total f binCurve (perLength f ρ l))
      ⟨_, hE⟩).trans hle) (le_iInf fun ρ => low ρ.1 ρ.2)
  exact ⟨he, _, hE, le_antisymm (hle.trans_eq he.symm) (he ▸ low _ hE)⟩

theorem budget_nonneg (hf : Density f) {l : ℝ} (hl : 0 < l) : C * J f ≤ Budget.budgetG f l := by
  have h := Budget.budgetG_ge_zero hf.h1 hl
  rwa [Budget.priceG_free] at h

theorem powerSum_eq (hf : Density f) (p : ℝ) : powerSum f p = edgeInt f p := by
  rw [powerSum, unit_eq, edgeInt, natural_eq]
  exact lintegral_congr_ae ((edgeW_eq hf.h1 p).mono fun x hx => by dsimp only; rw [hx])

theorem limit_pos (hf : Density f) (hu : NotUniform f) : 0 < C * J f :=
  mul_pos sharpC_pos (Information.J_pos hf.h1 hu)

theorem total_ge (hf : Density f) {ψ : ℝ → ℝ≥0∞} (hψ : ∀ r, ENNReal.ofReal C ≤ ψ r) (r : ℝ → ℝ) :
    ENNReal.ofReal (C * J f) ≤ total f ψ r := by
  have h1 : ∫⁻ x, ENNReal.ofReal (natural f x * f x) ∂unitVol = ENNReal.ofReal (J f) := by
    have hi : Integrable (fun x => (f x * |deriv f x|)^(2/3:ℝ)) unitVol :=
      (Information.riskDensity_integrable hf.h1).1
    rw [J, intervalIntegral.integral_of_le zero_le_one]
    change _ = ENNReal.ofReal (∫ x, (f x * |deriv f x|)^(2/3:ℝ) ∂unitVol)
    rw [ofReal_integral_eq_lintegral_ofReal hi]
    · refine lintegral_congr_ae ((theta_mul hf.h1).mono fun x hx => ?_)
      dsimp only; rw [natural_eq, hx]
    · filter_upwards [ScoreWeight.h1_ae hf.h1] with x hx
      exact Real.rpow_nonneg (mul_nonneg hx.1 (abs_nonneg _)) _
  have hJ : 0 ≤ J f := intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    Real.rpow_nonneg (mul_nonneg (hf.nonneg x hx) (abs_nonneg _)) _
  rw [mul_comm, ENNReal.ofReal_mul hJ, ← h1, total, unit_eq,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => mul_le_mul_right (hψ _) _

theorem menuCurve_ge (r : ℝ) : ENNReal.ofReal C ≤ menuCurve r := by
  rw [menuCurve]
  split_ifs with h
  · exact ENNReal.ofReal_le_ofReal (GridGeneral.sharpC_lt_phi h).le
  · exact le_top

theorem binCurve_ge (r : ℝ) : ENNReal.ofReal C ≤ binCurve r := by
  have h := EdgePlaces.le_conj Budget.priceP r le_rfl
  rwa [mul_zero, sub_zero, Budget.priceP_zero] at h

/-- **Curves with the same end give limits with the same end.** The least total loss is at least C J(f)
for each kind of oracle. -/
theorem least_ge (hf : Density f) {ψ : ℝ → ℝ≥0∞} (hψ : ∀ r, ENNReal.ofReal C ≤ ψ r) (l : ℝ) :
    ENNReal.ofReal (C * J f) ≤ least f ψ l := le_iInf fun _ => total_ge hf hψ _

theorem placed_risk (hf : Density f) (hu : NotUniform f) {c l : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hr : GridGeneral.Placement ρ c) : C * J f ≤ GridGeneral.placedConst f (deriv f) ρ l ∧
      least f menuCurve l ≤ ENNReal.ofReal (GridGeneral.placedConst f (deriv f) ρ l) := by
  have h0 := total_placed hf hc hl hr
  constructor
  · have h1 := total_ge hf menuCurve_ge (perLength f ρ l)
    rw [h0, ENNReal.ofReal_le_ofReal_iff'] at h1
    exact h1.resolve_right (limit_pos hf hu).not_ge
  · rw [← h0]
    exact iInf_le (fun ρ : {ρ // EdgeDensity ρ} => total f menuCurve (perLength f ρ l))
      ⟨ρ, edgeDensity_iff.mpr (hr.alloc hc.le)⟩

theorem powerSum_half (hf : Density f) : (powerSum f (1/2)).toReal = ScoreWeight.scoreJ f := by
  rw [powerSum_eq hf, ScoreWeight.scoreJ_eq, edgeInt,
    ← integral_eq_lintegral_of_nonneg_ae (edgeW_nonneg hf.h1 _) (edgeW_meas hf.h1 _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [edgeW, ScoreWeight.scoreW]
  rw [mul_comm]
  norm_num

theorem powerSum_finite (hf : Density f) {p : ℝ} (hp : 0 < p) (h : p ≤ 2) : powerSum f p ≠ ⊤ := by
  rw [powerSum_eq hf]; exact edgeInt_le_two hf.h1 hp h

/-- A menu with K cells is an increasing list of points. -/
theorem mesh_surj {K : ℕ} (M : menus K) :
    ∃ p : {p : ℕ → ℝ // GridGeneral.Mesh p K}, GridGeneral.meshSet p.1 K = (M : Set ℝ) := by
  obtain ⟨M, h1, h2, h3, h4⟩ := M
  let q := M.orderEmbOfFin h4
  let p (i : ℕ) : ℝ := if h : i < K + 1 then q ⟨i, h⟩ else 0
  have hp (i : ℕ) (h : i < K + 1) : p i = q ⟨i, h⟩ := dite_eq_left h
  have hset : GridGeneral.meshSet p K = (M : Set ℝ) := by
    ext x
    rw [← Finset.range_orderEmbOfFin M h4]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega⟩, (hp i _).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by omega, (hp i i.2).symm⟩
  refine ⟨⟨p, fun i j hij hj => ?_, ?_, ?_⟩, hset⟩
  · rw [hp i (by omega), hp j (by omega)]
    exact q.strictMono hij
  · have h5 : (0:ℝ) ∈ GridGeneral.meshSet p K := hset ▸ h2
    obtain ⟨i, hi, h6⟩ := h5
    refine le_antisymm ?_ ?_
    · rw [h6, hp 0 (by omega), hp i (by omega)]
      exact q.monotone (Nat.zero_le i)
    · exact (h1 (hset ▸ ⟨0, by omega, rfl⟩ : p 0 ∈ (M : Set ℝ))).1
  · have h5 : (1:ℝ) ∈ GridGeneral.meshSet p K := hset ▸ h3
    obtain ⟨i, hi, h6⟩ := h5
    refine le_antisymm ?_ ?_
    · exact (h1 (hset ▸ ⟨K, le_rfl, rfl⟩ : p K ∈ (M : Set ℝ))).2
    · rw [h6, hp K (by omega), hp i (by omega)]
      exact q.monotone (Fin.mk_le_mk.mpr hi)

/-- The least value over the menus is that over the meshes of the library. -/
theorem iInf_menus {K : ℕ} (F : Set ℝ → ℝ) :
    ⨅ p : {p : ℕ → ℝ // GridGeneral.Mesh p K}, F (GridGeneral.meshSet p.1 K) =
      ⨅ M : menus K, F (M : Finset ℝ) := by
  have h (p : {p : ℕ → ℝ // GridGeneral.Mesh p K}) :
      ∃ M : menus K, (M : Set ℝ) = GridGeneral.meshSet p.1 K := by
    obtain ⟨p, hp⟩ := p
    have hinj : Set.InjOn p (Finset.range (K+1)) := fun i hi j hj h => by
      simp only [Finset.coe_range, mem_Iio] at hi hj
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (hp.lt i j h1 (by omega)).ne
      · exact h1
      · exact absurd h (hp.lt j i h1 (by omega)).ne'
    have hset : (((Finset.range (K+1)).image p : Finset ℝ) : Set ℝ) = GridGeneral.meshSet p K := by
      ext x
      simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio, GridGeneral.meshSet,
        mem_ofPred_eq, Nat.lt_succ_iff, eq_comm]
    have hmono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) : p i ≤ p j := by
      rcases hij.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (hp.lt i j h hj).le
    refine ⟨⟨(Finset.range (K+1)).image p, ?_, ?_, ?_, ?_⟩, hset⟩
    · rw [hset]
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨hp.first ▸ hmono (Nat.zero_le i) hi, hp.last ▸ hmono hi le_rfl⟩
    · exact Finset.mem_image.mpr ⟨0, by simp, hp.first⟩
    · exact Finset.mem_image.mpr ⟨K, by simp, hp.last⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  choose q hq using h
  have hs : Function.Surjective q := fun M => by
    obtain ⟨p, hp⟩ := mesh_surj M
    exact ⟨p, Subtype.ext (Finset.coe_injective ((hq p).trans hp))⟩
  rw [← hs.iInf_comp]
  exact iInf_congr fun p => by rw [hq p]

/-- The edges of a menu other than 0 and 1. -/
theorem inner_edges {K : ℕ} {M : Finset ℝ} (hM : M ∈ menus K) :
    ((M \ {0,1} : Finset ℝ) : Set ℝ) ∪ {0,1} = M ∧ ((M \ {0,1} : Finset ℝ) : Set ℝ) ⊆ Icc 0 1 ∧
      (M \ {0,1}).card ≤ K := by
  obtain ⟨h1, h2, h3, h4⟩ := hM
  have h5 : ({0,1} : Finset ℝ) ⊆ M := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  refine ⟨?_, (Finset.coe_subset.mpr Finset.sdiff_subset).trans h1, ?_⟩
  · rw [← Finset.coe_pair, ← Finset.coe_union, Finset.sdiff_union_of_subset h5]
  · have h6 := Finset.card_sdiff_add_card_eq_card h5
    have h7 : ({0,1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
    omega

end Survey

module

public import Information.SharpUpDesign
public import Information.Mix
public import Information.Rate
import Mathlib.Tactic

@[expose] public section

/-! # Menus with a label for each block

The block J of length 1/N gets the label `lab (J/N)` = ν, and a menu of ν+1 partitions, one layout
of a finite list. If `lab` is locally constant almost everywhere then the risk and the log size
of the menu converge to integrals. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk GeneralPilot
variable {f g : ℝ → ℝ} {T n J ν : ℕ} {x : ℝ}

/-- A family of ν+1 routes over k cells. -/
structure Layout (ν : ℕ) where
  k : ℕ
  hk : 0 < k
  F : Fin (ν+1) → CostFun
  hF : ∀ i, Route 0 k (F i)

namespace Layout
def cost (L : Layout ν) (f : ℝ → ℝ) (n N J : ℕ) : ℝ := routeCost f n N J L.k L.F
def risk (L : Layout ν) (a b : ℝ) (T : ℕ) : ℝ := routeRisk a b T L.k L.F
end Layout

/-- One bin. -/
def oneLayout (ν : ℕ) : Layout ν := ⟨1, one_pos, fun _ c => c 0 1, fun _ => Route.single one_pos⟩

theorem oneLayout_cost (hD : Dens f g) (hn : 0 < n) {N : ℕ} (hJ : J < N) (ν : ℕ) :
    (oneLayout ν).cost f n N J ≤ oneBin f g N n J := by
  refine le_trans (integral_mono (g := fun X => blockCost f X N 1 J 0 1)
    (bestCost_integrable (k := 1) (oneLayout ν).hF fun i j hij hj => cost_int hD hn hJ hij hj)
    (cost_int hD hn hJ one_pos le_rfl) fun X => bestCost_le _ _ 0) ?_
  refine le_trans (le_of_eq ?_) (integral_blockOpt_le hD hn Nat.one_pos hJ)
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp [blockOpt, opt]

/-- Least of the first R+1 values. -/
def least (R : ℕ) (h : ℕ → ℝ) : ℝ := (Finset.range (R+1)).inf' ⟨0, by simp⟩ h

theorem least_le {R β : ℕ} (h : ℕ → ℝ) (hβ : β ≤ R) : least R h ≤ h β :=
  Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hβ))

theorem least_nonneg {R : ℕ} {h : ℕ → ℝ} (h0 : ∀ β, 0 ≤ h β) : 0 ≤ least R h :=
  Finset.le_inf' _ _ fun β _ => h0 β

theorem least_attained (R : ℕ) (h : ℕ → ℝ) : ∃ β, least R h = h β := by
  obtain ⟨β,_,hβ⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (R+1)) ⟨0, by simp⟩ h
  exact ⟨β,hβ⟩

theorem least_tendsto (R : ℕ) {h : ℕ → ℕ → ℝ} {h' : ℕ → ℝ}
    (hh : ∀ β, Tendsto (fun n => h n β) atTop (𝓝 (h' β))) :
    Tendsto (fun n => least R (h n)) atTop (𝓝 (least R h')) :=
  Tendsto.finset_inf'_nhds_apply _ fun β _ => hh β

variable (des : ∀ ν : ℕ, ℕ → Layout ν) (lab : ℝ → ℕ) (R : ℕ)

def labCost (f : ℝ → ℝ) (T n J : ℕ) : ℝ :=
  least R fun β => (des (lab ((J:ℝ)/blocks T n)) β).cost f n (blocks T n) J

def labRisk (ν : ℕ) (a b : ℝ) (T : ℕ) : ℝ := least R fun β => (des ν β).risk a b T

theorem labCost_nonneg (f : ℝ → ℝ) (T n J : ℕ) : 0 ≤ labCost des lab R f T n J :=
  least_nonneg fun β => routeCost_nonneg f n _ J (des _ β).hF

theorem labRisk_nonneg (ν : ℕ) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (T : ℕ) :
    0 ≤ labRisk des R ν a b T :=
  least_nonneg fun β => routeRisk_nonneg a hb (des _ β).hF

variable {des lab R}

theorem lab_eventually (hT : 0 < T) (hx : x ∈ Ico (0:ℝ) 1) (hl : ∀ᶠ y in 𝓝 x, lab y = lab x) :
    ∀ᶠ n in atTop, lab ((⌊(blocks T n:ℝ)*x⌋₊:ℝ)/blocks T n) = lab x :=
  (block_point_tendsto hT hx.1 (Eventually.of_forall fun n =>
    ⟨le_rfl, by gcongr; linarith⟩)).eventually hl

theorem labCost_limit (hD : Dens f g) (hT : 0 < T) (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) (hl : ∀ᶠ y in 𝓝 x, lab y = lab x) :
    Tendsto (fun n => labCost des lab R f T n ⌊(blocks T n:ℝ)*x⌋₊) atTop
      (𝓝 (labRisk des R (lab x) a (f x) T)) := by
  refine (least_tendsto R fun β =>
    routeCost_limit hD hT (des (lab x) β).hk hx hd (des (lab x) β).hF).congr' ?_
  filter_upwards [lab_eventually hT hx hl] with n hn
  unfold labCost
  rw [hn]; rfl

theorem density_facts (hD : Dens f g) : Integrable f unitVol ∧ Integrable (fun x => g x^2) unitVol ∧
    ∫ x, f x ∂unitVol = 1 := by
  refine ⟨(hD.cont.intervalIntegrable 0 1).1, (hD.sq 0 1).1, ?_⟩
  have h1 := hD.mass
  rwa [intervalIntegral.integral_of_le zero_le_one] at h1

theorem lab_average (hD : Dens f g) (hT : 0 < T) (h0 : ∀ ν, des ν 0 = oneLayout ν)
    (hl : ∀ᵐ x ∂unitVol, ∀ᶠ y in 𝓝 x, lab y = lab x) :
    Tendsto (fun n => (∑ J ∈ Finset.range (blocks T n), labCost des lab R f T n J) / blocks T n)
      atTop (𝓝 (∫ x, labRisk des R (lab x) (g x) (f x) T ∂unitVol)) ∧
    Integrable (fun x => labRisk des R (lab x) (g x) (f x) T) unitVol := by
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  obtain ⟨hf,hg,hf1⟩ := density_facts hD
  have hG : ∫ x, ((T:ℝ)^3 * g x ^ 2 + f x) ∂unitVol = (T:ℝ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 := by
    rw [integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, hf1]
    rfl
  have hle (n J : ℕ) (hn : 0 < n) (hJ : J < blocks T n) :
      labCost des lab R f T n J ≤ oneBin f g (blocks T n) n J := by
    refine (least_le _ R.zero_le).trans ?_
    rw [h0]
    exact oneLayout_cost hD hn hJ _
  have a1 (n : ℕ) : AEStronglyMeasurable
      (fun x => labCost des lab R f T (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊) unitVol :=
    (step_measurable _ _).aestronglyMeasurable
  have a2 (n : ℕ) : ∀ᵐ x ∂unitVol, labCost des lab R f T (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊ ≤
      oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊ :=
    (ae_hasDeriv hD).mono fun x hx => hle _ _ n.succ_pos (floor_lt hx.1 (hN n))
  have a3 : ∀ᵐ x ∂unitVol, Tendsto (fun n => labCost des lab R f T (n+1)
      ⌊(blocks T (n+1):ℝ) * x⌋₊) atTop (𝓝 (labRisk des R (lab x) (g x) (f x) T)) := by
    filter_upwards [ae_hasDeriv hD, hl] with x hx hlx
    exact (labCost_limit hD hT hx.1 hx.2.1 hlx).comp (tendsto_add_atTop_nat 1)
  have a4 : ∀ᵐ x ∂unitVol, Tendsto (fun n => oneBin f g (blocks T (n+1)) (n+1)
      ⌊(blocks T (n+1):ℝ) * x⌋₊) atTop (𝓝 ((T:ℝ)^3 * g x ^ 2 + f x)) :=
    (ae_hasDeriv hD).mono fun x hx =>
      (oneBin_tendsto hD hT hx.1 hx.2.2).comp (tendsto_add_atTop_nat 1)
  have iG : Integrable (fun x => (T:ℝ)^3 * g x ^ 2 + f x) unitVol := (hg.const_mul _).add hf
  have h := pratt (μ := unitVol) a1 (fun n => step_integrable _ _) iG
    (fun n => ae_of_all _ fun _ => labCost_nonneg _ _ _ _ _ _ _) a2 a3 a4 (by
      rw [hG]
      simp only [fun n => oneBin_integral hD (hN n) (n+1)]
      exact (((scale_cube_tendsto hT).mul_const _).add_const 1).comp (tendsto_add_atTop_nat 1))
  refine ⟨(tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_), ?_⟩
  · exact step_integral (labCost des lab R f T (n+1)) (hN n)
  · refine iG.mono' (aestronglyMeasurable_of_tendsto_ae _ a1 a3) ?_
    filter_upwards [ae_all_iff.mpr a2, a3, a4] with x b2 b3 b4
    rw [Real.norm_of_nonneg (labRisk_nonneg _ _ _ _ (hD.nonneg x) _)]
    exact le_of_tendsto_of_tendsto' b3 b4 b2

/-- Mean log size of the labels. -/
theorem lab_log (hT : 0 < T) {B : ℕ} (hB : ∀ x, lab x ≤ B)
    (hl : ∀ᵐ x ∂unitVol, ∀ᶠ y in 𝓝 x, lab y = lab x) :
    Tendsto (fun n => (∑ J ∈ Finset.range (blocks T n),
      Real.log ((lab ((J:ℝ)/blocks T n):ℝ)+1)) / blocks T n) atTop
      (𝓝 (∫ x, Real.log ((lab x:ℝ)+1) ∂unitVol)) := by
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  have h := tendsto_integral_of_dominated_convergence (μ := unitVol)
    (F := fun n x => Real.log ((lab ((⌊(blocks T (n+1):ℝ)*x⌋₊:ℝ)/blocks T (n+1)):ℝ)+1))
    (f := fun x => Real.log ((lab x:ℝ)+1)) (fun _ => Real.log ((B:ℝ)+1))
    (fun n => (step_measurable (fun J => Real.log ((lab ((J:ℝ)/blocks T (n+1)):ℝ)+1))
      _).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by simp))]
      exact Real.log_le_log (by positivity) (by gcongr; exact hB _))
    (by
      filter_upwards [hl, (ae_restrict_mem measurableSet_Ioc : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1),
        (ae_restrict_of_ae (Measure.ae_ne volume 1) : ∀ᵐ x ∂unitVol, x ≠ 1)] with x h1 h2 h3
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_add_atTop_nat 1).eventually
        (lab_eventually hT ⟨h2.1.le, h2.2.lt_of_ne h3⟩ h1)] with n hn
      rw [hn])
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact step_integral (fun J => Real.log ((lab ((J:ℝ)/blocks T (n+1)):ℝ)+1)) (hN n)

theorem lab_menuBound (hD : Dens f g) (hT : 0 < T) (hn : 0 < n) :
    menuBound f n (∑ J ∈ Finset.range (blocks T n), Real.log ((lab ((J:ℝ)/blocks T n):ℝ)+1))
      (blockTotal T (labCost des lab R f T) n) := by
  have hN := blocks_pos hT hn
  choose κ hκ using fun J : ℕ => least_attained R
    fun β => (des (lab ((J:ℝ)/blocks T n)) β).cost f n (blocks T n) J
  let D (J : ℕ) := des (lab ((J:ℝ)/blocks T n)) (κ J)
  let L (X : Fin n → ℝ) (J : ℕ) := bestCost (D J).F (blockCost f X (blocks T n) (D J).k J)
  obtain ⟨menu,hP,hcard,hX⟩ := concatenate (N := blocks T n) f n (fun J X => L X J)
    (fun J => lab ((J:ℝ)/blocks T n) + 1) (blocks T n)
    fun J _ => route_menu f n hN (D J).hk J (D J).hF
  have hN' : (blocks T n:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [div_self hN'] at hP
  have hi : ∀ J ∈ Finset.range (blocks T n), Integrable (fun X => L X J) (sampleLaw f n) :=
    fun J hJ => bestCost_integrable (D J).hF fun i j hij hj =>
      cost_int hD hn (Finset.mem_range.mp hJ) hij hj
  have hne : 0 < menu.card := by
    obtain ⟨B,h,_⟩ := hX fun _ => 0
    exact Finset.card_pos.mpr ⟨B,h⟩
  refine ⟨menu, fun B hB => ⟨(hP B hB).proper,(hP B hB).knots,(hP B hB).sep,(hP B hB).covers⟩,
    ?_, fun X => (∑ J ∈ Finset.range (blocks T n), L X J) / widthScale n,
    (integrable_finsetSum _ hi).div_const _, ?_, ?_⟩
  · rw [← Real.log_prod fun J _ => by positivity]
    refine Real.log_le_log (by exact_mod_cast hne) ?_
    exact_mod_cast hcard
  · intro X
    obtain ⟨B,h,hsum⟩ := hX X
    refine ⟨B,h,le_of_eq ?_⟩
    dsimp only
    rw [← hsum, eq_div_iff (show widthScale n ≠ 0 by unfold widthScale; positivity)]
    rw [mul_right_comm,← pow_succ,scale_cube]
  · rw [integral_div,integral_finsetSum _ hi]
    refine le_of_eq ?_
    unfold blockTotal
    congr 1
    exact Finset.sum_congr rfl fun J _ => (hκ J).symm

/-- The rate and risk of labelled menus in the limit. -/
theorem lab_limit (hD : Dens f g) (hT : 0 < T) (h0 : ∀ ν, des ν 0 = oneLayout ν)
    {B : ℕ} (hB : ∀ x, lab x ≤ B) (hl : ∀ᵐ x ∂unitVol, ∀ᶠ y in 𝓝 x, lab y = lab x) {r S : ℝ}
    (hr : (∫ x, Real.log ((lab x:ℝ)+1) ∂unitVol)/T < r)
    (hS : (∫ x, labRisk des R (lab x) (g x) (f x) T ∂unitVol)/T < S) :
    ∀ᶠ n in atTop, menuBound f n (widthScale n*r) S := by
  have h1 := (blocks_ratio T).mul (lab_log hT hB hl)
  have h2 := (blocks_ratio T).mul (lab_average (des := des) (R := R) hD hT h0 hl).1
  rw [one_div_mul_eq_div] at h1 h2
  filter_upwards [eventually_gt_atTop 0, h1.eventually_lt_const hr, h2.eventually_lt_const hS]
    with n hn k1 k2
  have hw : 0 < widthScale n := by unfold widthScale; positivity
  have hN' : (blocks T n:ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  refine menu_mono (lab_menuBound (des := des) (lab := lab) (R := R) hD hT hn) ?_ ?_
  · change (blocks T n:ℝ)/widthScale n * _ < r at k1
    rw [div_mul_div_comm, mul_comm (blocks T n:ℝ), mul_div_mul_right _ _ hN', div_lt_iff₀ hw] at k1
    linarith
  · change (blocks T n:ℝ)/widthScale n * _ < S at k2
    rw [div_mul_div_comm, mul_comm (blocks T n:ℝ), mul_div_mul_right _ _ hN'] at k2
    exact k2.le

end OracleCount.Information

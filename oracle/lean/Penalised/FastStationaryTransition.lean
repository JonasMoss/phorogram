module
public import Penalised.FastStationaryCore
public import Penalised.FastLocatePrice
import Mathlib.Tactic

/-! A moving exclusion radius for price comparisons, including unbounded offsets. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryTransition
open Real Set MeasureTheory Filter Topology Polynomial StationaryCore StationaryWindow StationaryRisk
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C : Bins} {e : ℝ × ℝ}
    {a b w h L U l α K M T R γ s D c v m : ℝ}
    {N : ℕ → ℕ} {V W A : ℕ → ℝ}

variable {k : ℕ} {x t q : ℝ} {u : ℕ → ℝ} {P : Polynomial ℝ}
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins} {Z : ℕ → ℝ}

/-- The root t gives a radius t³. At that radius the ratio q / rate is t. -/
def root (k : ℕ) (q : ℝ) := q^((↑(2*k+1:ℕ) : ℝ)⁻¹)

theorem identity (hq : 0 < q) (k : ℕ) :
    root k q ^ (2*k+1) = q ∧ StationaryCore.rate k (root k q ^ 3) = root k q ^ (2*k) := by
  refine ⟨rpow_inv_natCast_pow hq.le (by omega : 2*k+1 ≠ 0),?_⟩
  unfold StationaryCore.rate
  rw [← pow_mul,mul_comm 3,pow_mul]
  exact pow_rpow_inv_natCast (by unfold root; positivity) (by decide : (3:ℕ) ≠ 0)

theorem ratio (hq : 0 < q) (k : ℕ) :
    q / StationaryCore.rate k (root k q ^ 3) = root k q := by
  have ht : 0 < root k q := by unfold root; positivity
  rw [(identity hq k).2,div_eq_iff (by positivity),← pow_succ']
  exact (identity hq k).1.symm

theorem bound (hL : 0 < L) (hq : 0 < q) (hd : 1 ≤ L*q)
    (ht : root k q ≤ 1) (x h : ℝ) :
    size (band x (root k q ^ 3)) h L (span k (root k q ^ 3) L) ≤
    h*L+8*root k q ^ 2*(L*q) := by
  have hr : 0 < root k q := by unfold root; positivity
  have hu : q ≤ root k q ^ (2*k) :=
    (identity hq k).1.symm.le.trans (pow_le_pow_of_le_one hr.le ht (by omega))
  have hv : (root k q ^ (2*k))⁻¹ ≤ L := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    exact hd.trans (mul_le_mul_of_nonneg_left hu hL.le)
  have hw : (band x (root k q ^ 3)).2-(band x (root k q ^ 3)).1 ≤ 2*root k q ^ 3 := by
    change min (1:ℝ) (x+root k q ^ 3)-max 0 (x-root k q ^ 3) ≤ _
    linarith [min_le_right (1:ℝ) (x+root k q ^ 3),le_max_right (0:ℝ) (x-root k q ^ 3)]
  rw [size,span,(identity hq k).2,min_eq_right hv,div_inv_eq_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 4*L)) (by positivity : 0 ≤ root k q ^ (2*k))).trans_eq ?_)
  calc
    _ = 8*root k q ^ 2*(L*root k q ^ (2*k+1)) := by rw [pow_succ];ring
    _ = _ := by rw [(identity hq k).1]


theorem root_zero (k : ℕ) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun i => root k (u i)) atTop (𝓝 0) := by
  have h : 0 < (↑(2*k+1:ℕ) : ℝ)⁻¹ := by positivity
  have ht := hu.rpow_const (Or.inr h.le)
  rwa [zero_rpow h.ne'] at ht

/-- The entire stationary window is negligible compared with L*q, while q times
the nominal local bin length in h units tends to zero at its boundary. -/
theorem moving (r : LocateBudget.Row N V W A Z f α fit) (hf : H1Density f)
    (hp : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y)
    (hP : ∀ y ∈ Icc (0:ℝ) 1, f y = P.eval y) (hg : 0 ≤ γ)
    (hx : x ∈ Icc (0:ℝ) 1) (hd : (X-Polynomial.C x)^k ∣ P.derivative)
    (hu : Tendsto u atTop (𝓝 0)) (hq : ∀ᶠ i in atTop, 1 ≤ V i * u i) :
    Tendsto (fun i => StationaryMean.mean f γ (W i) (fit i)
      (band x (root k (u i) ^ 3)) / (V i * u i)) atTop (𝓝 0) ∧
    Tendsto (fun i => u i / StationaryCore.rate k (root k (u i)^3)) atTop (𝓝 0) := by
  have hr := root_zero k hu
  have hpos : ∀ᶠ i in atTop, 0 < u i := by
    filter_upwards [hq,r.reg.level.eventually (eventually_gt_atTop 0)] with i hi hl
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hi) hl.le
  refine ⟨?_,hr.congr' (hpos.mono fun _ hi => (ratio hi k).symm)⟩
  obtain ⟨T,_,hT⟩ := windows hP hx hd
  obtain ⟨K,hK,C,hC,hall⟩ := StationaryMean.uniform r.reg hf hp hP r.power hg T
  have hl : Tendsto (fun i => V i^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp r.reg.level
  have hn : Tendsto (fun i => C/(V i)^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have h₀ : Tendsto (fun i => W i*V i) atTop (𝓝 0) := by
    simpa only [rpow_one] using r.reg.h_pow zero_lt_one 1
  have ht := ((h₀.add ((hr.pow 2).const_mul 8)).const_mul K).add hn
  norm_num at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_ <;>
    filter_upwards [hall,hq,hpos,r.reg.pos,r.obs,r.near,
      r.reg.level.eventually (eventually_ge_atTop 1),
      r.price.eventually (Ioo_mem_nhds (by norm_num : (98:ℝ)/100 < 1) (by norm_num : (1:ℝ)<2)),
      hr.eventually (gt_mem_nhds zero_lt_one)] with i hi hu' hq' hw ho hfit hL hz hr' <;>
    have hl' := zero_lt_one.trans_le hL <;>
    have hd' := zero_lt_one.trans_le hu' <;>
    have ht' : 0 < root k (u i) := by unfold root; positivity
  all_goals
    have hj := hT _ hL _ (show root k (u i)^3 ∈ Ioc (0:ℝ) 1 from
      ⟨by positivity,pow_le_one₀ ht'.le hr'.le⟩)
    have hb := (hi (Z i) ⟨((lt_div_iff₀ hl').mp hz.1).le,((div_lt_iff₀ hl').mp hz.2).le⟩
      _ ho hfit _ _ _ hj).2
  · exact div_nonneg hb.1 hd'.le
  refine (div_le_iff₀ hd').mpr (hb.2.trans ?_)
  have hb' := bound hl' hq' hu' hr'.le x (W i)
  refine (add_le_add (mul_le_mul_of_nonneg_left hb' hK.le) le_rfl).trans ?_
  have ha := le_mul_of_one_le_right
    (by positivity : 0 ≤ K*(W i*V i)+C/V i^2) hu'
  linarith only [ha]


def intensity (Z V : ℕ → ℝ) (i : ℕ) :=
  ScanBlocks.rare (LocateProbe.offset Z V i) + 1/V i

theorem intensity_limit (hV : Tendsto V atTop atTop)
    (hz : Tendsto (LocateProbe.offset Z V) atTop atTop) :
    Tendsto (intensity Z V) atTop (𝓝 0) ∧
    (∀ᶠ i in atTop, 1 ≤ V i * intensity Z V i) ∧
    ∀ᶠ i in atTop, V i * intensity Z V i = 1 + ScanBlocks.rare (LocatePrice.correction Z V i) := by
  have he : ∀ᶠ i in atTop, V i * intensity Z V i =
      1 + ScanBlocks.rare (LocatePrice.correction Z V i) := by
    filter_upwards [hV.eventually (eventually_gt_atTop 0)] with i hi
    have h : LocateProbe.offset Z V i = EndpointPrice.offset (V i) (LocatePrice.correction Z V i) := by
      unfold LocateProbe.offset LossProbe.center EndpointPrice.offset LocatePrice.correction EndpointPrice.price
      ring
    rw [intensity,h,EndpointPrice.rare_eq hi,mul_add,mul_div_cancel₀ _ hi.ne',
      mul_div_cancel₀ _ hi.ne',add_comm]
  refine ⟨?_,he.mono (fun i hi => hi.ge.trans' ?_),he⟩
  · have ht := (ScanBlocks.rare_limit hz).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hV)
    rw [add_zero] at ht
    exact ht
  exact le_add_of_nonneg_right (exp_pos _).le

end OracleCount.Penalised.Extreme.Fast.StationaryTransition

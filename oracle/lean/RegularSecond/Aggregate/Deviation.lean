module

public import RegularSecond.Aggregate.Feature

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {h : ℝ → ℝ}

theorem mean_rate (hf : UnitH1 f f') (hh : Feature h) :
    ∀ᶠ d in typical f, |emp d h - pop f h| ≤ N d ^ (-(9/20) : ℝ) := by
  obtain ⟨B, hb⟩ := hh.bdd
  have hh' := empirical_bound hf (fun _ => {0}) (fun _ => h)
    (fun _ => hh.cont.measurable) (fun _ => hb)
    (r := 0) (t := 9/20) (.of_forall fun _ => by simp) (by norm_num)
  exact hh'.mono fun _ hd => hd 0 (by simp)

theorem mean_limit (hf : UnitH1 f f') (hh : Feature h) :
    Tendsto (fun d => emp d h) (typical f) (𝓝 (pop f h)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using mean_rate hf hh) (vanish (r := -(9/20)) (by norm_num))

private theorem bias_dev (hf : UnitH1 f f') (hh : Feature h)
    {L : ℝ} (hl : 0 ≤ L) (hlip : ∀ x y, |h x - h y| ≤ L * |x-y|)
    {m : ℕ} (hm : 0 < m) :
    |pop f (dev m h)| ≤ (slopeEnergy f' + L^2) * ((m:ℝ)⁻¹)^2 := by
  have := unitVol_isProb
  obtain ⟨v, hv, hp⟩ := hf.slopeData
  have hH := cont_memLp hh.cont
  have hF : MemLp f 2 unitVol := hf.memLp.restrict _
  have h1 := osc_sq hm hp (slope_memLp hv)
  rw [slope_energy hv] at h1
  have h2 : ∫ x, dev m h x ^ 2 ∂unitVol ≤ (L/m)^2 := by
    have he : ∀ᵐ x ∂unitVol, dev m h x ^ 2 ≤ (L/m)^2 := by
      filter_upwards [unit_ae] with x hx
      simpa using pow_le_pow_left₀ (abs_nonneg _)
        (dev_lip hm hH hl (fun x _ y _ => hlip x y) hx) 2
    simpa using integral_mono_ae (dev_memLp hm hH).integrable_sq (integrable_const _) he
  rw [pop, obs_int hf, ← cross_eq hm hF hH, cross]
  have i1 := (dev_memLp hm hF).integrable_sq
  have i2 := (dev_memLp hm hH).integrable_sq
  refine (abs_integral_le_integral_abs).trans ((integral_mono
    ((dev_memLp hm hF).integrable_mul (dev_memLp hm hH)).abs (i1.add i2) ?_).trans ?_)
  · intro x
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (dev m f x + dev m h x), sq_nonneg (dev m f x - dev m h x)]
  · erw [integral_add i1 i2]
    exact (add_le_add h1 h2).trans_eq (by ring)

def clipped (h : ℝ → ℝ) (m : ℕ) := (Ioc (0:ℝ) 1).indicator (fun x => (m:ℝ) * dev m h x)

theorem dev_rate (hf : UnitH1 f f') (hh : Feature h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d in typical f, ∀ m ∈ menu d.n,
      |emp d (dev m h)| ≤ C * N d ^ (-(3/5) : ℝ) := by
  obtain ⟨L, hl, lip⟩ := hh.lip
  have hu (i) : Measurable (clipped h i) :=
    (measurable_const.mul (dev_meas hh.cont.measurable _)).indicator measurableSet_Ioc
  have hb (i : ℕ) (x) : |clipped h i x| ≤ L := by
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · rw [clipped, indicator_of_mem hx, abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
      by_cases hi : i = 0
      · simpa [hi] using hl
      have hi' : 0 < i := Nat.pos_of_ne_zero hi
      rw [mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < i)]
      exact dev_lip hi' (cont_memLp hh.cont) hl (fun x _ y _ => lip x y) hx
    · simpa [clipped, hx] using hl
  have hc : ∀ᶠ n : ℕ in atTop, ((Noise.menuF n).card : ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
    filter_upwards [menu_ord, eventually_ge_atTop 1] with n ho hn
    have hsub : Noise.menuF n ⊆ Finset.Icc 1 ⌊(n:ℝ)^(1/2:ℝ)⌋₊ := fun m hm => by
      obtain ⟨⟨a, _⟩, b⟩ := Noise.mem_menuF.mp hm
      have := ((ho m b).2.1.mono (by exact_mod_cast hn) (by norm_num : (1/3+1/100:ℝ) ≤ 1/2)).2
      rw [one_mul] at this
      exact Finset.mem_Icc.mpr ⟨a, Nat.le_floor this⟩
    refine le_trans ?_ (Nat.floor_le (by positivity))
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  have he := empirical_bound hf Noise.menuF _ hu hb hc (t := 3/10) (by norm_num)
  have hp : 0 < slopeEnergy f' := hf.nonuniform
  refine ⟨1+(slopeEnergy f'+L^2), by positivity, ?_⟩
  filter_upwards [inside hf, he, (sizes f).eventually menu_ord,
    (sizes f).eventually Noise.menu_facts, (grows f).eventually (eventually_ge_atTop 1)]
    with d hx hmean ho hmf hn m hm
  have h0 := (ho m hm).1
  have hm0 : (0:ℝ) < m := by exact_mod_cast h0
  have hq := hmean m (Noise.mem_menuF.mpr ⟨hmf.2 m hm, hm⟩)
  have ep : emp d (clipped h m) = m * emp d (dev m h) := by
    unfold emp
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => indicator_of_mem (hx i) _
  have pp : pop f (clipped h m) = m * pop f (dev m h) := by
    rw [pop, obs_int hf, pop, obs_int hf, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with x hx'
    rw [clipped, indicator_of_mem hx']; ring
  rw [ep, pp, ← mul_sub, abs_mul, abs_of_pos hm0] at hq
  have hi : (m:ℝ)⁻¹ ≤ N d ^ (-(3/10) : ℝ) := by
    simpa only [one_mul] using ((ho m hm).2.2.mono hn (by norm_num :
      -(1/3-1/100:ℝ) ≤ -(3/10))).2
  have hsub : |emp d (dev m h) - pop f (dev m h)| ≤ N d ^ (-(3/10):ℝ) * (m:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hm0, mul_comm]; exact hq
  have eq : N d ^ (-(3/5):ℝ) = (N d ^ (-(3/10):ℝ))^2 := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ N d)]; norm_num
  rw [eq, add_mul, one_mul]
  have hnd : 0 < N d := by linarith
  have ht := abs_add_le (emp d (dev m h) - pop f (dev m h)) (pop f (dev m h))
  rw [sub_add_cancel] at ht
  refine ht.trans (add_le_add
    (hsub.trans ?_) ((bias_dev hf hh hl lip h0).trans ?_))
  · rw [sq]; gcongr
  · gcongr

end OracleCount.RegularSecond.Aggregate

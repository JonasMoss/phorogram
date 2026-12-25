module

public import GridH1.CountOrder
public import PilotFine.Upper

/-! # A pilot has at most the order of the oracle on fine grids

This is Theorem 2(b) of `oracle/notes/grid-pilots.md`. Let f be a density in H¹[0,1] with f > 0, and
let p be any absolutely continuous pilot, which may depend on the sample. The slope of p - f is
bounded by r + a, where r is deterministic with ∫r² ≤ R, and a is constant on dyadic blocks of
length about n^(-1/3) with mean square at most R. Then the best histograms for p on a grid with
n^(1/3) ≤ G ≤ E n^(3/4) cells have at most C n^(4/15) G^(1/5) occupied bins.

* `pilot_upper_all`: one variable of this mean bounds the counts of all these pilots at once.
* `pilot_upper`: the case a = 0, for all n.
* `pilot_upper_probability`: Theorem 2(b), with a mean square that is bounded in probability.
* `pilot_vs_oracle`: so the pilot has at most a constant times the bins of the oracle.

The pilot need not be close to f. Only the size of its slope matters. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GeneralPilot SharpRisk GridGeneral GridH1
variable {f p r : ℝ → ℝ} {R : ℝ} {d : ℕ} {a : ℕ → ℝ}

/-- The slope of p - f is at most r + a, where a has one value for each dyadic block of depth d. -/
structure SlopeNear (f p r : ℝ → ℝ) (d : ℕ) (a : ℕ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval p 0 1
  bound : ∀ᵐ x ∂unitVol, |deriv (fun y => p y - f y) x| ≤ r x + blockFun d a x

/-- The slope bound φ of a pilot: |f'| + |r| on (0,1], and zero elsewhere. -/
def slopeOf (f r : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator fun x => |deriv f x| + |r x|

theorem slopeOf_sq (h : H1Density f) (hr : MemLp r 2 unitVol) :
    SqInt (slopeOf f r) ∧ ∫ x in (0:ℝ)..1, slopeOf f r x ^ 2 ≤
      2*(∫ x in (0:ℝ)..1, deriv f x ^ 2) + 2*∫ x in (0:ℝ)..1, r x ^ 2 := by
  have hle := zero_le_one (α := ℝ)
  have hint (φ : ℝ → ℝ) (hφ : IntervalIntegrable φ volume 0 1) (u v : ℝ) :
      IntervalIntegrable ((Ioc (0:ℝ) 1).indicator φ) volume u v := by
    have : Integrable ((Ioc (0:ℝ) 1).indicator φ) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hφ).integrable_indicator
        measurableSet_Ioc
    exact this.intervalIntegrable
  have hr1 : IntervalIntegrable r volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hr.integrable one_le_two)
  have hr2 : IntervalIntegrable (fun x => r x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hr.integrable_sq
  have hf1 : IntervalIntegrable (deriv f) volume 0 1 := h.ac.intervalIntegrable_deriv
  have h1 : IntervalIntegrable (fun x => |deriv f x| + |r x|) volume 0 1 := hf1.abs.add hr1.abs
  have h3 : IntervalIntegrable (fun x => 2*deriv f x ^ 2 + 2*r x ^ 2) volume 0 1 :=
    (h.sq.const_mul 2).add (hr2.const_mul 2)
  have hpt (x : ℝ) : (|deriv f x| + |r x|)^2 ≤ 2*deriv f x ^ 2 + 2*r x ^ 2 := by
    nlinarith [sq_nonneg (|deriv f x| - |r x|), sq_abs (deriv f x), sq_abs (r x)]
  have h2 : IntervalIntegrable (fun x => (|deriv f x| + |r x|)^2) volume 0 1 := by
    refine h3.mono_fun ((intervalIntegrable_iff.mp h1).aestronglyMeasurable.pow 2)
      (ae_of_all _ fun x => ?_)
    change ‖(|deriv f x| + |r x|)^2‖ ≤ ‖2*deriv f x ^ 2 + 2*r x ^ 2‖
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hpt x
  refine ⟨⟨hint _ h1, fun u v => ?_⟩, ?_⟩
  · refine (hint _ h2 u v).congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [slopeOf, hx]
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h.sq.const_mul 2) (hr2.const_mul 2)]
    refine (intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)).trans_le
      (intervalIntegral.integral_mono_on hle h2 h3 fun x _ => hpt x)
    rw [uIoc_of_le hle] at hx
    simp only [slopeOf, indicator_of_mem hx]

theorem SlopeNear.slopeBound (h : H1Density f) (hr : MemLp r 2 unitVol) (hp : SlopeNear f p r d a) :
    Continuous (ext p) ∧ SlopeBound (fun x => slopeOf f r x + blockFun d a x) (ext p) := by
  constructor
  · have hc := hp.ac.continuousOn
    rw [uIcc_of_le zero_le_one] at hc
    exact hc.comp_continuous (by fun_prop) clip_mem
  intro x y hx hxy hy
  have hsub : uIcc x y ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy
  rw [ext_eq ⟨hx.trans hxy, hy⟩, ext_eq ⟨hx, hxy.trans hy⟩,
    ← (hp.ac.mono hsub).integral_deriv_eq_sub]
  refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
  have hψ := ((slopeOf_sq h hr).1.add (blockFun_sqInt d a)).int x y
  refine intervalIntegral.integral_mono_ae_restrict hxy
    (hp.ac.mono hsub).intervalIntegrable_deriv.abs hψ ?_
  have hI : Icc x y ⊆ Icc 0 1 := Icc_subset_Icc hx hy
  have hb : ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 →
      |deriv (fun y => p y - f y) z| ≤ r z + blockFun d a z :=
    (ae_restrict_iff' measurableSet_Ioc).mp hp.bound
  have h0 : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hb,
    ae_restrict_of_ae hp.ac.ae_differentiableAt, ae_restrict_of_ae h.ac.ae_differentiableAt,
    ae_restrict_of_ae h0] with z hz h1 h2 h3 h4
  have hz' := hI hz
  have hzI : z ∈ uIcc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hz1 : z ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hz'.1 h4.symm, hz'.2⟩
  have h5 := h1 hz1
  rw [deriv_fun_sub (h2 hzI) (h3 hzI)] at h5
  simp only [slopeOf, indicator_of_mem hz1]
  have h6 : |deriv p z| ≤ |deriv p z - deriv f z| + |deriv f z| := by
    simpa using abs_add_le (deriv p z - deriv f z) (deriv f z)
  linarith [le_abs_self (r z)]

/-- **One bound for all pilots.** For a density f > 0 in H¹[0,1], large n and every grid with
n^(1/3) ≤ G ≤ E n^(3/4): for every r with ∫r² ≤ R there is one variable M of mean at most
C n^(4/15) G^(1/5), and for almost every sample M bounds the number of occupied bins of every best
histogram on the grid, for all pilots p and all step functions a of mean square at most R such that
the slope of p - f is at most r + a. The blocks of a have length between n^(-1/3)/2 and n^(-1/3). -/
theorem pilot_upper_all (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n:ℝ)^(1/3:ℝ) ≤ 2^d →
    (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) → ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
    ∀ r, MemLp r 2 unitVol → ∫ x in (0:ℝ)..1, r x ^ 2 ≤ R →
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M (iidLaw (densLaw f) n) ∧
      ∫ X, M X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ M X ∧ ∀ a : ℕ → ℝ,
        ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d →
        ∀ p, SlopeNear f p r d a → gridMaxOf p G X ≤ M X := by
  obtain ⟨lam, hf⟩ := h.posDens h0
  set Γ := ∫ x in (0:ℝ)..1, deriv f x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨C, hC, hmaj⟩ := pilot_majorant hf (le_max_right E 1) (show 0 ≤ 2*Γ+2*R by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hmaj, eventually_ge_atTop 1] with n hmaj hn d hd hd' G hG hGn r hr hrR
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hG1 : (1:ℝ) ≤ G := (one_le_rpow hn' (by norm_num)).trans hG
  have hG0 : 0 < G := by exact_mod_cast hG1
  obtain ⟨h1, h2⟩ := slopeOf_sq h hr
  obtain ⟨M, hM, hMm, hMa⟩ := hmaj d hd hd' G hG
    (hGn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (slopeOf f r) h1 (h2.trans (by linarith))
  rw [h.law_ext] at hM hMm hMa
  refine ⟨M, hM, hMm, ?_⟩
  filter_upwards [hMa] with X hX
  constructor
  · have hf' : SlopeNear f f (fun x => |r x|) d fun _ => 0 :=
      ⟨h.ac, ae_of_all _ fun x => by simp [blockFun]⟩
    obtain ⟨h3, h4⟩ := hf'.slopeBound h hr.abs
    have h5 : slopeOf f |r| = slopeOf f r := by unfold slopeOf; simp only [Pi.abs_apply, abs_abs]
    rw [h5] at h4
    obtain ⟨B, hB⟩ := gridFit_exists (ext f) X hG0
    obtain ⟨m, k, s⟩ := hB.1.gridSeq hG0
    exact (Nat.cast_nonneg m).trans (hX _ (by simp; positivity) _ h3 h4 B hB m k s)
  intro a ha p hp
  obtain ⟨h3, h4⟩ := hp.slopeBound h hr
  rw [← (ext_counts p n G).2]
  obtain ⟨_, B, _, hB, _, he⟩ := counts_attained (ext p) X hG0
  obtain ⟨m, k, s⟩ := hB.1.gridSeq hG0
  rw [he]
  refine le_trans ?_ (hX a (ha.trans ?_) _ h3 h4 B hB m k s)
  · exact_mod_cast s.occupied_le X
  · gcongr; linarith

/-- Blocks of a suitable length exist. -/
theorem exists_depth {n : ℕ} (hn : 0 < n) :
    ∃ d : ℕ, (n:ℝ)^(1/3:ℝ) ≤ 2^d ∧ (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) := by
  have h1 : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := one_le_rpow (by exact_mod_cast hn) (by norm_num)
  obtain ⟨k, h2, h3⟩ := exists_nat_pow_near h1 (show (1:ℝ) < 2 by norm_num)
  exact ⟨k+1, h3.le, by rw [pow_succ]; linarith⟩

/-- **A deterministic bound for the slope**, for all n. The best histograms for all pilots p with
|p' - f'| ≤ r have at most M occupied bins, where M has mean at most C n^(4/15) G^(1/5). The pilot
may depend on the sample in any way, and C depends on f, E and R only. For r = 0 and p = f this is
the bound for the oracle. -/
theorem pilot_upper (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
    ∀ r, MemLp r 2 unitVol → ∫ x in (0:ℝ)..1, r x ^ 2 ≤ R →
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M (iidLaw (densLaw f) n) ∧
      ∫ X, M X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ p, AbsolutelyContinuousOnInterval p 0 1 →
        (∀ᵐ x ∂unitVol, |deriv (fun y => p y - f y) x| ≤ r x) → gridMaxOf p G X ≤ M X := by
  have := h.prob
  obtain ⟨C, hC, hall⟩ := pilot_upper_all h h0 E hR
  obtain ⟨N, hall⟩ := eventually_atTop.mp hall
  refine ⟨C+N, by positivity, fun n G hG hGn r hr hrR => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 0, integrable_const _, ?_, ae_of_all _ fun X p _ _ => ?_⟩
    · rw [integral_zero]; positivity
    · simpa using (GridH1.counts_range p G X).2.2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hG1 : (1:ℝ) ≤ G := (one_le_rpow hn' (by norm_num)).trans hG
  have hJ1 : 1 ≤ (n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ) := one_le_mul_of_one_le_of_one_le
    (one_le_rpow hn' (by norm_num)) (one_le_rpow hG1 (by norm_num))
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rcases le_total N n with hN | hN
  · obtain ⟨d, hd, hd'⟩ := exists_depth hn
    obtain ⟨M, hM, hMm, hMa⟩ := hall n hN d hd hd' G hG hGn r hr hrR
    refine ⟨M, hM, hMm.trans ?_, ?_⟩
    · nlinarith
    · filter_upwards [hMa] with X hX p hp hb
      refine hX.2 (fun _ => 0) (by simpa using by positivity) p ⟨hp, ?_⟩
      filter_upwards [hb] with x hx
      simpa [blockFun] using hx
  · refine ⟨fun _ => n, integrable_const _, ?_,
      ae_of_all _ fun X p _ _ => (GridH1.counts_range p G X).2.2⟩
    rw [integral_const, probReal_univ, one_smul]
    have h1 : (n:ℝ) ≤ N := by exact_mod_cast hN
    refine h1.trans ?_
    nlinarith

section probability
variable {pil : ∀ n : ℕ, (Fin n → ℝ) → Set (ℝ → ℝ)} {rn : ℕ → ℝ → ℝ} {dn : ℕ → ℕ}
  {an : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℝ}

/-- **Theorem 2(b).** `pil n X` is a set of pilots, and it may depend on the sample X. A single pilot
is the case of a set with one element. The slope of the error of each pilot is at most rₙ + aₙ, with rₙ deterministic and ∫rₙ² ≤ R, and aₙ a step function on dyadic blocks of length about
n^(-1/3). If the mean square of aₙ is bounded in probability, the best histograms for all these pilots
together have O_P(n^(4/15) G^(1/5)) occupied bins, uniformly for n^(1/3) ≤ G ≤ E n^(3/4). Probabilities of sets
that are not measurable are outer probabilities. -/
theorem pilot_upper_probability (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hr : ∀ n, MemLp (rn n) 2 unitVol) (hrR : ∀ᶠ n in atTop, ∫ x in (0:ℝ)..1, rn n x ^ 2 ≤ R)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop, (iidLaw (densLaw f) n).real
      {X | ¬ (∑ i ∈ Finset.range (2^dn n), an n X i ^ 2 ≤ K*2^dn n ∧
        ∀ p ∈ pil n X, SlopeNear f p (rn n) (dn n) (an n X))} ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
      (iidLaw (densLaw f) n).real
        {X | ∃ p ∈ pil n X, C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) < gridMaxOf p G X} ≤ ε := by
  have := h.prob
  obtain ⟨K, hK⟩ := ha (ε/2) (half_pos hε)
  let R' := max (max R K) 0
  obtain ⟨C, hC, hall⟩ := pilot_upper_all h h0 E (le_max_right (max R K) 0 : 0 ≤ R')
  refine ⟨2*C/ε, by positivity, ?_⟩
  filter_upwards [hall, hd, hrR, hK, eventually_ge_atTop 1] with n hall hd hrR hK hn G hG hGn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hG1 : (1:ℝ) ≤ G := (one_le_rpow hn' (by norm_num)).trans hG
  obtain ⟨M, hM, hMm, hMa⟩ := hall (dn n) hd.1 hd.2 G hG hGn (rn n) (hr n)
    (hrR.trans ((le_max_left _ _).trans (le_max_left _ _)))
  set Jt := (n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)
  have hJ : 0 < Jt := by positivity
  set P := iidLaw (densLaw f) n
  have hzero : P.real {X | ¬ (0 ≤ M X ∧ ∀ a : ℕ → ℝ,
      ∑ i ∈ Finset.range (2^dn n), a i ^ 2 ≤ R'*2^dn n →
      ∀ p, SlopeNear f p (rn n) (dn n) a → gridMaxOf p G X ≤ M X)} = 0 := by
    rw [measureReal_def, ae_iff.mp hMa, ENNReal.toReal_zero]
  have hM0 : ∀ᵐ X ∂P, 0 ≤ M X := hMa.mono fun X hX => hX.1
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) hM0 hM (2*C/ε*Jt)
  have h2 : P.real {X | 2*C/ε*Jt ≤ M X} ≤ ε/2 := by
    have h3 : 0 < 2*C/ε*Jt := by positivity
    refine le_of_mul_le_mul_left ((hmk.trans hMm).trans_eq ?_) h3
    field_simp
  have hsub : {X | ∃ p ∈ pil n X, 2*C/ε*Jt < gridMaxOf p G X} ⊆
      ({X | ¬ (∑ i ∈ Finset.range (2^dn n), an n X i ^ 2 ≤ K*2^dn n ∧
        ∀ p ∈ pil n X, SlopeNear f p (rn n) (dn n) (an n X))} ∪ {X | 2*C/ε*Jt ≤ M X}) ∪
      {X | ¬ (0 ≤ M X ∧ ∀ a : ℕ → ℝ, ∑ i ∈ Finset.range (2^dn n), a i ^ 2 ≤ R'*2^dn n →
        ∀ p, SlopeNear f p (rn n) (dn n) a → gridMaxOf p G X ≤ M X)} := by
    rintro X ⟨p, hp, hX⟩
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hn
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
    have h5 := h4.2 _ (h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))) _ (h2 p hp)
    exact absurd (hX.trans_le h5) (not_lt.mpr h3.le)
  have h6 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have h7 := measureReal_union_le (μ := P) {X | ¬ (∑ i ∈ Finset.range (2^dn n), an n X i ^ 2 ≤
    K*2^dn n ∧ ∀ p ∈ pil n X, SlopeNear f p (rn n) (dn n) (an n X))} {X | 2*C/ε*Jt ≤ M X}
  linarith

/-- **The pilot against the oracle.** If f is not constant, the largest count of the pilots is at most
a constant times the least count of the oracle, with probability as close to one as wanted. -/
theorem pilot_vs_oracle (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hr : ∀ n, MemLp (rn n) 2 unitVol) (hrR : ∀ᶠ n in atTop, ∫ x in (0:ℝ)..1, rn n x ^ 2 ≤ R)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop, (iidLaw (densLaw f) n).real
      {X | ¬ (∑ i ∈ Finset.range (2^dn n), an n X i ^ 2 ≤ K*2^dn n ∧
        ∀ p ∈ pil n X, SlopeNear f p (rn n) (dn n) (an n X))} ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
      (iidLaw (densLaw f) n).real
        {X | ∃ p ∈ pil n X, C*gridMinOf f G X < gridMaxOf p G X} ≤ ε := by
  have := h.prob
  obtain ⟨C, hC, h1⟩ := pilot_upper_probability h h0 1 hd hr hrR ha (half_pos hε)
  obtain ⟨c, hc, h2⟩ := grid_lower_probability h h0 hne (half_pos hε)
  refine ⟨C/c, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2 G hG hGn
  have h3 := h1 G hG (by rwa [one_mul])
  have h4 := h2 G hG hGn
  have hsub : {X | ∃ p ∈ pil n X, C/c*gridMinOf f G X < gridMaxOf p G X} ⊆
      {X | ∃ p ∈ pil n X, C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) < gridMaxOf p G X} ∪
      {X | gridMinOf f G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} := by
    rintro X ⟨p, hp, hX⟩
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hn
    refine absurd hX (not_lt.mpr ((hn.1 p hp).trans ?_))
    calc _ = C/c*(c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hn.2 (by positivity)
  have := (measureReal_mono (μ := iidLaw (densLaw f) n) hsub).trans (measureReal_union_le _ _)
  linarith

end probability

end OracleCount.PilotFine

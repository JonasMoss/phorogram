module

public import LineCount.FlatPiece
import Mathlib.Tactic

/-! # The tails

A monotone tail is cut at the points where the density is halved. The masses q_k of these intervals
satisfy Σ q_k^{2/3} ≤ ε if the tail starts far out, because E|X|^δ is finite. With `flat_piece` the
mean number of bins that meet the tail is at most ε n^{2/3}. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f g : ℝ → ℝ} {J : Set ℝ} {R δ : ℝ}

/-- A decreasing density with a finite moment of order δ is at most K x^{-1-δ}. -/
theorem power_bound (hg0 : ∀ x, 0 ≤ g x) (hanti : AntitoneOn g (Ici R)) (hδ : 0 < δ)
    (hm : Integrable fun x => |x|^δ*g x) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, 2*max R 1 ≤ x → x^(1+δ)*g x ≤ K := by
  set I := ∫ x, |x|^δ*g x
  have hI : 0 ≤ I := integral_nonneg fun x => mul_nonneg (by positivity) (hg0 x)
  refine ⟨2^(1+δ)*(I+1), by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ x/2 := by linarith [le_max_right R 1]
  have hxR : R ≤ x/2 := by linarith [le_max_left R 1]
  have h1 : (∫ _ in (x/2)..x, (x/2)^δ*g x) ≤ ∫ t in (x/2)..x, |t|^δ*g t := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hm.intervalIntegrable fun t ht => ?_
    have h2 : g x ≤ g t := hanti (hxR.trans ht.1) (hxR.trans (by linarith)) ht.2
    rw [abs_of_nonneg (by linarith [ht.1])]
    exact mul_le_mul (Real.rpow_le_rpow (by linarith) ht.1 hδ.le) h2 (hg0 x)
      (Real.rpow_nonneg (by linarith [ht.1]) _)
  have h2 : (∫ t in (x/2)..x, |t|^δ*g t) ≤ I := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hm (ae_of_all _ fun t => mul_nonneg (by positivity) (hg0 t))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h3 : x^(1+δ) = 2^(1+δ)*((x/2)*(x/2)^δ) := by
    rw [show (x/2)*(x/2)^δ = (x/2)^(1+δ) by
      rw [Real.rpow_add (by linarith), Real.rpow_one], ← Real.mul_rpow (by norm_num) (by linarith)]
    congr 1; ring
  rw [h3, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (x/2)*(x/2)^δ*g x = (x-x/2)*((x/2)^δ*g x) := by ring
    _ ≤ I + 1 := by linarith

theorem tendsto_tail (hg0 : ∀ x, 0 ≤ g x) (hanti : AntitoneOn g (Ici R)) (hδ : 0 < δ)
    (hm : Integrable fun x => |x|^δ*g x) : Tendsto g atTop (𝓝 0) := by
  obtain ⟨K, hK, hpow⟩ := power_bound hg0 hanti hδ hm
  have h1 : Tendsto (fun x : ℝ => K*x^(-(1+δ))) atTop (𝓝 (K*0)) :=
    (tendsto_rpow_neg_atTop (by positivity)).const_mul K
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall hg0) ?_
  filter_upwards [eventually_ge_atTop (2*max R 1)] with x hx
  have hx0 : 0 < x := by linarith [le_max_right R 1]
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hpow x hx

/-- **The levels of a tail.** -/
theorem exists_levels (hg0 : ∀ x, 0 ≤ g x) (hc : ContinuousOn g (Ici R))
    (hanti : AntitoneOn g (Ici R)) (hδ : 0 < δ) (hm : Integrable fun x => |x|^δ*g x)
    (r₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, r₀ ≤ r ∧ R ≤ r ∧ 1 ≤ r ∧ ((∀ x ≥ r, g x = 0) ∨ ∃ α : ℕ → ℝ, α 0 = r ∧ StrictMono α ∧
      (∀ k, ∀ x ∈ Icc (α k) (α (k+1)), ∀ y ∈ Icc (α k) (α (k+1)), 0 < g x ∧ g x ≤ 2*g y) ∧
      (∀ x, 0 < g x → r ≤ x → ∃ k, x < α k) ∧
      ∀ m, ∑ k ∈ Finset.range m, (∫ x in α k..α (k+1), g x)^(2/3:ℝ) ≤ ε) := by
  obtain ⟨K, hK, hpow⟩ := power_bound hg0 hanti hδ hm
  let β := 1/(1+δ)
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by simp only [β]; rw [div_lt_one (by positivity)]; linarith
  let ζ := (1-β)*(2/3)
  have hζ : 0 < ζ := by
    simp only [ζ]
    linarith [mul_pos (sub_pos.mpr hβ1) (show (0:ℝ) < 2/3 by norm_num)]
  let H := ((2*K)^β)^(2/3:ℝ)
  have hH : 0 < H := by positivity
  let ρ : ℝ := (1/2)^ζ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hζ
  have hlim := tendsto_tail hg0 hanti hδ hm
  have hlim2 : Tendsto (fun x => H*(g x)^ζ/(1-ρ)) atTop (𝓝 0) := by
    have h1 := ((hlim.rpow_const (.inr hζ.le)).const_mul H).div_const (1-ρ)
    rwa [Real.zero_rpow hζ.ne', mul_zero, zero_div] at h1
  obtain ⟨r, h1, h2⟩ := ((hlim2.eventually_le_const hε).and
    ((eventually_ge_atTop (2*max R 1)).and (eventually_ge_atTop r₀))).exists
  obtain ⟨h2, h2'⟩ := h2
  have hr1 : 1 ≤ r := by linarith [le_max_right R 1]
  have hrR : R ≤ r := by
    rcases le_total R 0 with h | h
    · linarith
    · linarith [le_max_left R 1]
  refine ⟨r, h2', hrR, hr1, ?_⟩
  set c := g r
  rcases (hg0 r).eq_or_lt with h0 | h0
  · exact .inl fun x hx => le_antisymm ((hanti hrR (hrR.trans hx) hx).trans h0.symm.le) (hg0 x)
  right
  have hex (k : ℕ) : ∃ x, r ≤ x ∧ g x = c*(1/2)^k := by
    obtain ⟨y, hy1, hy2⟩ := ((hlim.eventually_le_const (show 0 < c*(1/2)^k by positivity)).and
      (eventually_ge_atTop r)).exists
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc' hy2
      (hc.mono fun x hx => hrR.trans hx.1)
      ⟨hy1, mul_le_of_le_one_right h0.le (pow_le_one₀ (by norm_num) (by norm_num))⟩
    exact ⟨x, hx.1, hxe⟩
  choose a ha hga using hex
  let α (k : ℕ) : ℝ := if k = 0 then r else a k
  have hα0 : α 0 = r := by simp [α]
  have hαr (k) : r ≤ α k := by simp only [α]; split_ifs; exacts [le_rfl, ha k]
  have hαg (k) : g (α k) = c*(1/2)^k := by
    simp only [α]; split_ifs with hk
    · rw [hk]; simp [c]
    · exact hga k
  have hαR (k) : α k ∈ Ici R := hrR.trans (hαr k)
  have hstep (k) : α k < α (k+1) := by
    by_contra! h
    have h3 := hanti (hαR (k+1)) (hαR k) h
    rw [hαg, hαg, pow_succ] at h3
    have : 0 < c*(1/2)^k := by positivity
    linarith
  have hval (k) (x) (hx : x ∈ Icc (α k) (α (k+1))) : c*(1/2)^(k+1) ≤ g x ∧ g x ≤ c*(1/2)^k := by
    have hxR : x ∈ Ici R := (hαR k).trans hx.1
    rw [← hαg, ← hαg]
    exact ⟨hanti hxR (hαR _) hx.2, hanti (hαR k) hxR hx.1⟩
  refine ⟨α, hα0, strictMono_nat_of_lt_succ hstep, fun k x hx y hy => ⟨?_, ?_⟩, fun x hx hrx => ?_,
    fun m => ?_⟩
  · exact lt_of_lt_of_le (by positivity) (hval k x hx).1
  · have h3 := (hval k x hx).2
    have h4 := (hval k y hy).1
    rw [pow_succ] at h4
    linarith
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < g x/c by positivity)
      (show (1/2:ℝ) < 1 by norm_num)
    rw [lt_div_iff₀ h0] at hk
    refine ⟨k, ?_⟩
    by_contra! h
    have := hanti (hαR k) (hrR.trans hrx) h
    rw [hαg] at this
    linarith
  · have hterm (k : ℕ) : (∫ x in α k..α (k+1), g x)^(2/3:ℝ) ≤ H*c^ζ*ρ^k := by
      have hle := (hstep k).le
      set y := c*(1/2)^k with hy
      have hy0 : 0 < y := by positivity
      have hα1 : 1 ≤ α (k+1) := hr1.trans (hαr _)
      have q1 : (∫ x in α k..α (k+1), g x) ≤ y*α (k+1) := by
        have h3 := intervalIntegral.integral_mono_on (g := fun _ => y) hle
          ((hc.mono fun x hx => by
            rw [uIcc_of_le hle] at hx; exact (hαR k).trans hx.1).intervalIntegrable (μ := volume))
          intervalIntegrable_const fun x hx => (hval k x hx).2
        rw [intervalIntegral.integral_const, smul_eq_mul] at h3
        nlinarith [hαr k]
      have q2 : α (k+1) ≤ (2*K/y)^β := by
        have h3 := hpow (α (k+1)) (h2.trans (hαr _))
        rw [hαg, pow_succ] at h3
        have h4 : (α (k+1))^(1+δ) ≤ 2*K/y := by
          rw [le_div_iff₀ hy0]
          have : α (k+1)^(1+δ)*(c*((1/2)^k*(1/2))) = α (k+1)^(1+δ)*y/2 := by rw [hy]; ring
          linarith
        have h5 := Real.rpow_le_rpow (by positivity) h4 hβ0.le
        rwa [← Real.rpow_mul (by linarith), show (1+δ)*β = 1 by
          simp only [β]; field_simp, Real.rpow_one] at h5
      have q3 : (∫ x in α k..α (k+1), g x) ≤ (2*K)^β*y^(1-β) := by
        refine q1.trans ((mul_le_mul_of_nonneg_left q2 hy0.le).trans_eq ?_)
        rw [Real.div_rpow (by positivity) hy0.le, Real.rpow_sub hy0, Real.rpow_one]
        ring
      have q0 : 0 ≤ ∫ x in α k..α (k+1), g x :=
        intervalIntegral.integral_nonneg_of_forall hle hg0
      refine (Real.rpow_le_rpow q0 q3 (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy0.le, mul_assoc]
      congr 1
      change y^ζ = _
      rw [hy, Real.mul_rpow h0.le (by positivity)]
      congr 1
      simp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (k:ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [← Finset.mul_sum]
    refine le_trans ?_ h1
    rw [mul_div_assoc]
    have h4 : ∑ k ∈ Finset.range m, ρ^k ≤ 1/(1-ρ) := by
      rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have : 0 < 1-ρ := by linarith
      gcongr
      linarith [pow_nonneg hρ0.le m]
    calc _ ≤ H*c^ζ*(1/(1-ρ)) := by
          gcongr
      _ = _ := by ring

/-! ### The number of bins that meet a tail -/

theorem tail_meet : ∃ C : ℝ, 0 < C ∧ ∀ {J : Set ℝ} {f : ℝ → ℝ}, H1On J f →
    ∀ (u w : ℕ → ℝ) (S : Set ℝ) (ε : ℝ), MeasurableSet S →
    (∀ k, u k ∈ J ∧ 0 < w k ∧ 0 < (∫ x in u k..u k+w k, f x) ∧ FlatOn f (u k) (u k+w k)) →
    (∀ x ∈ S, 0 < f x → ∃ k, x ∈ Ico (u k) (u k+w k)) →
    (∀ m, ∑ k ∈ Finset.range m, (∫ x in u k..u k+w k, f x)^(2/3:ℝ) ≤ ε) →
    ∀ n : ℕ, MeetBound J f n S (C*ε*(n:ℝ)^(2/3:ℝ) + 1) := by
  obtain ⟨C, hC, hpiece⟩ := flat_piece
  refine ⟨C, hC, fun {J f} h u w S ε hS hI hcov hsum n => ?_⟩
  have hf := h.density
  have := hf.prob
  let U (m : ℕ) : Set ℝ := ⋃ k ∈ Finset.range m, Ico (u k) (u k+w k)
  have hUm (m) : MeasurableSet (U m) := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have hUmono : Monotone U := fun a b hab => biUnion_subset_biUnion_left
    (Finset.coe_subset.mpr (Finset.range_mono hab))
  have hlim : Tendsto (fun m => (tailLaw f).real (S \ U m)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := tailLaw f) (s := fun m => S \ U m)
      (fun m => (hS.diff (hUm m)).nullMeasurableSet)
      (fun a b hab => sdiff_subset_sdiff_right (hUmono hab)) ⟨0, measure_ne_top _ _⟩
    have h2 : tailLaw f (⋂ m, S \ U m) = 0 := by
      refine measure_mono_null (t := S ∩ ⋂ m, (U m)ᶜ) (fun x hx => ?_) ?_
      · rw [mem_iInter] at hx
        exact ⟨(hx 0).1, mem_iInter.mpr fun m => (hx m).2⟩
      · have hms : MeasurableSet (S ∩ ⋂ m, (U m)ᶜ) :=
          hS.inter (MeasurableSet.iInter fun m => (hUm m).compl)
        rw [tailLaw, withDensity_apply _ hms]
        refine (setLIntegral_congr_fun hms fun x hx => ?_).trans lintegral_zero
        rw [ENNReal.ofReal_eq_zero]
        by_contra! hpos
        obtain ⟨k, hk⟩ := hcov x hx.1 hpos
        exact mem_iInter.mp hx.2 (k+1)
          (mem_biUnion (Finset.mem_coe.mpr (Finset.self_mem_range_succ k)) hk)
    rw [h2] at h1
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨m, hm⟩ := ((hlim.const_mul (n:ℝ)).eventually_le_const
    (show (n:ℝ)*0 < 1 by norm_num)).exists
  have h1 := MeetBound.iUnion hf (fun k => hpiece h _ (hI k).1 _ (hI k).2.1 (hI k).2.2.1
    (hI k).2.2.2 n) m
  refine (h1.union (MeetBound.tally hf (hS.diff (hUm m)))).mono
    (fun x hx => (em (x ∈ U m)).imp id fun h => ⟨hx, h⟩) (add_le_add ?_ hm)
  have h2 (k : ℕ) : C*(n*∫ x in u k..u k+w k, f x)^(2/3:ℝ) =
      C*(n:ℝ)^(2/3:ℝ)*(∫ x in u k..u k+w k, f x)^(2/3:ℝ) := by
    rw [Real.mul_rpow (Nat.cast_nonneg n) (hI k).2.2.1.le]; ring
  simp_rw [h2]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum m) (by positivity)).trans_eq (by ring)

theorem H1On.cont (h : H1On J f) {a : ℝ} (ha : a ∈ J) : ContinuousOn f (Ici a) := by
  intro x hx
  have h1 := (h.ac a ha (x+1) (by linarith [mem_Ici.mp hx])).continuousOn
  rw [uIcc_of_le (by linarith [mem_Ici.mp hx])] at h1
  refine (h1 x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio (x+1), isOpen_Iio, by simp, fun y hy => ⟨hy.2, hy.1.le⟩⟩

/-- **The right tail.** -/
theorem H1On.right_tail (h : H1On J f) (ht : Tame f) (r₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, r₀ ≤ r ∧ ∀ n : ℕ, MeetBound J f n (Ici r) (ε*(n:ℝ)^(2/3:ℝ) + 1) := by
  obtain ⟨C, hC, htail⟩ := tail_meet
  obtain ⟨R, hR⟩ := ht.right
  obtain ⟨δ, hδ, hm⟩ := ht.moment
  have h1J : ∀ x, 0 ≤ x → x ∈ J := fun x hx => by
    rcases h.shape with rfl | rfl
    · exact mem_univ x
    · exact hx
  set R' := max R 0
  obtain ⟨r, r0, r1, r2, r3⟩ := exists_levels h.density.nonneg (h.cont (h1J R' (le_max_right _ _)))
    (hR.mono (Ici_subset_Ici.mpr (le_max_left _ _))) hδ hm r₀ (show 0 < ε/C by positivity)
  refine ⟨r, r0, fun n => ?_⟩
  rcases r3 with r3 | ⟨α, a0, a1, a2, a3, a4⟩
  · refine (MeetBound.tally h.density measurableSet_Ici).mono le_rfl ?_
    rw [real_eq h.density measurableSet_Ici, setIntegral_eq_zero_of_forall_eq_zero r3, mul_zero]
    positivity
  have hα (k) : r ≤ α k := a0 ▸ a1.monotone (Nat.zero_le k)
  have hw (k) : α k + (α (k+1) - α k) = α (k+1) := by ring
  refine (htail h α (fun k => α (k+1) - α k) (Ici r) (ε/C) measurableSet_Ici (fun k => ?_)
    (fun x hx hfx => ?_) (fun m => ?_) n).mono le_rfl (le_of_eq (by field_simp))
  · rw [hw]
    have hlt := a1 (Nat.lt_succ_self k)
    refine ⟨h1J _ (by linarith [hα k]), sub_pos.mpr hlt, ?_, .inr (hR.mono fun x hx => ?_),
      fun x hx y hy => (a2 k x hx y hy).2⟩
    · exact intervalIntegral.intervalIntegral_pos_of_pos_on h.density.integrable.intervalIntegrable
        (fun x hx => (a2 k x (Ioo_subset_Icc_self hx) x (Ioo_subset_Icc_self hx)).1) hlt
    · exact ((le_max_left R 0).trans (r1.trans (hα k))).trans hx.1
  · have hex := a3 x hfx hx
    classical
    have hf := Nat.find_spec hex
    have h0 : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h => by
      rw [h, a0] at hf; exact hf.not_ge hx
    refine ⟨Nat.find hex - 1, ?_⟩
    have h2 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    rw [hw, Nat.sub_add_cancel h0]
    exact ⟨not_lt.mp h2, hf⟩
  · simp only [hw]; exact a4 m

/-- **The left tail** on the line. -/
theorem H1On.left_tail (h : H1On univ f) (ht : Tame f) (r₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, r₀ ≤ r ∧ ∀ n : ℕ, MeetBound univ f n (Iio (-r)) (ε*(n:ℝ)^(2/3:ℝ) + 1) := by
  obtain ⟨C, hC, htail⟩ := tail_meet
  obtain ⟨R, hR⟩ := ht.left
  obtain ⟨δ, hδ, hm⟩ := ht.moment
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (h.cont (mem_univ (x-1))).continuousAt (Ici_mem_nhds (by linarith))
  obtain ⟨r, r0, r1, r2, r3⟩ := exists_levels (g := fun x => f (-x)) (R := -R)
    (fun x => h.density.nonneg _) (hcont.comp continuous_neg).continuousOn
    (fun x hx y hy hxy => hR (by have := mem_Ici.mp hy; simp only [mem_Iic]; linarith)
      (by have := mem_Ici.mp hx; simp only [mem_Iic]; linarith) (neg_le_neg hxy))
    hδ (by simpa using hm.comp_neg) r₀ (show 0 < ε/C by positivity)
  refine ⟨r, r0, fun n => ?_⟩
  rcases r3 with r3 | ⟨α, a0, a1, a2, a3, a4⟩
  · refine (MeetBound.tally h.density measurableSet_Iio).mono le_rfl ?_
    rw [real_eq h.density measurableSet_Iio, setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
    · positivity
    · intro x hx
      have := r3 (-x) (by have := mem_Iio.mp hx; linarith)
      rwa [neg_neg] at this
  have hα (k) : r ≤ α k := a0 ▸ a1.monotone (Nat.zero_le k)
  have hw (k) : -α (k+1) + (α (k+1) - α k) = -α k := by ring
  have hint (k) : (∫ x in -α (k+1)..-α k, f x) = ∫ x in α k..α (k+1), f (-x) := by
    rw [intervalIntegral.integral_comp_neg]
  have a2' (k) (x) (hx : x ∈ Icc (-α (k+1)) (-α k)) (y) (hy : y ∈ Icc (-α (k+1)) (-α k)) :
      0 < f x ∧ f x ≤ 2*f y := by
    have := a2 k (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa only [neg_neg] using this
  refine (htail h (fun k => -α (k+1)) (fun k => α (k+1) - α k) (Iio (-r)) (ε/C) measurableSet_Iio
    (fun k => ?_) (fun x hx hfx => ?_) (fun m => ?_) n).mono le_rfl (le_of_eq (by field_simp))
  · rw [hw]
    have hlt := a1 (Nat.lt_succ_self k)
    refine ⟨mem_univ _, sub_pos.mpr hlt, ?_, .inl (hR.mono fun x hx => ?_),
      fun x hx y hy => (a2' k x hx y hy).2⟩
    · exact intervalIntegral.intervalIntegral_pos_of_pos_on h.density.integrable.intervalIntegrable
        (fun x hx => (a2' k x (Ioo_subset_Icc_self hx) x (Ioo_subset_Icc_self hx)).1)
        (neg_lt_neg hlt)
    · have := hα k
      simp only [mem_Iic]; linarith [hx.2]
  · have hx' : r < -x := by have := mem_Iio.mp hx; linarith
    have hex : ∃ k, -x ≤ α k := (a3 (-x) (by simpa using hfx) hx'.le).imp fun k h => h.le
    classical
    have hf := Nat.find_spec hex
    have h0 : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h => by
      rw [h, a0] at hf; exact hf.not_gt hx'
    refine ⟨Nat.find hex - 1, ?_⟩
    have h2 := not_le.mp (Nat.find_min hex (m := Nat.find hex - 1) (by omega))
    rw [hw, Nat.sub_add_cancel h0]
    exact ⟨by linarith, by linarith⟩
  · simp only [hw, hint]; exact a4 m

end OracleCount.LineCount

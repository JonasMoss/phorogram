module
public import AllowedBins.Hot
import Mathlib.Tactic

/-! A fit that beats the price with many hot bins has a large integral of H². Then its loss is
large, because the integral of H² for a coarse histogram is close to that of f². -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised CutTree SharpRisk
open scoped Classical

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B Q : Bins} {η τ v b G a Δ : ℝ} {t s : CutTree}

theorem energy_integral (hB : FreePartition B) (X : Fin n → ℝ) :
    IntervalIntegrable (fun x => histogram X B x^2) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, histogram X B x^2 = energy X B := by
  have h := hB.integrate X (fun c _ => c^2) fun _ => continuous_const
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, energy]

/-- Two histograms of small loss have nearly the same integral of H². -/
theorem energy_close (hf : H1Density f) (hB : FreePartition B) (hQ : FreePartition Q)
    (X : Fin n → ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    energy X B ≤ (1+a)*energy X Q + 4/a*(histLoss f X B + histLoss f X Q) := by
  rw [← (energy_integral hB X).2, ← (energy_integral hQ X).2, histLoss_ext f X B,
    histLoss_ext f X Q, histLoss, histLoss]
  have hc := hf.dens.cont
  have i1 := (energy_integral hB X).1
  have i2 := (energy_integral hQ X).1
  have i3 := (hB.integrate X (fun c x => (c-ext f x)^2) fun _ => by fun_prop).1
  have i4 := (hQ.integrate X (fun c x => (c-ext f x)^2) fun _ => by fun_prop).1
  rw [← intervalIntegral.integral_add i3 i4, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i2.const_mul _)
      ((i3.add i4).const_mul _)]
  refine intervalIntegral.integral_mono_on zero_le_one i1
    ((i2.const_mul _).add ((i3.add i4).const_mul _)) fun x _ => ?_
  set p := histogram X B x
  set q := histogram X Q x
  set y := ext f x
  have h1 : 4/a*((p-y)^2+(q-y)^2) = 4*((p-y)^2+(q-y)^2)/a := by ring
  rw [h1, ← sub_le_iff_le_add', le_div_iff₀ ha]
  -- p = q + D with D² at most 2((p-y)² + (q-y)²)
  have h2 : (p-q)^2 ≤ 2*((p-y)^2+(q-y)^2) := by nlinarith [sq_nonneg (p-y+(q-y))]
  nlinarith [sq_nonneg (a*q-(p-q)), mul_nonneg (sub_nonneg.2 ha1) (sq_nonneg (p-q))]

/-- The tree has all its prunings in the family A, and the cost of a pruning is at most β times
the number of bins plus the sum of the heights. No cost is negative. -/
structure Offers (X : Fin n → ℝ) (β : ℝ) (cost : Bins → ℝ) (A : Set Bins) (t : CutTree) : Prop where
  free : ∀ B ∈ A, FreePartition B ∧ 0 ≤ cost B
  keep : ∀ s, Prunes s t → s.bins 0 1 ∈ A ∧
    cost (s.bins 0 1) ≤ β*∑ e ∈ s.bins 0 1, (1+sampleHeight X e.1 e.2)

/-- **Many hot bins make every fitted histogram bad.** -/
theorem hot_loss (hf : H1Density f) {M : ℝ} (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hn : 0 < n)
    (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hv : 0 < v) (hnv : 1 ≤ n*v)
    (hΔ : 0 ≤ Δ) (herr : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |massErr (ext f) X x y| ≤ Δ)
    (hb1 : 1 ≤ b) (hb : M+Δ/(η*τ) ≤ b)
    (ht : t.Balanced η) (hw : ∀ e ∈ t.bins 0 1, v ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ)
    {hot : ℝ × ℝ → Prop} (hhot : ∀ e ∈ t.bins 0 1, hot e → 2*b ≤ sampleHeight X e.1 e.2 ∧
      8*G ≤ n*((e.2-e.1)*sampleHeight X e.1 e.2^2))
    {d : ℕ} (hd : t.height ≤ d) {β price : ℝ} (hβ : 0 ≤ β) (hp : 0 ≤ price)
    {cost : Bins → ℝ} {A : Set Bins} (hA : Offers X β cost A t)
    (hB : NearBest .squares price cost X A B) {C ε : ℝ}
    (hC : C = price*β*(1+b+price*β/2)) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hgain : n*ε + C/(η*τ) + 1 ≤ ((t.bins 0 1).filter hot).card*(G-C*d)) :
    ε^2/(16*b^2) ≤ histLoss f X B +
      (τ^2*slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)) + (Δ/(η*τ))^2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hητ : 0 < η*τ := mul_pos hη hτ
  have hητ1 : η*τ ≤ 1 := by nlinarith
  have hf' := hf.dens
  have hcalm (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : η*τ ≤ y-x) : sampleHeight X x y ≤ b := by
    have hxy' : 0 < y-x := hητ.trans_le hxy
    have h1 := (abs_le.1 (herr x y hx (by linarith) hy)).2
    have h2 : ∫ z in x..y, ext f z ≤ M*(y-x) := by
      refine (intervalIntegral.integral_mono_on (by linarith) (hf'.cont.intervalIntegrable _ _)
        intervalIntegrable_const fun z hz => ?_).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
      have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hx.trans hz.1, hz.2.trans hy⟩
      rw [ext_eq hz']; exact hM z hz'
    rw [massErr, prim_sub hf'.cont] at h1
    rw [sampleHeight, div_le_iff₀ hxy']
    have h3 : Δ ≤ Δ/(η*τ)*(y-x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hητ]; exact mul_le_mul_of_nonneg_left hxy hΔ
    have := mul_le_mul_of_nonneg_right hb hxy'.le
    linarith
  have hheat : Heated X η τ v b G t hot 0 1 :=
    ⟨ht, fun e he => (hw e he).1, fun e he => (hw e he).2, hcalm, hhot⟩
  obtain ⟨q, s, h1, h2, h3, h4⟩ := hot_prune (mul_nonneg hp hβ) hη hv hnv (by linarith)
    zero_lt_one hheat hd (by rwa [sub_zero])
  rw [← hC] at h4
  have hqf : FreePartition (q.bins 0 1) := bins_free hη (h1.balanced ht)
  have hsf : FreePartition (s.bins 0 1) := bins_free hη (h2.balanced ht)
  have hcard : ((q.bins 0 1).card:ℝ) ≤ 1/(η*τ) := by
    have := wide_card hqf subset_rfl fun e he => (h3 e he).1
    rwa [le_div_iff₀ hητ]
  have hC0 : 0 ≤ C := by rw [hC]; have := mul_nonneg hp hβ; positivity
  -- compare the scores
  obtain ⟨hBf, hB0⟩ := hA.free B hB.1
  have hs := hB.2 _ (hA.keep s h2).1
  rw [value_squares hsf, value_squares hBf] at hs
  have hs2 := mul_le_mul_of_nonneg_left (hA.keep s h2).2 hp
  have hs3 := mul_nonneg hp hB0
  have hs4 := mul_le_mul_of_nonneg_left hcard hC0
  have hgap : energy X (q.bins 0 1) + ε ≤ energy X B := by
    refine le_of_mul_le_mul_left ?_ hn'
    have e1 : C*(1/(η*τ)) = C/(η*τ) := by ring
    change n*energy X (q.bins 0 1) + _ ≤ n*energy X (s.bins 0 1) - _ + _ at h4
    rw [e1] at hs4
    rw [mul_add]
    linarith
  -- the coarse histogram
  have hEq : energy X (q.bins 0 1) ≤ b^2 := by
    have h5 : ∑ e ∈ q.bins 0 1, (e.2-e.1) = 1 := by
      have h := hqf.integrate X (fun _ _ => 1) fun _ => continuous_const
      simpa using h.2.symm
    calc _ ≤ ∑ e ∈ q.bins 0 1, (e.2-e.1)*b^2 := by
          refine Finset.sum_le_sum fun e he => ?_
          have h6 := hqf.proper e he
          have h7 : 0 ≤ sampleHeight X e.1 e.2 := div_nonneg (div_nonneg (Finset.sum_nonneg
            fun _ _ => by split_ifs <;> norm_num) hn'.le) (sub_pos.2 h6.2.1).le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7
            (hcalm _ _ h6.1 h6.2.2 (h3 e he).1) 2) (sub_pos.2 h6.2.1).le
      _ = b^2 := by rw [← Finset.sum_mul, h5, one_mul]
  have hLq : histLoss f X (q.bins 0 1) ≤
      τ^2*slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)) + (Δ/(η*τ))^2 := by
    rw [histLoss_ise hf hqf]
    refine (ise_le (R := fun _ => Δ) hf' hqf (fun c hc t ht => ?_)
      fun c hc => (h3 c hc).2).trans (add_le_add le_rfl ?_)
    · have := hqf.proper c hc
      exact herr _ _ this.1 ht.1 (ht.2.trans this.2.2)
    · calc noiseOf (fun _ => Δ) (q.bins 0 1) ≤ ∑ c ∈ q.bins 0 1, Δ^2/(η*τ) :=
            Finset.sum_le_sum fun c hc => div_le_div_of_nonneg_left (sq_nonneg _) hητ (h3 c hc).1
        _ = (q.bins 0 1).card*(Δ^2/(η*τ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1/(η*τ)*(Δ^2/(η*τ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
  rcases hε.eq_or_lt with rfl | hε0
  · have := histLoss_nonneg f X B
    have h0 := histLoss_nonneg f X (q.bins 0 1)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    linarith
  have hb2 : 1 ≤ b^2 := one_le_pow₀ hb1
  have hc := energy_close hf hBf hqf X (a := ε/(2*b^2)) (by positivity)
    ((div_le_one (by positivity)).2 (by linarith))
  have h5 : ε/(2*b^2)*energy X (q.bins 0 1) ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left hEq (by positivity)).trans_eq (by field_simp)
  have h6 : ε/2 ≤ 4/(ε/(2*b^2))*(histLoss f X B+histLoss f X (q.bins 0 1)) := by linarith
  have h7 : 4/(ε/(2*b^2)) = 8*b^2/ε := by field_simp; norm_num
  rw [h7, div_mul_eq_mul_div, le_div_iff₀ hε0] at h6
  have h8 : ε^2/(16*b^2) ≤ histLoss f X B+histLoss f X (q.bins 0 1) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

end OracleCount.AllowedBins

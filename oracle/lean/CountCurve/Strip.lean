import CountCurve.Couple
import CountCurve.Row

/-! # The bins in the strip at the right end cost little -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {w ε : ℝ}

/-- The cost of a bin [a,b] relative to the height F. -/
def phys (f : ℝ → ℝ) (X : Fin n → ℝ) (F q a b : ℝ) : ℝ :=
  n * (-(b-a)*(sampleHeight X a b - F)^2 + q * ∫ x in a..b, (f x - sampleHeight X a b)^2)

def StripOK (f : ℝ → ℝ) (X : Fin n → ℝ) (w s ε : ℝ) : Prop :=
  ∀ a b, s ≤ a → a + w ≤ b → b ≤ 1 → ∀ q, |q| ≤ 1/2 → |w * phys f X (f s) q a b| ≤ ε

theorem phys_small (hf : Continuous f) {L A s a b q : ℝ} (hw : 0 < w) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |f x - f y| ≤ L*|x-y|) (hsa : s ≤ a) (hab : a + w ≤ b) (hbA : b ≤ s + A)
    (hq : |q| ≤ 1/2) :
    |w * phys f X (f s) q a b| ≤ 4*(n*massErr f X a b^2) + 5*(n*w*L^2*A^3) := by
  have hlt : a < b := by linarith
  have hl : 0 < b - a := by linarith
  have hA : b - a ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have near : ∀ x ∈ Icc a b, |f x - f s| ≤ L*A := fun x hx => (hL x s).trans
    (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]) hL0)
  have havg : |(prim f b - prim f a) - (b-a)*f s| ≤ (b-a)*(L*A) := by
    have e : (prim f b - prim f a) - (b-a)*f s = ∫ x in a..b, (f x - f s) := by
      rw [prim_sub hf, intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    rw [e, ← Real.norm_eq_abs, mul_comm]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L*A) fun y hy => ?_).trans_eq
      (by rw [abs_of_pos hl])
    rw [uIoc_of_le hlt.le] at hy
    exact near y (Ioc_subset_Icc_self hy)
  set g := sampleHeight X a b with hg
  have h1 : (b-a)*(g - f s)^2 ≤ 2*massErr f X a b^2/w + 2*(L^2*A^3) := by
    have e : (b-a)*(g - f s) = massErr f X a b + ((prim f b - prim f a) - (b-a)*f s) := by
      rw [hg, sampleHeight, massErr]; field_simp; ring
    have e2 : (b-a)*(g - f s)^2 = ((b-a)*(g - f s))^2/(b-a) := by field_simp
    have b1 : ((prim f b - prim f a) - (b-a)*f s)^2 ≤ ((b-a)*(L*A))^2 :=
      sq_le_sq' (abs_le.mp havg).1 (abs_le.mp havg).2
    have b2 : ((b-a)*(g - f s))^2 ≤ 2*massErr f X a b^2 + 2*((b-a)*(L*A))^2 := by
      rw [e]
      nlinarith [sq_nonneg (massErr f X a b - ((prim f b - prim f a) - (b-a)*f s))]
    rw [e2]
    calc _ ≤ (2*massErr f X a b^2 + 2*((b-a)*(L*A))^2)/(b-a) := by gcongr
      _ = 2*massErr f X a b^2/(b-a) + 2*((b-a)*(L*A)^2) := by field_simp
      _ ≤ 2*massErr f X a b^2/w + 2*(A*(L*A)^2) := by gcongr; linarith
      _ = _ := by ring
  have h2 : ∫ x in a..b, (f x - g)^2 ≤ 2*((b-a)*(g - f s)^2) + 2*(L^2*A^3) := by
    have := intervalIntegral.integral_mono_on (μ := volume) hlt.le
      (f := fun x => (f x - g)^2) (g := fun _ => 2*(g - f s)^2 + 2*(L*A)^2)
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const fun x hx => by
        have := near x hx
        have h3 : (f x - f s)^2 ≤ (L*A)^2 := sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
        nlinarith [sq_nonneg ((f x - f s) + (g - f s))]
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have h4 : (b-a)*(L*A)^2 ≤ A*(L*A)^2 := by gcongr
    calc _ ≤ _ := this
      _ = 2*((b-a)*(g - f s)^2) + 2*((b-a)*(L*A)^2) := by ring
      _ ≤ _ := by linarith
  have h0 : 0 ≤ ∫ x in a..b, (f x - g)^2 :=
    intervalIntegral.integral_nonneg_of_forall hlt.le fun _ => sq_nonneg _
  have h5 : |-(b-a)*(g - f s)^2 + q*∫ x in a..b, (f x - g)^2| ≤
      2*(2*massErr f X a b^2/w + 2*(L^2*A^3)) + L^2*A^3 := by
    have p0 : 0 ≤ (b-a)*(g - f s)^2 := by positivity
    have p1 : |q*∫ x in a..b, (f x - g)^2| ≤ 1/2*(2*((b-a)*(g - f s)^2) + 2*(L^2*A^3)) := by
      rw [abs_mul, abs_of_nonneg h0]; gcongr
    rw [abs_le] at p1 ⊢
    constructor <;> linarith [p1.1, p1.2]
  unfold phys
  rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_nonneg hn]
  calc _ ≤ w*(n*(2*(2*massErr f X a b^2/w + 2*(L^2*A^3)) + L^2*A^3)) := by gcongr
    _ = _ := by field_simp; ring

theorem strip_likely {c : ℝ} {w : ℕ → ℝ} (h : FactorFour.Density f) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (J : ℕ)
    {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ s, 0 ≤ s → s ≤ 1 → 1 - s ≤ 2*(w n*J) →
      (iidLaw (densLaw f) n).real {X | ¬StripOK f X (w n) s ε} ≤ η := by
  have H := h.h1
  obtain ⟨L, hL0, hL⟩ := exists_lip h
  obtain ⟨M, hM, hmax⟩ := window_pairs
  have hf := H.dens.cont
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hwz := width_zero hc hw
  obtain ⟨S, hS, hmass⟩ : ∃ S : ℝ, 0 < S ∧ ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 →
      prim (ext f) r - prim (ext f) l ≤ S*(r-l) :=
    ⟨_, add_pos_of_pos_of_nonneg zero_lt_two
      (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _),
      fun l r h1 h2 h3 => dens_mass_le H.dens h1 h2 h3⟩
  let t := √(η*ε^2/(64*M))
  have ht : 0 < t := by simp only [t]; positivity
  have ht2 : t^2 = η*ε^2/(64*M) := Real.sq_sqrt (by positivity)
  have l1 : Tendsto (fun n => S*(2*(w n*J)) + 1/(n:ℝ)) atTop (𝓝 0) := by
    have := ((hwz.mul_const (J:ℝ)).const_mul 2).const_mul S
    simpa using this.add tendsto_one_div_atTop_nhds_zero_nat
  have l2 : Tendsto (fun n : ℕ => 40*L^2*J^3*(n*(w n)^3)*w n) atTop (𝓝 0) := by
    simpa using ((cube_limit hw).const_mul (40*L^2*(J:ℝ)^3)).mul hwz
  filter_upwards [width_window hc zero_lt_one hw, l1.eventually (gt_mem_nhds
    (show 0 < min t (1/2) by positivity)), l2.eventually (gt_mem_nhds (half_pos he))]
    with n hn h1 h2 s hs0 hs1 hs2
  obtain ⟨h1, h1'⟩ := lt_min_iff.mp h1
  have hw' := hn.2.1
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have hinv : 0 < 1/(n:ℝ) := by positivity
  have hm := hmass s 1 hs0 hs1 le_rfl
  have hm2 : prim (ext f) 1 - prim (ext f) s ≤ S*(2*(w n*J)) :=
    hm.trans (mul_le_mul_of_nonneg_left hs2 hS.le)
  have hm0 : 0 ≤ prim (ext f) 1 - prim (ext f) s := sub_nonneg.mpr (H.dens.mono hs1)
  obtain ⟨K, hKm, hK0, hKi, hKe, hKb⟩ := hmax (ext f) _ H.dens n hn.1 s 1 hs0 hs1 le_rfl
    (by linarith)
  rw [H.law_ext] at hKi hKe hKb
  have := H.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  let v := (n*ε/8)^2
  have hv : 0 < v := by simp only [v]; positivity
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hK0) hKi v
  have hbound : (iidLaw (densLaw f) n).real {X | v ≤ K X} ≤ η := by
    refine le_of_mul_le_mul_left ((hmark.trans hKe).trans ?_) hv
    have e1 : (n:ℝ)*(prim (ext f) 1 - prim (ext f) s) + 1 ≤ n*t := by
      have : (n:ℝ)*(prim (ext f) 1 - prim (ext f) s) + 1 =
          n*(prim (ext f) 1 - prim (ext f) s + 1/n) := by field_simp
      rw [this]; gcongr; linarith
    calc _ ≤ M*(n*t)^2 := by gcongr
      _ = v*η := by rw [mul_pow, ht2]; simp only [v]; field_simp; norm_num
  refine le_trans ?_ hbound
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hKb] with X hX hbad
  by_contra hno
  have hno : K X < v := not_le.mp hno
  refine hbad fun a b hsa hab hb1 q hq => ?_
  have hlt : a ≤ b := by linarith
  have a0 : 0 ≤ a := hs0.trans hsa
  have g1 := phys_small (X := X) hf hw' hL0 hL hsa hab (show b ≤ s + 2*(w n*J) by linarith) hq
  have e1 : phys (ext f) X (ext f s) q a b = phys f X (f s) q a b := by
    unfold phys
    rw [ext_eq ⟨hs0,hs1⟩]
    congr 3
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hlt] at hx
    simp only [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨a0.trans hx.1, hx.2.trans hb1⟩)]
  rw [e1] at g1
  refine g1.trans ?_
  have g2 := (hX a b hsa hlt hb1).trans_lt hno
  have g3 : (n * massErr (ext f) X a b)^2 < n*ε/8 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← pow_mul]; exact g2
  have g4 : n*massErr (ext f) X a b^2 < ε/8 := by
    have : n*(n*massErr (ext f) X a b^2) < n*(ε/8) := by linarith
    exact lt_of_mul_lt_mul_left this hn0.le
  have g5 : 5*(n*w n*L^2*(2*(w n*J))^3) = 40*L^2*J^3*(n*(w n)^3)*w n := by ring
  rw [g5]; linarith

end OracleCount.CountCurve

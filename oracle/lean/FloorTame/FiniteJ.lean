import FloorTame.Above
import FloorTame.Side
import FloorTame.Tree

/-! # If J is finite, the floor costs at most n^(-2/3)

Let f have finitely many special places, and let J(f) be finite. Then peak(f, log n / n) is at most a multiple of n^(-2/3)
(`peak_finite`). Near a place f⁴ is at most C / (y log³(1/y)), where y is the distance. Above the height
H = n^(1/3)/log n this leaves of ∫f² at most a multiple of 1/(H² log³ H), which is less than n^(-2/3). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRate (Places Scaled Mild PoleAt pt lft rgt small)
open TameRisk (L2Dens Mono)
open SquareRisk.Lower (cut SDens)

variable {f : ℝ → ℝ} {E : Finset ℝ}

/-- **Near the places** f⁴ ≤ C/(y log³(1/y)), and away from them f is bounded. -/
theorem places_log (hS : SDens f) (hP : Places f E) (hT : Turns f E) (hJ : IntegrableOn (TameRisk.rate f) (Ioc 0 1)) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ ≤ Real.exp (-1) ∧ ∀ x ∈ Ioo (0:ℝ) 1, x ∉ E →
      (∃ p ∈ E, 0 < |x-p| ∧ |x-p| < ρ ∧ |x-p| * f x^4*Real.log (1/|x-p|)^3 ≤ C) ∨ f x ≤ C := by
  obtain ⟨r, K, hE⟩ := hP.scale
  have hr := hE.pos
  have one : ∀ p ∈ E, ∀ s : Bool, ∃ C, 0 ≤ C ∧ ∀ᶠ y in 𝓝[>] (0:ℝ), (Mild f s p r K ∨ PoleAt f s p r K⁻¹) →
      quart f s p y * Real.log (1/y)^3 ≤ C := by
    intro p hp s
    by_cases h : PoleAt f s p r K⁻¹
    · obtain ⟨r', hr', hm⟩ := hT p hp s r hr h.left h.right
      have hmin : 0 < min r r' := lt_min hr hr'
      obtain ⟨C, hC⟩ := pole_log (h.shrink hmin (min_le_left _ _)) hS hJ
        (hm.imp (·.mono (Ioo_subset_Ioo_right (min_le_right _ _))) (·.mono (Ioo_subset_Ioo_right (min_le_right _ _))))
      exact ⟨max C 0, le_max_right _ _, hC.mono fun y hy _ => hy.trans (le_max_left _ _)⟩
    · refine ⟨K^4*15^3, by positivity, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hr] with y hy hk
      exact mild_log (hk.resolve_right h) hS.nonneg hy (hy.2.trans_le hE.le_one)
  choose! C C0 hC using one
  have all : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ p ∈ E, ∀ s ∈ (Finset.univ : Finset Bool), (Mild f s p r K ∨ PoleAt f s p r K⁻¹) →
      quart f s p y * Real.log (1/y)^3 ≤ C p s :=
    (Finset.eventually_all E).mpr fun p hp => (Finset.eventually_all _).mpr fun s _ => hC p hp s
  obtain ⟨ρ, hρ, hρr, hall⟩ := small all (lt_min hr (Real.exp_pos (-1)))
  obtain ⟨D, hD⟩ := hP.mid hρ
  have c0 : 0 ≤ ∑ p ∈ E, ∑ s : Bool, C p s := Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun s _ => C0 p hp s
  refine ⟨1 + |D| + ∑ p ∈ E, ∑ s : Bool, C p s, ρ, by linarith [abs_nonneg D], hρ, hρr.trans (min_le_right _ _),
    fun x hx hxE => ?_⟩
  by_cases hnear : ∃ p ∈ E, |x-p| < ρ
  · obtain ⟨p, hp, h1⟩ := hnear
    have h0 : 0 < |x-p| := abs_pos.mpr (sub_ne_zero.mpr fun e => hxE (e ▸ hp))
    obtain ⟨s, e, hk⟩ := hE.side hp hx h0 (h1.trans_le (hρr.trans (min_le_left _ _)))
    have h2 := hall _ ⟨h0, h1⟩ p hp s (Finset.mem_univ s) (hk.imp And.right id)
    rw [quart, ← e] at h2
    refine Or.inl ⟨p, hp, h0, h1, h2.trans ?_⟩
    have b1 : C p s ≤ ∑ s : Bool, C p s := Finset.single_le_sum (fun s _ => C0 p hp s) (Finset.mem_univ s)
    have b2 : ∑ s : Bool, C p s ≤ ∑ p ∈ E, ∑ s : Bool, C p s :=
      Finset.single_le_sum (f := fun p => ∑ s : Bool, C p s) (fun p hp => Finset.sum_nonneg fun s _ => C0 p hp s) hp
    linarith [abs_nonneg D]
  · push Not at hnear
    exact Or.inr (((hD x hx hnear).2.2.trans (le_abs_self D)).trans (by linarith))

/-- **The height.** Above H a density with these bounds holds at most a multiple of 1/(H² log³ H). -/
theorem above_log (h : L2Dens f) {C ρ H : ℝ} (hC : 1 ≤ C) (hρ : ρ ≤ Real.exp (-1))
    (hx : ∀ x ∈ Ioo (0:ℝ) 1, x ∉ E → (∃ p ∈ E, 0 < |x-p| ∧ |x-p| < ρ ∧ |x-p| * f x^4*Real.log (1/|x-p|)^3 ≤ C) ∨ f x ≤ C)
    (hH : C ≤ H) (hH1 : 1 < H) :
    ∫ x in Ioc 0 1 ∩ {x | H < f x}, f x ^ 2 ≤ E.card * (4*C/(H^2*Real.log H^3)) := by
  set l := Real.log H with hl
  have hl0 : 0 < l := Real.log_pos hH1
  have hH0 : 0 < H := by linarith
  set δ := C/(H^4*l^3) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 := above_le (H := H) (a := √(C/l^3)) (δ := δ) (q := -(1/2)) h E (Real.sqrt_nonneg _) hδ0.le (by norm_num)
    fun x h01 hxE hHx => ?_
  · refine h1.trans_eq ?_
    congr 1
    have e : δ^(-(1/2)+1:ℝ) = √(C/l^3)/H^2 := by
      have e1 : δ = (C/l^3)/(H^2)^2 := by rw [hδ]; field_simp
      rw [show (-(1/2)+1:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, e1, Real.sqrt_div (by positivity),
        Real.sqrt_sq (by positivity)]
    have e2 : √(C/l^3)*√(C/l^3) = C/l^3 := Real.mul_self_sqrt (by positivity)
    rw [e]
    calc _ = 4*(√(C/l^3)*√(C/l^3))/H^2 := by norm_num; ring
      _ = _ := by rw [e2]; field_simp
  · rcases hx x h01 hxE with ⟨p, hp, h0, h2, h3⟩ | h2
    · set y := |x-p|
      have hF : 0 < f x := hH0.trans hHx
      have hy1 : 1 ≤ Real.log (1/y) := by
        rw [one_div, Real.log_inv, le_neg]
        have := Real.log_le_log h0 (h2.le.trans hρ)
        rwa [Real.log_exp] at this
      have h4 : y*H^4 ≤ C := by
        calc y*H^4 ≤ y*f x^4*1 := by rw [mul_one]; gcongr
          _ ≤ y*f x^4*Real.log (1/y)^3 := by gcongr; exact one_le_pow₀ hy1
          _ ≤ C := h3
      have h5 : l ≤ Real.log (1/y) := by
        refine Real.log_le_log hH0 ?_
        rw [le_div_iff₀ h0]
        have a1 : y*H^4 ≤ H := h4.trans hH
        have a2 : H*(y*H^3) ≤ H*1 := by nlinarith
        have a3 := le_of_mul_le_mul_left a2 hH0
        have a4 : H ≤ H^3 := by nlinarith [mul_pos hH0 hH0, mul_lt_mul hH1 hH1.le one_pos hH0.le]
        nlinarith
      have h6 : y*f x^4*l^3 ≤ C := le_trans (by gcongr) h3
      refine ⟨p, hp, ?_, ?_⟩
      · rw [hδ, le_div_iff₀ (by positivity)]
        calc y*(H^4*l^3) = y*H^4*l^3 := by ring
          _ ≤ y*f x^4*l^3 := by gcongr
          _ ≤ C := h6
      · rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
        refine Real.le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ h0, le_div_iff₀ (by positivity)]
        calc _ = y*f x^4*l^3 := by ring
          _ ≤ C := h6
    · exact absurd (h2.trans hH) (not_le.mpr hHx)

/-- The peak depends only on f on (0,1]. -/
theorem peak_cut (f : ℝ → ℝ) (t : ℝ) : peak (cut f) t = peak f t := by
  have e {A : Set ℝ} (hA : A ⊆ Ioc 0 1) (hm : MeasurableSet A) (k : ℕ) : ∫ x in A, cut f x^k = ∫ x in A, f x^k :=
    setIntegral_congr_fun hm fun x hx => by simp only [SquareRisk.Lower.cut_eq (hA hx)]
  have e1 {A : Set ℝ} (hA : A ⊆ Ioc 0 1) (hm : MeasurableSet A) : ∫ x in A, cut f x = ∫ x in A, f x := by
    simpa using e hA hm 1
  rw [peak, peak]
  congr 1
  ext v
  constructor
  · rintro ⟨A, hA, hm, h1, h2⟩; exact ⟨A, hA, hm, e1 hA hm ▸ h1, e hA hm 2 ▸ h2⟩
  · rintro ⟨A, hA, hm, h1, h2⟩; exact ⟨A, hA, hm, by rw [e1 hA hm]; exact h1, by rw [e hA hm]; exact h2⟩

/-- **The floor is free if J is finite.** -/
theorem peak_finite (h : L2Dens f) (hP : Places (cut f) E) (hT : Turns (cut f) E)
    (hJ : IntegrableOn (TameRisk.rate (cut f)) (Ioc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, peak f (Real.log n/n) ≤ C*(n:ℝ)^(-(2/3):ℝ) := by
  obtain ⟨C, ρ, hC, -, hρ, hx⟩ := places_log (TameRisk.Infinite.cut_sDens h) hP hT hJ
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : ∀ᶠ n : ℕ in atTop, Real.log (Real.log n) ≤ 1/12*Real.log n := by
    have := (Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/12 by norm_num))
    filter_upwards [hl.eventually this, hl.eventually_ge_atTop 1] with n h1 h2
    rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log n)] at h1
    exact (le_abs_self _).trans h1
  refine ⟨E.card*(256*C) + 1, by positivity, ?_⟩
  filter_upwards [hll, hl.eventually_ge_atTop 1, hl.eventually_gt_atTop (4*Real.log C), eventually_ge_atTop 3]
    with n h1 h2 h3 hn
  have hn0 : (0:ℝ) < n := by positivity
  set l := Real.log n with hld
  have hl0 : 0 < l := by linarith
  set H := (n:ℝ)^(1/3:ℝ)/l with hH
  have hH0 : 0 < H := by positivity
  have hlH : 1/4*l ≤ Real.log H := by
    rw [hH, Real.log_div (by positivity) hl0.ne', Real.log_rpow hn0]; linarith
  have hH1 : 1 < H := (Real.log_pos_iff hH0.le).mp (by linarith)
  have hCH : C ≤ H := (Real.log_le_log_iff (by linarith) hH0).mp (by linarith)
  have hS := TameRisk.Infinite.cut_sDens h
  have a1 := above_log (Survey.cut_l2 h) hC hρ hx hCH hH1
  have a2 := peak_le_height (Survey.cut_l2 h) (t := l/n) (by positivity) hH0.le
  rw [peak_cut] at a2
  have e0 : H*(l/n) = (n:ℝ)^(-(2/3):ℝ) := by
    have : (n:ℝ)^(-(2/3):ℝ) = (n:ℝ)^(1/3:ℝ)/n := by rw [← Real.rpow_sub_one hn0.ne']; norm_num
    rw [this, hH]; field_simp
  have e1 : 1/H^2 = (n:ℝ)^(-(2/3):ℝ)*l^2 := by
    rw [hH, div_pow, ← Real.rpow_mul_natCast hn0.le, Real.rpow_neg hn0.le]; norm_num; field_simp
  have a3 : 4*C/(H^2*Real.log H^3) ≤ 256*C*(n:ℝ)^(-(2/3):ℝ) := by
    calc _ ≤ 4*C/(H^2*(1/4*l)^3) := by gcongr
      _ = 256*C*(1/H^2)/l^3 := by field_simp; norm_num
      _ = 256*C*(n:ℝ)^(-(2/3):ℝ)*(1/l) := by rw [e1]; field_simp
      _ ≤ 256*C*(n:ℝ)^(-(2/3):ℝ)*1 := by gcongr; rw [div_le_one hl0]; exact h2
      _ = _ := mul_one _
  have a4 : (E.card:ℝ)*(4*C/(H^2*Real.log H^3)) ≤ E.card*(256*C*(n:ℝ)^(-(2/3):ℝ)) := by gcongr
  rw [e0] at a2
  linarith

end OracleCount.PrunedTree.FloorTame

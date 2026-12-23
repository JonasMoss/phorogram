module

public import SharpCount.WindowChoice

/-! # Summing over the cells of an interval

An interval of times is cut into cells of length w⁸ in units of 1/T. On a cell with energy at most
one, and outside an unlikely event, the quantity of interest is small. On the other cells Lemma 2
bounds it. The choice of w controls all terms at once. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T a h w t₀ t₁ L D : ℝ}

/-- Lemma 2 for a cell that starts at p. If the cell leaves [0,1] nothing is claimed. -/
theorem cell_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 0 < T →
    (n:ℝ) = T^3 → ∀ h : ℝ, 0 < h → h ≤ 1/2 → 1 ≤ (n:ℝ)*h → ∀ p : ℝ,
    ∃ Q V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Q X ∧ 0 ≤ V X) ∧
      (Integrable Q (iidLaw (densLaw f) n) ∧ (∫ X, Q X ∂iidLaw (densLaw f) n) ≤ C) ∧
      (Integrable (fun X => Q X ^ 4) (iidLaw (densLaw f) n) ∧
        (∫ X, Q X ^ 4 ∂iidLaw (densLaw f) n) ≤ C) ∧
      (Integrable V (iidLaw (densLaw f) n) ∧ (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ p → p+h ≤ 1 → ∀ B, FreePartition B → ∀ A E : ℝ, 1 ≤ A →
        HasEnergyOn (timeCurve f X B T) p (p+h) E → ∀ a, 1/T ≤ a →
        max (upsTime f X B (Ioc p (p+h))) (tubeTime a T f X B (Ioc p (p+h))) ≤
          √((n:ℝ)*h)*((if E ≤ 1 then Q X else C*A*E) + V X/A^2) := by
  obtain ⟨C, hC, H⟩ := window_charge
  refine ⟨C, hC, fun f g hD n T hT hn h hh hh2 hnh p => ?_⟩
  by_cases hp : 0 ≤ p ∧ p+h ≤ 1
  · obtain ⟨Q, V, -, -, h0, hQ, hV, hV', -, -, hb⟩ := H f g hD n T hT hn p h hp.1 hh hp.2 hh2 hnh
    refine ⟨Q, V, h0, by simpa using hQ 1 (by norm_num), hQ 4 (by norm_num), ⟨hV, hV'⟩, ?_⟩
    filter_upwards [hb] with X hX _ _ B hB A E hA hE a ha
    exact max_le (hX B hB A E hA hE).1 ((hX B hB A E hA hE).2 a ha)
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, le_rfl⟩, ?_, ?_, ?_,
      ae_of_all _ fun X h1 h2 => (hp ⟨h1, h2⟩).elim⟩ <;> simp <;> linarith

/-- A function with this rule on neighbouring intervals is at most its sum over equal cells. -/
theorem sum_equal_cells {Z : Set ℝ → ℝ} (h0 : Z ∅ ≤ 0) (hh : 0 ≤ h)
    (hZ : ∀ p q r, p ≤ q → q ≤ r → Z (Ioc p r) ≤ Z (Ioc p q) + Z (Ioc q r)) (t₀ : ℝ) (N : ℕ) :
    Z (Ioc t₀ (t₀+N*h)) ≤ ∑ j ∈ Finset.range N, Z (Ioc (t₀+j*h) (t₀+j*h+h)) := by
  induction N with
  | zero => simpa using h0
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 := hZ t₀ (t₀+N*h) (t₀+N*h+h) (le_add_of_nonneg_right (by positivity)) (by linarith)
    rw [show t₀+((N+1:ℕ):ℝ)*h = t₀+N*h+h by push_cast; ring]
    linarith

/-- The last piece is covered by the last window of full length. -/
theorem floor_cells (hh : 0 < h) (ht : t₀+h ≤ t₁) :
    ∃ N : ℕ, t₀+N*h ≤ t₁ ∧ t₁-h ≤ t₀+N*h := by
  refine ⟨⌊(t₁-t₀)/h⌋₊, ?_, ?_⟩
  · have := Nat.floor_le (show 0 ≤ (t₁-t₀)/h from div_nonneg (by linarith) hh.le)
    rw [le_div_iff₀ hh] at this; linarith
  · have := Nat.lt_floor_add_one ((t₁-t₀)/h)
    rw [div_lt_iff₀ hh] at this; linarith

/-- The remainder of an interval of times. F j is the bad event of the cell with index j, and D
bounds the mean number of bad events. L bounds the energy. Z is any quantity below up-crossings or
tube mass. -/
theorem sum_cells : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ w h t₀ t₁ L D : ℝ, 0 < w → w ≤ 1 → 1 ≤ T*w^4 → h = w^8/T → 0 ≤ t₀ → t₁ ≤ 1 →
    t₀+h ≤ t₁ → 0 ≤ L → 0 ≤ D → ∀ F : ℕ → Set (Fin n → ℝ), (∀ j, MeasurableSet (F j)) →
    (∀ N : ℕ, t₀+N*h ≤ t₁ →
      ∑ j ∈ Finset.range N, (iidLaw (densLaw f) n).real (F j) ≤ D*T) →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ C*(1+L+D)*w*T^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        HasEnergyOn (timeCurve f X B T) t₀ t₁ (L*T) → ∀ a, 1/T ≤ a → ∀ Z : Set ℝ → ℝ,
        (∀ p q r, p ≤ q → q ≤ r → Z (Ioc p r) ≤ Z (Ioc p q) + Z (Ioc q r)) →
        (∀ S, Z S ≤ max (upsTime f X B S) (tubeTime a T f X B S)) →
        (∀ j : ℕ, t₀+j*h+h ≤ t₁ →
          HasEnergyOn (timeCurve f X B T) (t₀+j*h) (t₀+j*h+h) 1 → X ∉ F j →
          Z (Ioc (t₀+j*h) (t₀+j*h+h)) ≤ √((n:ℝ)*h)*w^5) →
        Z (Ioc t₀ t₁) ≤ R X := by
  obtain ⟨C, hC, H⟩ := cell_bounds
  refine ⟨5*C, by linarith, ?_⟩
  intro f g hD n T hT2 hn w h t₀ t₁ L D hw hw1 hTw hh ht0 ht1 ht hL hD0 F hF hFs
  have := hD.prob
  let μ := iidLaw (densLaw f) n
  have hT : 0 < T := by linarith
  have hh0 : 0 < h := by rw [hh]; positivity
  have hwp (k : ℕ) : w^k ≤ 1 := pow_le_one₀ hw.le hw1
  have hh2 : h ≤ 1/2 := by
    rw [hh, div_le_iff₀ hT]; linarith [hwp 8]
  have hnh : (n:ℝ)*h = (T*w^4)^2 := by rw [hn, hh]; field_simp
  have hs : √((n:ℝ)*h) = T*w^4 := by rw [hnh, Real.sqrt_sq (by positivity)]
  have hnh1 : 1 ≤ (n:ℝ)*h := by rw [hnh]; exact one_le_pow₀ hTw
  have hR0 : 0 < T*w^4 := by positivity
  obtain ⟨N, hN1, hN2⟩ := floor_cells hh0 ht
  have hNT : (N:ℝ)*w^8 ≤ T := by
    have h1 : (N:ℝ)*h ≤ 1 := by linarith
    rw [hh, ← mul_div_assoc, div_le_one hT] at h1; exact h1
  choose Q V h0 hQ hQ4 hV hb using H f g hD n T hT hn h hh0 hh2 hnh1
  let φ (j : ℕ) : (Fin n → ℝ) → ℝ := (F j).indicator fun _ => 1
  have hφ0 (j X) : 0 ≤ φ j X := indicator_nonneg (fun _ _ => zero_le_one) X
  have hφi (j) : Integrable (φ j) μ := (integrable_const (1:ℝ)).indicator (hF j)
  have hφm (j) : (∫ X, φ j X ∂μ) = μ.real (F j) := by
    rw [integral_indicator_const _ (hF j), smul_eq_mul, mul_one]
  let q (j : ℕ) := Q (t₀+j*h)
  let v (j : ℕ) := V (t₀+j*h)
  let q' := Q (t₁-h)
  let v' := V (t₁-h)
  let y (j : ℕ) (X : Fin n → ℝ) := w^5 + φ j X/w^2 + w^6*q j X^4 + w^6*v j X
  let R (X : Fin n → ℝ) := T*w^4*(∑ j ∈ Finset.range N, y j X + (q' X + w^6*v' X) +
    2*(C*(1/w^3)*(L*T)))
  have hq4 (j X) : 0 ≤ q j X^4 := pow_nonneg (h0 _ X).1 4
  have hy0 (j X) : 0 ≤ y j X := by
    have := hφ0 j X; have := hq4 j X; have := (h0 (t₀+j*h) X).2
    positivity
  have hyi (j) : Integrable (y j) μ :=
    (((integrable_const _).add ((hφi j).div_const _)).add ((hQ4 _).1.const_mul _)).add
      ((hV _).1.const_mul _)
  have hym (j) : (∫ X, y j X ∂μ) ≤ w^5 + μ.real (F j)/w^2 + 2*(w^6*C) := by
    have i1 : Integrable (fun X => w^5 + φ j X/w^2) μ :=
      (integrable_const _).add ((hφi j).div_const _)
    have i2 : Integrable (fun X => w^6*q j X^4) μ := (hQ4 _).1.const_mul _
    have i3 : Integrable (fun X => w^6*v j X) μ := (hV _).1.const_mul _
    have i12 : Integrable (fun X => w^5 + φ j X/w^2 + w^6*q j X^4) μ := i1.add i2
    have e : (∫ X, y j X ∂μ) =
        w^5 + μ.real (F j)/w^2 + w^6*(∫ X, q j X^4 ∂μ) + w^6*∫ X, v j X ∂μ := by
      change (∫ X, w^5 + φ j X/w^2 + w^6*q j X^4 + w^6*v j X ∂μ) = _
      rw [integral_add i12 i3, integral_add i1 i2,
        integral_add (integrable_const _) ((hφi j).div_const _), integral_div, hφm,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [e]
    have := mul_le_mul_of_nonneg_left (hQ4 (t₀+j*h)).2 (show 0 ≤ w^6 by positivity)
    have := mul_le_mul_of_nonneg_left (hV (t₀+j*h)).2 (show 0 ≤ w^6 by positivity)
    linarith
  have hsi : Integrable (fun X => ∑ j ∈ Finset.range N, y j X) μ :=
    integrable_finsetSum _ fun j _ => hyi j
  have hei : Integrable (fun X => q' X + w^6*v' X) μ := (hQ _).1.add ((hV _).1.const_mul _)
  have hsei : Integrable (fun X => ∑ j ∈ Finset.range N, y j X + (q' X + w^6*v' X)) μ :=
    hsi.add hei
  refine ⟨R, fun X => ?_, ?_, ?_, ?_⟩
  · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) => hy0 j X
    have := (h0 (t₁-h) X).1; have := (h0 (t₁-h) X).2
    positivity
  · exact (hsei.add (integrable_const _)).const_mul _
  · have h1 : (∫ X, R X ∂μ) = T*w^4*(∑ j ∈ Finset.range N, (∫ X, y j X ∂μ) +
        ((∫ X, q' X ∂μ) + w^6*∫ X, v' X ∂μ) + 2*(C*(1/w^3)*(L*T))) := by
      change (∫ X, T*w^4*(_ + _ + _) ∂μ) = _
      rw [integral_const_mul, integral_add hsei (integrable_const _),
        integral_add hsi hei, integral_finsetSum _ fun j _ => hyi j,
        integral_add (hQ _).1 ((hV _).1.const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
    have h2 : ∑ j ∈ Finset.range N, (∫ X, y j X ∂μ) ≤
        N*(w^5 + 2*(w^6*C)) + D*T/w^2 := by
      refine (Finset.sum_le_sum fun j _ => hym j).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have := div_le_div_of_nonneg_right (hFs N hN1) (sq_nonneg w)
      linarith
    have h3 : (∫ X, q' X ∂μ) + w^6*(∫ X, v' X ∂μ) ≤ 2*C := by
      have h4 := mul_le_mul_of_nonneg_left (hV (t₁-h)).2 (show 0 ≤ w^6 by positivity)
      have h5 := mul_le_mul_of_nonneg_right (hwp 6) (show 0 ≤ C by linarith)
      linarith [(hQ (t₁-h)).2]
    -- each of the five terms is at most a multiple of w T²
    have hww : w^2 ≤ w := by nlinarith
    have t1 : T*w^4*(N*w^5) ≤ w*T^2 := by
      calc _ = T*w*(N*w^8) := by ring
        _ ≤ T*w*T := by gcongr
        _ = _ := by ring
    have t2 : T*w^4*(N*(2*(w^6*C))) ≤ 2*C*(w*T^2) := by
      calc _ = 2*C*(T*w^2*(N*w^8)) := by ring
        _ ≤ 2*C*(T*w*T) := by gcongr
        _ = _ := by ring
    have t3 : T*w^4*(D*T/w^2) ≤ D*(w*T^2) := by
      calc _ = D*(w^2*T^2) := by field_simp
        _ ≤ _ := by gcongr
    have t4 : T*w^4*(2*C) ≤ 2*C*(w*T^2) := by
      have h6 : w^4 ≤ w := by
        calc w^4 = w*w^3 := by ring
          _ ≤ w*1 := by gcongr; exact hwp 3
          _ = w := mul_one w
      calc _ = 2*C*(w^4*(T*1)) := by ring
        _ ≤ 2*C*(w*(T*T)) := by gcongr; linarith
        _ = _ := by ring
    have t5 : T*w^4*(2*(C*(1/w^3)*(L*T))) = 2*C*L*(w*T^2) := by field_simp
    have h7 : (∫ X, R X ∂μ) ≤ T*w^4*(N*(w^5 + 2*(w^6*C)) + D*T/w^2 + 2*C +
        2*(C*(1/w^3)*(L*T))) := by
      rw [h1]; gcongr
    have hwT : 0 ≤ w*T^2 := by positivity
    calc _ ≤ _ := h7
      _ = T*w^4*(N*w^5) + T*w^4*(N*(2*(w^6*C))) + T*w^4*(D*T/w^2) + T*w^4*(2*C) +
          T*w^4*(2*(C*(1/w^3)*(L*T))) := by ring
      _ ≤ w*T^2 + 2*C*(w*T^2) + D*(w*T^2) + 2*C*(w*T^2) + 2*C*L*(w*T^2) := by linarith
      _ ≤ 5*C*(1+L+D)*w*T^2 := by
          nlinarith [mul_nonneg hwT (sub_nonneg.mpr hC), mul_nonneg hwT hL,
            mul_nonneg (mul_nonneg hwT hL) (sub_nonneg.mpr hC), mul_nonneg hwT hD0,
            mul_nonneg (mul_nonneg hwT hD0) (sub_nonneg.mpr hC)]
  · filter_upwards [ae_all_iff.mpr fun j : ℕ => hb (t₀+j*h), hb (t₁-h)] with X hX hX'
    intro B hB hE a ha Z hZ hZm hZc
    have hTa : 0 < a := lt_of_lt_of_le (by positivity) ha
    have hu := upsTime_sub f X B
    have htu := tubeTime_sub hD hTa T X B
    have hA : 1 ≤ 1/w^3 := (one_le_div (by positivity)).mpr (hwp 3)
    have hA2 (x : ℝ) : x/(1/w^3)^2 = w^6*x := by field_simp
    rw [hs] at hX hX' hZc
    obtain ⟨e, he1, he2⟩ := energy_cells hh0 (N := N) (hE.mono le_rfl hN1 le_rfl)
    have hlast : Z (Ioc (t₀+N*h) t₁) ≤ T*w^4*((q' X + w^6*v' X) + C*(1/w^3)*(L*T)) := by
      have h1 : Ioc (t₀+N*h) t₁ ⊆ Ioc (t₁-h) (t₁-h+h) := by
        rw [sub_add_cancel]; exact Ioc_subset_Ioc_left hN2
      have hE' : HasEnergyOn (timeCurve f X B T) (t₁-h) (t₁-h+h) (L*T) := by
        rw [sub_add_cancel]; exact hE.mono (by linarith) le_rfl le_rfl
      have h2 := hX' (by linarith) (by linarith) B hB _ _ hA hE' a ha
      rw [hA2] at h2
      refine (hZm _).trans ((max_le_max (hu.mono h1) (htu.mono h1)).trans (h2.trans ?_))
      refine mul_le_mul_of_nonneg_left ?_ hR0.le
      have h3 : 0 ≤ C*(1/w^3)*(L*T) := by positivity
      have h4 : 0 ≤ q' X := (h0 (t₁-h) X).1
      split_ifs
      · linarith
      · linarith
    have hcell (j) (hj : j ∈ Finset.range N) : Z (Ioc (t₀+j*h) (t₀+j*h+h)) ≤
        T*w^4*(y j X + C*(1/w^3)*e j) := by
      have hj := Finset.mem_range.mp hj
      have hj1 : t₀+j*h+h ≤ t₁ := by
        have : ((j:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast hj
        nlinarith
      have hjE := he1 j hj
      have he0 := hjE.nonneg
      have h3 : 0 ≤ C*(1/w^3)*e j := by positivity
      have hq := hq4 j X
      have hv := (h0 (t₀+j*h) X).2
      have hφj := hφ0 j X
      by_cases hc : e j ≤ 1 ∧ X ∉ F j
      · refine (hZc j hj1 (hjE.mono le_rfl le_rfl hc.1) hc.2).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hR0.le
        have : 0 ≤ φ j X/w^2 + w^6*q j X^4 + w^6*v j X := by positivity
        simp only [y]; linarith
      · have h4 := hX j (by positivity) (by linarith) B hB _ _ hA hjE a ha
        rw [hA2] at h4
        refine (hZm _).trans (h4.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ hR0.le
        have h5 : 0 ≤ w^5 := by positivity
        by_cases h6 : e j ≤ 1
        · have h7 : X ∈ F j := by_contra fun h => hc ⟨h6, h⟩
          have h8 : φ j X = 1 := indicator_of_mem h7 _
          have h9 := split_fourth (h0 (t₀+j*h) X).1 (y := 1/w^2) (by positivity)
          have h10 : Q (t₀+j*h) X^4/(1/w^2)^3 = w^6*q j X^4 := by
            simp only [q]; field_simp
          rw [ite_eq_left h6]
          rw [h10] at h9
          simp only [y, h8]
          change _ ≤ w^5 + 1/w^2 + w^6*q j X^4 + w^6*V (t₀+j*h) X + _
          linarith
        · rw [ite_eq_right h6]
          have : 0 ≤ φ j X/w^2 + w^6*q j X^4 := by positivity
          simp only [y]
          change _ ≤ w^5 + φ j X/w^2 + w^6*q j X^4 + w^6*V (t₀+j*h) X + _
          linarith
    have hZ0 : Z ∅ ≤ 0 := by have := hZm ∅; rwa [hu.empty, htu.empty, max_self] at this
    have h1 := hZ t₀ (t₀+N*h) t₁ (le_add_of_nonneg_right (by positivity)) hN1
    have h2 := (sum_equal_cells hZ0 hh0.le hZ t₀ N).trans (Finset.sum_le_sum hcell)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    have h3 : C*(1/w^3)*∑ j ∈ Finset.range N, e j ≤ C*(1/w^3)*(L*T) := by gcongr
    have h4 := mul_le_mul_of_nonneg_left h3 hR0.le
    simp only [R]
    linarith [h1, h2, hlast, h4]

end OracleCount.SharpCount

module

public import SharpCount.SampleCell
public import SharpCount.SampleSum

/-! # The remainder on a whole interval

The unlikely events of the cells are put into the remainder of `sum_cells`. A few cells, with index
in J, may be left out. At the end the interval of positions is translated to an interval of
times. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T a h w l r t₀ t₁ L lo hi c d : ℝ}

/-- The remainder for a family of likely properties, one for each cell outside J. -/
theorem grid_sum : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Good : ℕ → ℝ → Finset ℝ → Prop) (J : Set ℕ) (ε₀ w : ℝ),
    0 < w → w ≤ 1 → (∀ j ∉ J, Likely (Good j) ε₀ (w^8)) →
    ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ h t₀ t₁ L : ℝ, 1 ≤ T*w^4 → 1/(T*w^4) < ε₀ → h = w^8/T → 0 ≤ t₀ → t₁ ≤ 1 →
    t₀+h ≤ t₁ → 0 ≤ L →
    (∀ N : ℕ, t₀+N*h ≤ t₁ → ((J ∩ Set.Iio N).ncard : ℝ) ≤ T) →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ C*(1+L)*w*T^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        HasEnergyOn (timeCurve f X B T) t₀ t₁ (L*T) → ∀ a, 1/T ≤ a → ∀ Z : Set ℝ → ℝ,
        (∀ p q r, p ≤ q → q ≤ r → Z (Ioc p r) ≤ Z (Ioc p q) + Z (Ioc q r)) →
        (∀ S, Z S ≤ max (upsTime f X B S) (tubeTime a T f X B S)) →
        (∀ j : ℕ, j ∉ J → 0 ≤ t₀+j*h → t₀+j*h+h ≤ t₁ →
          HasEnergyOn (timeCurve f X B T) (t₀+j*h) (t₀+j*h+h) 1 →
          Good j (1/√((n:ℝ)*h)) (windowJumps (t₀+j*h) h (times f X)) →
          Z (Ioc (t₀+j*h) (t₀+j*h+h)) ≤ √((n:ℝ)*h)*w^5) →
        Z (Ioc t₀ t₁) ≤ R X := by
  classical
  obtain ⟨C₁, hC₁, hfail⟩ := cell_failure
  obtain ⟨C, hC, hsum⟩ := sum_cells
  refine ⟨C*(2+C₁), by nlinarith, ?_⟩
  intro Good J ε₀ w hw hw1 hG f g hD n T hT2 hn h t₀ t₁ L hTw hε hh ht0 ht1 ht hL hJ
  have := hD.prob
  have hT : 0 < T := by linarith
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh2 : h ≤ 1/2 := by
    rw [hh, div_le_iff₀ hT]; linarith [pow_le_one₀ (n := 8) hw.le hw1]
  have hnh : (n:ℝ)*h = (T*w^4)^2 := by rw [hn, hh]; field_simp
  have hs : √((n:ℝ)*h) = T*w^4 := by rw [hnh, Real.sqrt_sq (by positivity)]
  have hnh1 : 1 ≤ (n:ℝ)*h := by rw [hnh]; exact one_le_pow₀ hTw
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  have hF (j : ℕ) : ∃ F : Set (Fin n → ℝ), MeasurableSet F ∧
      (iidLaw (densLaw f) n).real F ≤ C₁*w^8 + (if j ∈ J then 1 else 0) ∧
      ∀ X ∉ F, j ∉ J ∧ (t₀+j*h+h ≤ t₁ →
        Good j (1/√((n:ℝ)*h)) (windowJumps (t₀+j*h) h (times f X))) := by
    have hν : 0 ≤ C₁*w^8 := by positivity
    by_cases hj : j ∈ J
    · refine ⟨univ, MeasurableSet.univ, ?_, fun X hX => (hX (mem_univ _)).elim⟩
      rw [probReal_univ, ite_eq_left hj]; linarith
    · by_cases hj' : t₀+j*h+h ≤ t₁
      · obtain ⟨F, h1, h2, h3⟩ := hfail (Good j) ε₀ (w^8) (hG j hj) f g hD n (t₀+j*h) h
          hn0 (by positivity) hh0 (by linarith) hh2 hnh1 (by rw [hs]; exact hε)
        exact ⟨F, h1, by rw [ite_eq_right hj, add_zero]; exact h2,
          fun X hX => ⟨hj, fun _ => h3 X hX⟩⟩
      · refine ⟨∅, MeasurableSet.empty, ?_, fun X _ => ⟨hj, fun h => (hj' h).elim⟩⟩
        rw [ite_eq_right hj, measureReal_empty]; linarith
  choose F hFm hFp hFg using hF
  obtain ⟨R, h1, h2, h3, h4⟩ := hsum f g hD n T hT2 hn w h t₀ t₁ L (C₁+1) hw hw1 hTw hh ht0 ht1 ht
    hL (by linarith) F hFm (fun N hN => by
      refine (Finset.sum_le_sum fun j _ => hFp j).trans ?_
      have h5 : (N:ℝ)*w^8 ≤ T := by
        have h6 : (N:ℝ)*h ≤ 1 := by linarith
        rw [hh, ← mul_div_assoc, div_le_one hT] at h6; exact h6
      have h6 : (((Finset.range N).filter (· ∈ J)).card : ℝ) ≤ T := by
        refine le_of_eq_of_le ?_ (hJ N hN)
        rw [← Set.ncard_coe_finset]
        congr 2; ext j; simp [and_comm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_boole]
      nlinarith)
  refine ⟨R, h1, h2, h3.trans ?_, ?_⟩
  · have h5 : 0 ≤ C*w*T^2 := by positivity
    calc C*(1+L+(C₁+1))*w*T^2 = (C*w*T^2)*(2+L+C₁) := by ring
      _ ≤ (C*w*T^2)*((2+C₁)*(1+L)) := by gcongr; nlinarith
      _ = _ := by ring
  · filter_upwards [h4] with X hX B hB hE a ha Z hZ hZm hZc
    refine hX B hB hE a ha Z hZ hZm fun j hj he hXj => ?_
    obtain ⟨h5, h6⟩ := hFg j X hXj
    exact hZc j h5 (by positivity) hj he (h6 hj)

/-! ### Positions and times -/

/-- The energy of the fitted curve is at most its loss divided by the lower bound of f. -/
theorem interval_energy (hD : Dens f g) (s : Spot f lo hi c d) (hB : FreePartition B) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hl : (n:ℝ)*(∫ x in c..d, (histogram X B x - f x)^2) ≤ L*T) :
    HasEnergyOn (timeCurve f X B T) (prim f c) (prim f d) (L/lo*T) := by
  have h1 := s.curve_energy (X := X) hD hT hn hB le_rfl s.lt.le le_rfl
  have h2 : (n:ℝ)*(∫ z in c..d, (histogram X B z - f z)^2)/lo ≤ L/lo*T := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hl s.pos.le
  refine ((h1.shrink hT).mono le_rfl le_rfl h2).congr_on fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc s.lt.le (prim_cont hD.cont).continuousOn ht
  have h4 := place_eq (X := X) hD hB (Icc_subset_Icc s.left s.right hx) (s.fpos hx)
  change _ = curve f X B T c d (T*prim f x)/√T
  rw [s.curve_eq hD hT hx, timeCurve, h4]

/-- No observation hits a given point. -/
theorem ae_ne (hD : Dens f g) (n : ℕ) (c : ℝ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, X i ≠ c := by
  have := hD.prob
  have h1 : ∀ᵐ x ∂densLaw f, x ≠ c :=
    ((withDensity_absolutelyContinuous _ _).trans
      Measure.restrict_le_self.absolutelyContinuous).ae_le 
      (compl_mem_ae_iff.mpr (measure_singleton c))
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h1

/-- Positions in an interval are times in an interval. -/
theorem prim_mem_Ioc (hD : Dens f g) (hl : 0 < f l) (hr : 0 < f r) (x : ℝ) :
    prim f x ∈ Ioc (prim f l) (prim f r) ↔ x ∈ Ioc l r := by
  rw [mem_Ioc, mem_Ioc, hD.lt_iff' hl, ← not_lt, hD.lt_iff' hr, not_lt]

/-- Few cells contain one of finitely many given times. -/
theorem cells_hit (E : Finset ℝ) (hh : 0 < h) (t₀ : ℝ) :
    {j : ℕ | ∃ e ∈ E, e ∈ Ioc (t₀+j*h) (t₀+j*h+h)}.Finite ∧
    {j : ℕ | ∃ e ∈ E, e ∈ Ioc (t₀+j*h) (t₀+j*h+h)}.ncard ≤ E.card := by
  classical
  let J := {j : ℕ | ∃ e ∈ E, e ∈ Ioc (t₀+j*h) (t₀+j*h+h)}
  let φ (j : ℕ) : ℝ := if hj : j ∈ J then hj.choose else 0
  have h1 (j) (hj : j ∈ J) : φ j ∈ E ∧ φ j ∈ Ioc (t₀+j*h) (t₀+j*h+h) := by
    simp only [φ, dite_eq_left hj]; exact hj.choose_spec
  have h2 : InjOn φ J := by
    have key {i j : ℕ} (hi : i ∈ J) (hj : j ∈ J) (e : φ i = φ j) : i ≤ j := by
      by_contra hlt
      have h3 : ((j:ℕ):ℝ) + 1 ≤ i := by exact_mod_cast not_le.mp hlt
      have h4 := (h1 i hi).2.1
      have h5 := (h1 j hj).2.2
      rw [e] at h4
      nlinarith
    exact fun i hi j hj e => le_antisymm (key hi hj e) (key hj hi e.symm)
  have h3 : MapsTo φ J E := fun j hj => (h1 j hj).1
  refine ⟨Set.Finite.of_injOn h3 h2 E.finite_toSet, ?_⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn φ h3 h2 E.finite_toSet

/-- The scale T exceeds any bound. -/
theorem large_root (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ (n:ℝ)^(1/3:ℝ) :=
  ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop M

theorem root_cube (n : ℕ) : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

theorem root_sq (n : ℕ) : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

/-- The remainder on an interval of positions where f is at least lo. The cells have length w⁸ in
time TF, and w depends on Λ, δ and lo only. -/
theorem spot_sum {Λ δ lo : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hlo : 0 < lo) : ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧
    ∀ (f g : ℝ → ℝ) (hi c d ε₀ : ℝ), Dens f g → Spot f lo hi c d → 0 < ε₀ → ∃ T₀ : ℝ, 2 ≤ T₀ ∧
    ∀ (n : ℕ) (T : ℝ), T₀ ≤ T → T = (n:ℝ)^(1/3:ℝ) →
    ∀ (Good : ℕ → ℝ → Finset ℝ → Prop) (J : Set ℕ), (∀ j ∉ J, Likely (Good j) ε₀ (w^8)) →
    (∀ N : ℕ, prim f c+N*(w^8/T) ≤ prim f d → ((J ∩ Set.Iio N).ncard : ℝ) ≤ T) →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, Reg f X ∧ (∀ i, 0 < f (X i)) ∧ ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in c..d, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ a, 1/T ≤ a → ∀ Z : Set ℝ → ℝ,
        (∀ p q r, p ≤ q → q ≤ r → Z (Ioc p r) ≤ Z (Ioc p q) + Z (Ioc q r)) →
        (∀ S, Z S ≤ max (upsTime f X B S) (tubeTime a T f X B S)) →
        (∀ (j : ℕ) (p h : ℝ), j ∉ J → h = w^8/T → p = prim f c+j*h → 0 < h → 0 ≤ p → p+h ≤ 1 →
          1 ≤ (n:ℝ)*h → √(T*h) = w^4 → HasEnergyOn (timeCurve f X B T) p (p+h) 1 →
          Good j (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) →
          Z (Ioc p (p+h)) ≤ √((n:ℝ)*h)*w^5) →
        Z (Ioc (prim f c) (prim f d)) ≤ R X := by
  obtain ⟨C, hC, H⟩ := grid_sum
  have hL : 0 ≤ Λ/lo := by positivity
  have hK : 0 < C*(1+Λ/lo) := by positivity
  refine ⟨min 1 (δ/(C*(1+Λ/lo))), by positivity, min_le_left _ _, ?_⟩
  have hwδ : C*(1+Λ/lo)*min 1 (δ/(C*(1+Λ/lo))) ≤ δ := by
    rw [← le_div_iff₀' hK]; exact min_le_right _ _
  have hw : 0 < min 1 (δ/(C*(1+Λ/lo))) := by positivity
  have hw1 : min 1 (δ/(C*(1+Λ/lo))) ≤ 1 := min_le_left _ _
  generalize min 1 (δ/(C*(1+Λ/lo))) = w at hwδ hw hw1 ⊢
  intro f g hi c d ε₀ hD s hε₀
  have ht : 0 < prim f d - prim f c := sub_pos.mpr (hD.prim_lt s.lt
    (.inl (s.fpos (left_mem_Icc.mpr s.lt.le))))
  refine ⟨max 2 (max (1/w^4) (max (2/(ε₀*w^4)) (w^8/(prim f d-prim f c)))), le_max_left _ _, ?_⟩
  intro n T hTm hTn Good J hG hJ
  simp only [max_le_iff] at hTm
  obtain ⟨m1, m2, m3, m4⟩ := hTm
  have hT : 0 < T := by linarith
  have hn : (n:ℝ) = T^3 := by rw [hTn]; exact root_cube n
  rw [div_le_iff₀ (by positivity)] at m2 m4
  have h1 : 1/(T*w^4) < ε₀ := by
    rw [div_le_iff₀ (by positivity)] at m3
    rw [div_lt_iff₀ (by positivity)]; linarith [show T*(ε₀*w^4) = ε₀*(T*w^4) by ring]
  have h2 : w^8/T ≤ prim f d - prim f c := by rw [div_le_iff₀' hT]; exact m4
  have h01 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : prim f x ∈ Icc (0:ℝ) 1 := by
    rw [← hD.image]; exact mem_image_of_mem _ hx
  have hc := h01 ⟨s.left, s.lt.le.trans s.right⟩
  have hd := h01 ⟨s.left.trans s.lt.le, s.right⟩
  obtain ⟨R, r1, r2, r3, r4⟩ := H Good J ε₀ w hw hw1 hG f g hD n T m1 hn (w^8/T) (prim f c)
    (prim f d) (Λ/lo) m2 h1 rfl hc.1 hd.2 (by linarith) hL hJ
  refine ⟨R, r1, r2, r3.trans ?_, ?_⟩
  · rw [root_sq, ← hTn]; exact mul_le_mul_of_nonneg_right hwδ (sq_nonneg T)
  · filter_upwards [r4, hD.reg n, hD.positive n] with X hX hr hpos
    refine ⟨hr, hpos, fun B hB hl a ha Z hZ hZm hZc => ?_⟩
    rw [← hTn] at hl
    refine hX B hB (interval_energy hD s hB hT hn hl) a ha Z hZ hZm fun j hj h0 h1 he hg => ?_
    have hh : 0 < w^8/T := by positivity
    refine hZc j _ _ hj rfl rfl hh h0 (h1.trans hd.2) ?_ ?_ he hg
    · rw [show (n:ℝ)*(w^8/T) = (T*w^4)^2 by rw [hn]; field_simp]; exact one_le_pow₀ m2
    · rw [show T*(w^8/T) = (w^4)^2 by field_simp, Real.sqrt_sq (by positivity)]

end OracleCount.SharpCount

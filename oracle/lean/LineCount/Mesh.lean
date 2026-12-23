module

public import LineCount.Modulus
import Mathlib.Tactic

/-! # A comparison partition for monotone densities

Let φ be monotone on [0,1] with values in [1/2,2]. The mesh has at most 5m points, and between two
neighbours the length and the change of φ are at most 1/m. Between any two points of distance at
least k^{-2/3} the mesh gives a histogram with k times the loss of order k^{1/3}. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {φ γ : ℝ → ℝ} {k : ℕ} {Y : Fin k → ℝ}

/-- Monotone on [0,1] with values in [1/2,2]. -/
structure Flat (φ : ℝ → ℝ) : Prop where
  mono : MonotoneOn φ (Icc 0 1) ∨ AntitoneOn φ (Icc 0 1)
  bounds : ∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ φ x ∧ φ x ≤ 2

theorem exists_mesh (hc : Continuous φ) (h : Flat φ) {m : ℕ} (hm : 0 < m) :
    ∃ M : Finset ℝ, (∀ x ∈ M, x ∈ Icc (0:ℝ) 1) ∧ M.card ≤ 5*m ∧
      ∀ x y, 0 ≤ x → x < y → y ≤ 1 → (∀ p ∈ M, p ≤ x ∨ y ≤ p) →
        ∀ z ∈ Icc x y, |φ x - φ z| ≤ 1/m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let ψ (x : ℝ) : ℝ := x + |φ x - φ 0|
  have hψc : Continuous ψ := by fun_prop
  have hψ {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      ψ y - ψ x = y - x + |φ x - φ y| := by
    have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have mx : x ∈ Icc (0:ℝ) 1 := ⟨hx, hxy.trans hy⟩
    have my : y ∈ Icc (0:ℝ) 1 := ⟨hx.trans hxy, hy⟩
    simp only [ψ]
    rcases h.mono with h | h
    · have h1 := h m0 mx hx
      have h2 := h mx my hxy
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    · have h1 := h m0 mx hx
      have h2 := h mx my hxy
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
  have hinj {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : ψ x = ψ y) : x = y := by
    rcases le_total x y with h1 | h1
    · have := hψ hx.1 h1 hy.2; linarith [abs_nonneg (φ x - φ y)]
    · have := hψ hy.1 h1 hx.2; linarith [abs_nonneg (φ y - φ x)]
  let G (j : ℕ) : ℝ := if h : ∃ p ∈ Icc (0:ℝ) 1, ψ p = j/m then h.choose else 0
  refine ⟨(Finset.range (3*m)).image G, fun x hx => ?_, ?_, fun x y hx hxy hy hM z hz => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [G]
    split_ifs with h
    · exact h.choose_spec.1
    · exact ⟨le_rfl, zero_le_one⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_range]; omega
  · have hz1 : |φ x - φ z| ≤ ψ y - ψ x := by
      have h1 := hψ hx hz.1 (hz.2.trans hy)
      have h2 := hψ (hx.trans hz.1) hz.2 hy
      linarith [hz.1, hz.2, abs_nonneg (φ z - φ y)]
    refine hz1.trans ?_
    by_contra! hbig
    have hx0 : 0 ≤ ψ x := add_nonneg hx (abs_nonneg _)
    set j := ⌊m*ψ x⌋₊+1
    have j1 : ψ x < j/m := by
      rw [lt_div_iff₀ hm', mul_comm]; simp only [j]; push_cast
      exact Nat.lt_floor_add_one _
    have j2 : j/m < ψ y := by
      have h1 := Nat.floor_le (show 0 ≤ m*ψ x by positivity)
      have h2 : (j:ℝ)/m ≤ ψ x + 1/m := by
        rw [div_le_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne']
        simp only [j]; push_cast; linarith
      linarith
    obtain ⟨p, hp, hpj⟩ := intermediate_value_Icc hxy.le hψc.continuousOn ⟨j1.le, j2.le⟩
    have hp01 : p ∈ Icc (0:ℝ) 1 := ⟨hx.trans hp.1, hp.2.trans hy⟩
    have hG : G j = p := by
      have hex : ∃ p ∈ Icc (0:ℝ) 1, ψ p = j/m := ⟨p, hp01, hpj⟩
      simp only [G, hex, dite_true]
      exact hinj hex.choose_spec.1 hp01 (hex.choose_spec.2.trans hpj.symm)
    have hj3 : j < 3*m := by
      have h1 : ψ y ≤ 1 + 3/2 := by
        refine add_le_add hy ?_
        have b1 := h.bounds y ⟨hx.trans hxy.le, hy⟩
        have b2 := h.bounds 0 ⟨le_rfl, zero_le_one⟩
        rw [abs_le]; constructor <;> linarith
      have h2 : (j:ℝ)/m < 3 := by linarith
      rw [div_lt_iff₀ hm'] at h2
      exact_mod_cast h2
    have hmem : p ∈ (Finset.range (3*m)).image G :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj3, hG⟩
    rcases hM p hmem with h1 | h1
    · have : p = x := le_antisymm h1 hp.1
      rw [this] at hpj; linarith
    · have : p = y := le_antisymm hp.2 h1
      rw [this] at hpj; linarith

theorem consec_card (E : Finset ℝ) : (consec E).card ≤ E.card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun e he => (mem_consec.mp he).1)
    fun e he d hd hed => ?_
  obtain ⟨-, h2, h3, h4⟩ := mem_consec.mp he
  obtain ⟨-, g2, g3, g4⟩ := mem_consec.mp hd
  refine Prod.ext hed (le_antisymm ?_ ?_)
  · rcases h4 _ g2 with h | h
    · linarith
    · exact h
  · rcases g4 _ h2 with h | h
    · linarith
    · exact h

/-- Sum of a nonnegative term over the bins with a given property that holds for one bin only. -/
theorem sum_filter_le {D : Bins} {p : ℝ × ℝ → Prop} {F : ℝ × ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hp : ∀ e ∈ D, ∀ d ∈ D, p e → p d → e = d) (hF : ∀ e ∈ D, p e → F e ≤ z) :
    ∑ e ∈ D.filter p, F e ≤ z := by
  rcases (D.filter p).eq_empty_or_nonempty with h | ⟨e, he⟩
  · rw [h]; simpa
  · have h1 : D.filter p = {e} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun d hd => by
      obtain ⟨d1, d2⟩ := Finset.mem_filter.mp hd
      obtain ⟨e1, e2⟩ := Finset.mem_filter.mp he
      exact hp d d1 e e1 d2 e2⟩
    rw [h1, Finset.sum_singleton]
    exact hF e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2

/-- **The comparison patch** between a and b. -/
theorem mesh_patch (hD : Dens φ γ) (h : Flat φ) {m : ℕ} {M : Finset ℝ}
    (hM : ∀ x y, 0 ≤ x → x < y → y ≤ 1 →
      (∀ p ∈ M, p ≤ x ∨ y ≤ p) → ∀ z ∈ Icc x y, |φ x - φ z| ≤ 1/m) {s Z : ℝ} (hs : 0 < s)
    (hZ0 : 0 ≤ Z) (hZ : ∀ l r, 0 ≤ l → r ≤ 1 → s ≤ r-l → k*massErr φ Y l r^2 ≤ Z*(r-l))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : 2*s ≤ b-a) :
    ∃ D, Patch (fun _ => True) a b D ∧ k*lossOf φ Y D ≤
      ∑ e ∈ consec M, k*massErr φ Y e.1 e.2^2/(e.2-e.1) + 2*Z + k*(8*s+1/m^2) := by
  let E := insert a (insert b (M.filter fun p => a+s ≤ p ∧ p ≤ b-s))
  have hE {x : ℝ} : x ∈ E ↔ x = a ∨ x = b ∨ x ∈ M ∧ a+s ≤ x ∧ x ≤ b-s := by
    simp [E, Finset.mem_filter]
  have hEI (x) (hx : x ∈ E) : a ≤ x ∧ x ≤ b := by
    rcases hE.mp hx with rfl | rfl | ⟨-, h1, h2⟩
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
  have hP := consec_patch (hE.mpr (.inl rfl)) (hE.mpr (.inr (.inl rfl))) hEI
  set D := consec E
  refine ⟨D, hP, ?_⟩
  -- the bias
  let G (x : ℝ) : ℝ := 1/m^2 + ((Iio (a+s)).indicator (fun _ => 4) x +
    (Ioi (b-s)).indicator (fun _ => 4) x)
  have hi1 (c d : ℝ) : IntervalIntegrable ((Iio (a+s)).indicator fun _ => (4:ℝ)) volume c d :=
    ⟨(integrable_const 4).indicator measurableSet_Iio,
      (integrable_const 4).indicator measurableSet_Iio⟩
  have hi2 (c d : ℝ) : IntervalIntegrable ((Ioi (b-s)).indicator fun _ => (4:ℝ)) volume c d :=
    ⟨(integrable_const 4).indicator measurableSet_Ioi,
      (integrable_const 4).indicator measurableSet_Ioi⟩
  have hGi (c d : ℝ) : IntervalIntegrable G volume c d :=
    intervalIntegrable_const.add ((hi1 c d).add (hi2 c d))
  have hG0 (x : ℝ) : 0 ≤ (Iio (a+s)).indicator (fun _ => (4:ℝ)) x ∧
      0 ≤ (Ioi (b-s)).indicator (fun _ => (4:ℝ)) x :=
    ⟨indicator_nonneg (fun _ _ => by norm_num) _, indicator_nonneg (fun _ _ => by norm_num) _⟩
  have hbias (e) (he : e ∈ D) : bias φ e.1 e.2 ≤ ∫ x in e.1..e.2, G x := by
    obtain ⟨p1, p2, p3⟩ := hP.proper e he
    obtain ⟨-, -, -, hcon⟩ := mem_consec.mp he
    let x₀ := max e.1 (a+s)
    let y₀ := min e.2 (b-s)
    have hx1 : x₀ ≤ 1 := max_le (by linarith) (by linarith)
    have hx0 : 0 ≤ x₀ := (ha.trans p1).trans (le_max_left _ _)
    refine (bias_le hD.cont p2.le (φ x₀)).trans (intervalIntegral.integral_mono_on p2.le
      (((continuous_const.sub hD.cont).pow 2).intervalIntegrable _ _) (hGi _ _) fun x hx => ?_)
    have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨ha.trans (p1.trans hx.1), hx.2.trans (p3.trans hb)⟩
    have hbd : (φ x₀ - φ x)^2 ≤ 4 := by
      have b1 := h.bounds x hx01
      have b2 := h.bounds x₀ ⟨hx0, hx1⟩
      nlinarith
    have hG := hG0 x
    have hm2 : 0 ≤ 1/(m:ℝ)^2 := by positivity
    simp only [G]
    rcases lt_or_ge x (a+s) with h1 | h1
    · rw [indicator_of_mem (show x ∈ Iio (a+s) from h1)]; linarith
    rcases lt_or_ge (b-s) x with h2 | h2
    · rw [indicator_of_mem (show x ∈ Ioi (b-s) from h2)]; linarith
    have h3 : x₀ ≤ x := max_le hx.1 h1
    have h4 : x ≤ y₀ := le_min hx.2 h2
    have h5 : |φ x₀ - φ x| ≤ 1/m := by
      rcases h3.eq_or_lt with h5 | h5
      · rw [← h5, sub_self, abs_zero]; positivity
      · refine hM x₀ y₀ hx0 (h5.trans_le h4) ((min_le_left _ _).trans (p3.trans hb))
          (fun p hp => ?_) x ⟨h3, h4⟩
        by_cases h6 : a+s ≤ p ∧ p ≤ b-s
        · exact (hcon p (hE.mpr (.inr (.inr ⟨hp, h6⟩)))).imp
            (fun h => h.trans (le_max_left _ _)) fun h => (min_le_left _ _).trans h
        · rcases not_and_or.mp h6 with h7 | h7
          · exact .inl ((not_le.mp h7).le.trans (le_max_right _ _))
          · exact .inr ((min_le_right _ _).trans (not_le.mp h7).le)
    have h6 : (φ x₀ - φ x)^2 ≤ 1/m^2 := by
      rw [← sq_abs, one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    linarith
  have hB : ∑ e ∈ D, bias φ e.1 e.2 ≤ 8*s + 1/m^2 := by
    refine (Finset.sum_le_sum hbias).trans ?_
    rw [hP.sum_integral (by linarith) (hGi a b)]
    simp only [G]
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hi1 a b).add (hi2 a b)),
      intervalIntegral.integral_add (hi1 a b) (hi2 a b), intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Iio,
      setIntegral_indicator measurableSet_Ioi, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul]
    have v1 : volume.real (Ioc a b ∩ Iio (a+s)) ≤ s := by
      refine (measureReal_mono (show Ioc a b ∩ Iio (a+s) ⊆ Ioc a (a+s) from
        fun x hx => ⟨hx.1.1, le_of_lt hx.2⟩)
        measure_Ioc_lt_top.ne).trans ?_
      rw [Real.volume_real_Ioc_of_le (by linarith)]; linarith
    have v2 : volume.real (Ioc a b ∩ Ioi (b-s)) ≤ s := by
      refine (measureReal_mono (show Ioc a b ∩ Ioi (b-s) ⊆ Ioc (b-s) b from
        fun x hx => ⟨hx.2, hx.1.2⟩)
        measure_Ioc_lt_top.ne).trans ?_
      rw [Real.volume_real_Ioc_of_le (by linarith)]; linarith
    have v3 : (b-a)*(1/(m:ℝ)^2) ≤ 1/m^2 := mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  -- the count errors
  let F (e : ℝ × ℝ) : ℝ := k*massErr φ Y e.1 e.2^2/(e.2-e.1)
  have hF0 (e : ℝ × ℝ) (he : e.1 < e.2) : 0 ≤ F e := by
    have := sub_pos.mpr he; simp only [F]; positivity
  have hF (e) (he : e ∈ D) (hl : s ≤ e.2-e.1) : F e ≤ Z := by
    obtain ⟨p1, p2, p3⟩ := hP.proper e he
    simp only [F]
    rw [div_le_iff₀ (sub_pos.mpr p2)]
    exact hZ _ _ (ha.trans p1) (p3.trans hb) hl
  have hsub : D ⊆ consec M ∪ (D.filter (fun e => e.1 = a) ∪ D.filter fun e => e.2 = b) := by
    intro e he
    by_cases h1 : e.1 = a
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩))
    by_cases h2 : e.2 = b
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h2⟩))
    obtain ⟨q1, q2, q3, q4⟩ := mem_consec.mp he
    obtain ⟨p1, p2, p3⟩ := hP.proper e he
    refine Finset.mem_union_left _ (mem_consec.mpr ?_)
    have r1 : e.1 ∈ M ∧ a+s ≤ e.1 ∧ e.1 ≤ b-s := by
      rcases hE.mp q1 with h | h | h
      · exact (h1 h).elim
      · linarith
      · exact h
    have r2 : e.2 ∈ M ∧ a+s ≤ e.2 ∧ e.2 ≤ b-s := by
      rcases hE.mp q2 with h | h | h
      · linarith
      · exact (h2 h).elim
      · exact h
    refine ⟨r1.1, r2.1, q3, fun x hx => ?_⟩
    by_cases h6 : a+s ≤ x ∧ x ≤ b-s
    · exact q4 x (hE.mpr (.inr (.inr ⟨hx, h6⟩)))
    · rcases not_and_or.mp h6 with h7 | h7
      · exact .inl ((not_le.mp h7).le.trans r1.2.1)
      · exact .inr (r2.2.2.trans (not_le.mp h7).le)
  have hU0 (e) (he : e ∈ consec M ∪ (D.filter (fun e => e.1 = a) ∪ D.filter fun e => e.2 = b)) :
      0 ≤ F e := by
    refine hF0 e ?_
    rcases Finset.mem_union.mp he with h1 | h1
    · exact (mem_consec.mp h1).2.2.1
    · rcases Finset.mem_union.mp h1 with h1 | h1
      · exact (hP.proper e (Finset.mem_filter.mp h1).1).2.1
      · exact (hP.proper e (Finset.mem_filter.mp h1).1).2.1
  have hN : ∑ e ∈ D, F e ≤ ∑ e ∈ consec M, F e + 2*Z := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ => hU0 e he).trans ?_
    have un (A B : Bins) (h : ∀ e ∈ A ∪ B, 0 ≤ F e) : ∑ e ∈ A ∪ B, F e ≤
        ∑ e ∈ A, F e + ∑ e ∈ B, F e := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun e he =>
        h e (Finset.mem_union_left _ (Finset.mem_inter.mp he).1))
    have g1 : ∑ e ∈ D.filter (fun e => e.1 = a), F e ≤ Z := by
      refine sum_filter_le hZ0 (fun e he d hd h1 h2 => ?_) fun e he h1 => hF e he ?_
      · have := (hP.proper e he).2.1
        have := (hP.proper d hd).2.1
        rcases hP.sep e he d hd with h3 | h3 | h3
        · exact h3
        · linarith
        · linarith
      · rcases hE.mp (mem_consec.mp he).2.1 with h2 | h2 | h2
        · linarith [(hP.proper e he).2.1]
        · linarith
        · linarith [h2.2.1]
    have g2 : ∑ e ∈ D.filter (fun e => e.2 = b), F e ≤ Z := by
      refine sum_filter_le hZ0 (fun e he d hd h1 h2 => ?_) fun e he h1 => hF e he ?_
      · have := (hP.proper e he).2.1
        have := (hP.proper d hd).2.1
        rcases hP.sep e he d hd with h3 | h3 | h3
        · exact h3
        · linarith
        · linarith
      · rcases hE.mp (mem_consec.mp he).1 with h2 | h2 | h2
        · linarith
        · linarith [(hP.proper e he).2.1]
        · linarith [h2.2.2]
    have g3 := un _ _ hU0
    have g4 := un _ _ fun e he => hU0 e (Finset.mem_union_right _ he)
    linarith
  have hloss : k*lossOf φ Y D = k*(∑ e ∈ D, bias φ e.1 e.2) + ∑ e ∈ D, F e := by
    unfold lossOf
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [binLossOf_bias hD.cont Y (hP.proper e he).2.1]
    simp only [F]; ring
  rw [hloss]
  have := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  linarith

/-- **Comparison and short intervals, in mean.** -/
theorem flat_unit : ∃ C : ℝ, 0 < C ∧ ∀ (φ γ : ℝ → ℝ), Dens φ γ → Flat φ →
    ∀ k : ℕ, 2 ≤ cube k → ∃ W : (Fin k → ℝ) → ℝ, (∀ᵐ Y ∂iidLaw (densLaw φ) k, 0 ≤ W Y) ∧
      Integrable W (iidLaw (densLaw φ) k) ∧ (∫ Y, W Y ∂iidLaw (densLaw φ) k) ≤ C*cube k ∧
      ∀ᵐ Y ∂iidLaw (densLaw φ) k,
        (∀ a b, 0 ≤ a → b ≤ 1 → 1/cube k^2 ≤ b-a →
          ∃ D, Patch (fun _ => True) a b D ∧ k*lossOf φ Y D ≤ W Y) ∧
        ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ 1/cube k^2 → k*sampleMass Y l r ≤ W Y := by
  obtain ⟨C, hC, hmod⟩ := modulus
  refine ⟨20+3*C+8, by positivity, fun φ γ hD h k hk => ?_⟩
  have := hD.prob
  have hφ2 := fun x hx => (h.bounds x hx).2
  obtain ⟨Z, z0, zi, ze, hZ⟩ := hmod φ γ hD hφ2 k hk
  set T := cube k
  have hT : 0 < T := by linarith
  have hkT : (k:ℝ) = T^3 := (cube_pow k).symm
  have hk0' : (0:ℝ) < k := by rw [hkT]; positivity
  have hk0 : 0 < k := by exact_mod_cast hk0'
  set m := ⌈T⌉₊
  have hm1 : T ≤ m := Nat.le_ceil T
  have hm2 : (m:ℝ) ≤ 2*T := by have := Nat.ceil_lt_add_one hT.le; linarith
  have hm0 : 0 < m := Nat.ceil_pos.mpr hT
  obtain ⟨M, hMI, hMc, hM⟩ := exists_mesh hD.cont h hm0
  have hcell (e) (he : e ∈ consec M) : 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 := by
    obtain ⟨h1, h2, h3, -⟩ := mem_consec.mp he
    exact ⟨(hMI _ h1).1, h3, (hMI _ h2).2⟩
  let N (Y : Fin k → ℝ) : ℝ := ∑ e ∈ consec M, k*massErr φ Y e.1 e.2^2/(e.2-e.1)
  have hvar (e) (he : e ∈ consec M) := hD.mass_var hk0 (hcell e he).1 (hcell e he).2.1.le
    (hcell e he).2.2
  have hNi : Integrable N (iidLaw (densLaw φ) k) :=
    integrable_finsetSum _ fun e he => ((hvar e he).1.const_mul _).div_const _
  have hNe : (∫ Y, N Y ∂iidLaw (densLaw φ) k) ≤ 20*T := by
    simp only [N]
    rw [integral_finsetSum _ fun e he => ((hvar e he).1.const_mul _).div_const _]
    refine (Finset.sum_le_sum (g := fun _ => (2:ℝ)) fun e he => ?_).trans ?_
    · obtain ⟨p1, p2, p3⟩ := hcell e he
      have hp := sub_pos.mpr p2
      rw [integral_div, integral_const_mul, div_le_iff₀ hp]
      have h1 := mul_le_mul_of_nonneg_left (hvar e he).2 hk0'.le
      rw [mul_div_cancel₀ _ hk0'.ne'] at h1
      exact h1.trans (prim_two hD hφ2 p1 p2.le p3)
    · rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : ((consec M).card:ℝ) ≤ 5*m := by exact_mod_cast (consec_card M).trans hMc
      linarith
  have hN0 (Y) : 0 ≤ N Y := Finset.sum_nonneg fun e he => by
    have := sub_pos.mpr (hcell e he).2.1; positivity
  refine ⟨fun Y => N Y + (3*Z Y + 8*T), ?_, hNi.add ((zi.const_mul 3).add (integrable_const _)),
    ?_, ?_⟩
  · filter_upwards [z0] with Y hY
    have := hN0 Y; positivity
  · have e1 := integral_add (f := N) (g := fun Y => 3*Z Y + 8*T) hNi
      ((zi.const_mul 3).add (integrable_const _))
    rw [e1, integral_add (zi.const_mul 3) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    linarith
  · filter_upwards [hZ, z0] with Y hY hY0
    have hY' := hN0 Y
    refine ⟨fun a b ha hb hab => ?_, fun l r hl hlr hr hd => ?_⟩
    · obtain ⟨D, d1, d2⟩ := mesh_patch hD h hM (show 0 < 1/(2*T^2) by positivity) hY0 hY
        ha hb (le_trans (le_of_eq (by field_simp)) hab)
      refine ⟨D, d1, d2.trans ?_⟩
      have h1 : k*(8*(1/(2*T^2))+1/(m:ℝ)^2) ≤ 5*T := by
        have h2 : 1/(m:ℝ)^2 ≤ 1/T^2 := by gcongr
        calc _ ≤ k*(8*(1/(2*T^2))+1/T^2) := by gcongr
          _ = 5*T := by rw [hkT]; field_simp; norm_num
      change N Y + _ + _ ≤ _
      linarith
    · set s := 1/T^2 with hs
      have hs0 : 0 < s := by positivity
      have hs1 : s ≤ 1 := by
        rw [hs, div_le_one (by positivity)]; nlinarith
      set l' := min l (1-s)
      have h1 : 0 ≤ l' := le_min hl (by linarith)
      have h2 : r ≤ l'+s := by
        rcases min_choice l (1-s) with h3 | h3
        · have : l' = l := h3
          linarith
        · have : l' = 1-s := h3
          linarith
      have h3 : l'+s ≤ 1 := by have := min_le_right l (1-s); linarith
      have h4 : sampleMass Y l r ≤ sampleMass Y l' (l'+s) := by
        rw [sampleMass_card, sampleMass_card]
        have : l' ≤ l := min_le_left _ _
        gcongr
      have h5 := hY l' (l'+s) h1 h3 (by
        rw [add_sub_cancel_left, hs]; gcongr; nlinarith)
      rw [add_sub_cancel_left] at h5
      have h6 := prim_two hD hφ2 h1 (by linarith : l' ≤ l'+s) h3
      have h7 : sampleMass Y l' (l'+s) = massErr φ Y l' (l'+s) + (prim φ (l'+s) - prim φ l') := by
        rw [massErr]; ring
      set x := massErr φ Y l' (l'+s)
      have h8 : k*x ≤ T + Z Y := by
        have h9 : (k*x)^2 ≤ T*Z Y := by
          calc (k*x)^2 = k*(k*x^2) := by ring
            _ ≤ k*(Z Y*s) := by gcongr
            _ = _ := by rw [hkT, hs]; field_simp
        nlinarith [sq_nonneg (T - Z Y), sq_nonneg (k*x - T - Z Y)]
      have h9 : k*(2*(l'+s-l')) = 2*T := by rw [hkT, hs]; field_simp; ring
      calc k*sampleMass Y l r ≤ k*(x + (prim φ (l'+s) - prim φ l')) := by
            rw [← h7]; gcongr
        _ ≤ k*x + k*(2*(l'+s-l')) := by rw [mul_add]; gcongr
        _ ≤ N Y + (3*Z Y + 8*T) := by linarith

end OracleCount.LineCount

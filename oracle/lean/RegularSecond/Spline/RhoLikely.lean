module

public import RegularSecond.Spline.RhoTail
public import RegularSecond.Spline.Order
public import RegularSecond.Select.Likely
public import RegularSecond.Noise.Transfer

/-! # $\rho_m=O(n^{-5/6-1/100})$ on the whole menu -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v : ℝ → ℝ} {C F c : ℝ}

/-- The number of cells. -/
def cells (c : ℝ) (n : ℕ) : ℕ := ⌈c * (n:ℝ) ^ (1/4 : ℝ)⌉₊

/-- Deterministic numbers of knot intervals. The same estimates apply
at the usual resolution and on slightly coarser spline spaces. -/
structure Resolution where
  count : ℕ → ℕ
  lo : ℝ
  hi : ℝ
  p : ℝ
  lower : 49/200 ≤ p
  upper : p ≤ 1/4
  bounds : ∀ᶠ n : ℕ in atTop, 0 < count n ∧ Ord n (count n : ℝ) hi (1/4) ∧
    Ord n (count n : ℝ)⁻¹ lo⁻¹ (-p)

def standard {c : ℝ} (hc : 0 < c) : Resolution :=
  ⟨cells c,c,c+1,1/4,by norm_num,le_rfl,cells_ord hc⟩

/-- The paper's assumption on the spacing, stated as bounds on the count. -/
def Spacing (J : ℕ → ℕ) (α : ℝ) : Prop :=
  ∃ b > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    b * (n:ℝ)^(1/4-α) ≤ J n ∧ (J n:ℝ) ≤ B * (n:ℝ)^(1/4-α)

theorem Spacing.resolution {J : ℕ → ℕ} {α : ℝ} (hJ : Spacing J α)
    (h : 0 ≤ α) (h' : α ≤ 1/200) : ∃ r : Resolution, r.count = J := by
  obtain ⟨b,hb,B,_,ht⟩ := hJ
  refine ⟨⟨J,b,B,1/4-α,by linarith,by linarith,?_⟩,rfl⟩
  filter_upwards [ht,eventually_ge_atTop 1] with n ⟨hl,hu⟩ hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hj : (0:ℝ) < J n := lt_of_lt_of_le (by positivity) hl
  exact ⟨by exact_mod_cast hj, Ord.mono hn' (a := 1/4-α) ⟨hj.le,hu⟩ (by linarith),
    Ord.inv (by positivity) hb hl⟩

/-- The error of the pilot. -/
def err {n : ℕ} (f : ℝ → ℝ) (J : ℕ) (X : Fin n → ℝ) (x : ℝ) : ℝ := splinePilot J X x - f x

/-- The bound in `rho_tail`. -/
def tailSum (n b R V s t : ℝ) : ℝ :=
  16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) / (n ^ 2) ^ 4 / t ^ 4 +
  (4 * (9 * b ^ 2) ^ 2 / n ^ 2 + 12 * (3 * b) ^ 2 * (9 * b ^ 2) / n ^ 3) / (n * t) ^ 4 +
  (4 * V ^ 2 / n ^ 2 + 12 * s ^ 2 * V / n ^ 3) / t ^ 4

theorem tailSum_ord {Kb KR KV Ks : ℝ} : ∃ K : ℝ, ∀ {n b R V s t : ℝ}, 1 ≤ n → 0 < t →
    Ord n b Kb (1 / 6 + 1 / 100) → Ord n R KR (1 / 12 + 2 / 100) → Ord n V KV (-(11 / 12) + 2 / 100) →
    Ord n (s ^ 2) Ks (-(7 / 12) + 1 / 100) → Ord n t⁻¹ 4 (5 / 6 + 1 / 100) →
    Ord n (tailSum n b R V s t) K (-(42 / 100)) := by
  refine ⟨?_, fun {n b R V s t} hn ht hb hR hV hs hT => ?_⟩
  rotate_left
  · have h0 : 0 < n := by linarith
    have e : tailSum n b R V s t =
        (16384 * R ^ 2 * n⁻¹ ^ 4 + 49152 * (b ^ 2 * R) * n⁻¹ ^ 5) * t⁻¹ ^ 4 +
        (324 * b ^ 4 * n⁻¹ ^ 2 + 972 * b ^ 4 * n⁻¹ ^ 3) * (n⁻¹ ^ 4 * t⁻¹ ^ 4) +
        (4 * V ^ 2 * n⁻¹ ^ 2 + 12 * (s ^ 2 * V) * n⁻¹ ^ 3) * t⁻¹ ^ 4 := by
      rw [tailSum]; field_simp; ring
    have hi : Ord n n⁻¹ 1 (-1) := by simpa using Ord.inv h0 one_pos (x := n) (a := 1) (by simp)
    have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
    rw [e]
    have t4 := hT.pow h0 4
    have a1 := (((k 16384 (by norm_num)).mul h0 (hR.pow h0 2)).mul h0 (hi.pow h0 4)).mul h0 t4
    have a2 := (((k 49152 (by norm_num)).mul h0 ((hb.pow h0 2).mul h0 hR)).mul h0 (hi.pow h0 5)).mul h0 t4
    have a3 := (((k 324 (by norm_num)).mul h0 (hb.pow h0 4)).mul h0 (hi.pow h0 2)).mul h0
      ((hi.pow h0 4).mul h0 t4)
    have a4 := (((k 972 (by norm_num)).mul h0 (hb.pow h0 4)).mul h0 (hi.pow h0 3)).mul h0
      ((hi.pow h0 4).mul h0 t4)
    have a5 := (((k 4 (by norm_num)).mul h0 (hV.pow h0 2)).mul h0 (hi.pow h0 2)).mul h0 t4
    have a6 := (((k 12 (by norm_num)).mul h0 (hs.mul h0 hV)).mul h0 (hi.pow h0 3)).mul h0 t4
    simp only [add_mul]
    exact ((a1.add hn a2 (c := -(42 / 100)) (by norm_num) (by norm_num)).add hn
      (a3.add hn a4 (c := -(42 / 100)) (by norm_num) (by norm_num)) le_rfl le_rfl).add hn
      (a5.add hn a6 (c := -(42 / 100)) (by norm_num) (by norm_num)) le_rfl le_rfl

/-- The tail for one m on the menu. -/
theorem rho_menu_scaled_of_resolution (hf : UnitH1 f f') (h : Slope v (slopeEnergy f') C) (hp : Prim f v) (r : Resolution) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ z : ℝ, 1 ≤ z → sampleLaw f n {X | Inside X ∧
      z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) < |rho f m (err f (r.count n) X) X|} ≤
      ENNReal.ofReal (K * (n:ℝ) ^ (-(42 / 100) : ℝ) / z^4) := by
  obtain ⟨F, hF1, hF⟩ := hf.bounded
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have hC := h.pos
  have hF0 : 0 ≤ F := by linarith
  set A := slopeEnergy f'
  -- constants of the orders
  obtain ⟨K, hK⟩ := tailSum_ord (Kb := 7 * r.hi ^ 2 * 1) (KR := F * (48 * r.hi ^ 3 * 1 ^ 2))
    (KV := F * (98 * C * r.lo⁻¹ * 1 ^ 2)) (Ks := 98 * C * r.lo⁻¹ * 1)
  refine ⟨K, ?_⟩
  have hB := ord_small (12 * r.hi ^ 3 * 1 ^ 2 + √(A * 1) * (7 * r.hi ^ 2 * 1) +
    (√(98 * C * r.lo⁻¹ * 1) + √(A * 1))) (a := 1 / 12 + 2 / 100) (b := 1 / 6 - 1 / 100) (ε := 1 / 4)
    (by norm_num) (by norm_num)
  filter_upwards [r.bounds, menu_ord,
    menu_ge (by norm_num : (1/3-1/200:ℝ) < 1/3) 1, eventually_ge_atTop 1, hB] with n ⟨hJ0, hJ, hJi⟩ h2 hmi' h3 hB m hm z hz
  have hz0 : 0 < z := by linarith
  obtain ⟨hm0, hmu, hmi⟩ := h2 m hm
  have hn : (0:ℝ) < n := by exact_mod_cast h3
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h3
  change 0 < r.count n at hJ0
  change Ord n (r.count n : ℝ) r.hi (1 / 4) at hJ
  have hmi' : Ord n (m:ℝ)⁻¹ 1 (-(1/3-1/200)) := by
    simpa using Ord.inv hn one_pos (hmi' m hm)
  have hlo := r.lower
  set J := r.count n
  have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
  have ob : Ord n (7 * J ^ 2 / m : ℝ) (7 * r.hi ^ 2 * 1) (1 / 6 + 1 / 100) := by
    rw [div_eq_mul_inv]
    exact (((k 7 (by norm_num)).mul hn (hJ.pow hn 2)).mul hn hmi).mono hn1 (by norm_num)
  have oR : Ord n (F * (48 * J ^ 3 / m ^ 2) : ℝ) (F * (48 * r.hi ^ 3 * 1 ^ 2)) (1 / 12 + 2 / 100) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact ((k F hF0).mul hn (((k 48 (by norm_num)).mul hn (hJ.pow hn 3)).mul hn (hmi.pow hn 2))).mono
      hn1 (by norm_num)
  have oV : Ord n (F * (98 * C / J / m ^ 2) : ℝ) (F * (98 * C * r.lo⁻¹ * 1 ^ 2)) (-(11 / 12) + 2 / 100) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    exact ((k F hF0).mul hn (((k (98 * C) (by positivity)).mul hn hJi).mul hn (hmi'.pow hn 2))).mono
      hn1 (by norm_num; linarith)
  have os : Ord n (98 * C / J / m : ℝ) (98 * C * r.lo⁻¹ * 1) (-(7 / 12) + 1 / 100) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (((k (98 * C) (by positivity)).mul hn hJi).mul hn hmi').mono hn1 (by norm_num; exact hlo)
  have oA : Ord n (A / m : ℝ) (A * 1) (-(1 / 3) + 1 / 100) := by
    rw [div_eq_mul_inv]; exact ((k A hA.le).mul hn hmi).mono hn1 (by norm_num)
  have oJ : Ord n (12 * J ^ 3 / m ^ 2 : ℝ) (12 * r.hi ^ 3 * 1 ^ 2) (1 / 12 + 2 / 100) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact (((k 12 (by norm_num)).mul hn (hJ.pow hn 3)).mul hn (hmi.pow hn 2)).mono hn1 (by norm_num)
  set t := (1 / 4 : ℝ) * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have oT : Ord n t⁻¹ 4 (5 / 6 + 1 / 100) := by
    have := Ord.inv hn (by norm_num : (0:ℝ) < 1 / 4) (x := t) (a := -(5 / 6 + 1 / 100)) le_rfl
    rw [neg_neg] at this
    simpa using this
  have oB := hB _ (((oJ.add hn1 (((oA.sqrt hn).mul hn ob)) (c := 1 / 12 + 2 / 100) le_rfl (by norm_num)).add
    hn1 ((os.sqrt hn).add hn1 (oA.sqrt hn) (c := 1 / 12 + 2 / 100) (by norm_num) (by norm_num))
    le_rfl le_rfl))
  have hsq : √(98 * C / J / m) ^ 2 = 98 * C / J / m := sq_sqrt (by positivity)
  have oE := hK hn1 ht0 ob oR oV (s := √(98 * C / J / m)) (by rw [hsq]; exact os) oT
  have key := rho_tail hf hF h hp hJ0 hm0 (n := n) (by exact_mod_cast hn) (mul_pos hz0 ht0) rfl rfl rfl rfl rfl
  refine (measure_mono ?_).trans (key.trans ?_)
  · rintro X ⟨hX, hlt⟩
    refine ⟨hX, lt_of_le_of_lt ?_ hlt⟩
    have h5 : 1 / 4 * (n:ℝ) ^ (1 / 6 - 1 / 100 : ℝ) / n = t := by
      rw [ht, mul_div_assoc, ← rpow_sub_one hn.ne']; norm_num
    have h6 := div_le_div_of_nonneg_right oB hn.le
    rw [h5] at h6
    have : (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) = 4 * t := by rw [ht]; ring
    rw [this]
    linarith only [h6, mul_le_mul_of_nonneg_right hz ht0.le]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (div_le_div_of_nonneg_right oE.2 (by positivity))
    unfold tailSum
    exact le_of_eq (by simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]; ring)

/-- The tail for one m on the menu. -/
theorem rho_menu_scaled (hf : UnitH1 f f') (h : Slope v (slopeEnergy f') C) (hp : Prim f v) (hc : 0 < c) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ z : ℝ, 1 ≤ z → sampleLaw f n {X | Inside X ∧
      z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) < |rho f m (err f (cells c n) X) X|} ≤
      ENNReal.ofReal (K * (n:ℝ) ^ (-(42 / 100) : ℝ) / z^4) :=
  rho_menu_scaled_of_resolution hf h hp (standard hc)

/-- The tail for one m on the menu. -/
theorem rho_menu (hf : UnitH1 f f') (h : Slope v (slopeEnergy f') C) (hp : Prim f v) (hc : 0 < c) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, sampleLaw f n {X | Inside X ∧
      (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) < |rho f m (err f (cells c n) X) X|} ≤
      ENNReal.ofReal (K * (n:ℝ) ^ (-(42 / 100) : ℝ)) := by
  obtain ⟨K,hK⟩ := rho_menu_scaled hf h hp hc
  refine ⟨K, ?_⟩
  filter_upwards [hK] with n hn m hm
  simpa using hn m hm 1 le_rfl

/-- Uniform fourth-power tail for the maximum over the candidate counts. -/
theorem rho_max_tail_of_resolution (hf : UnitDensity f f') (r : Resolution) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, 1 ≤ z →
      sampleLaw f n {X | ¬ (Inside X → ∀ m ∈ menu n,
        |rho f m (err f (r.count n) X) X| ≤ z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ))} ≤
        ENNReal.ofReal (K * (n:ℝ)^(-(7/100):ℝ) / z^4) := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  obtain ⟨K,hK⟩ := rho_menu_scaled_of_resolution hf.toUnitH1 h hp r
  refine ⟨|K|, abs_nonneg K, ?_⟩
  filter_upwards [hK, menu_ord, eventually_ge_atTop 1] with n h2 h3 h4 z hz
  have hz0 : 0 < z := by linarith
  have hn : (0:ℝ) < n := by exact_mod_cast h4
  have hcard : ((Noise.menuF n).card : ℝ) ≤ (n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ) := by
    have hsub : Noise.menuF n ⊆ Finset.Icc 1 ⌊(n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ)⌋₊ := fun m hm => by
      obtain ⟨⟨a, _⟩, b⟩ := Noise.mem_menuF.mp hm
      have := (h3 m b).2.1.2
      rw [one_mul] at this
      exact Finset.mem_Icc.mpr ⟨a, Nat.le_floor this⟩
    calc _ ≤ ((⌊(n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := by
          have := Finset.card_le_card hsub
          rw [Nat.card_Icc, Nat.add_sub_cancel] at this
          exact_mod_cast this
      _ ≤ _ := Nat.floor_le (by positivity)
  have hun : {X : Fin n → ℝ | ¬ (Inside X → ∀ m ∈ menu n,
      |rho f m (err f (r.count n) X) X| ≤ z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ))} ⊆
      ⋃ m ∈ Noise.menuF n, {X | Inside X ∧ z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) <
        |rho f m (err f (r.count n) X) X|} := by
    intro X hX
    simp only [mem_ofPred_eq, Classical.not_imp, not_forall, not_le] at hX
    obtain ⟨hI, m, hm, hlt⟩ := hX
    have h0 := (h3 m hm).1
    have hmn : m ≤ n := by
      have := (h3 m hm).2.1.2
      rw [one_mul] at this
      have h5 : (n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ) ≤ n := by
        calc _ ≤ (n:ℝ) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by exact_mod_cast h4) (by norm_num)
          _ = n := rpow_one _
      exact_mod_cast this.trans h5
    exact mem_iUnion₂.mpr ⟨m, Noise.mem_menuF.mpr ⟨⟨h0, hmn⟩, hm⟩, hI, hlt⟩
  refine (measure_mono hun).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun m hm => (h2 m (Noise.mem_menuF.mp hm).2 z hz).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (by positivity)))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ ≤ (n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ) * (|K| * (n:ℝ) ^ (-(42 / 100) : ℝ)) := by gcongr
    _ = |K| * (n:ℝ) ^ (1 / 3 + 1 / 100 + -(42 / 100) : ℝ) := by
        rw [rpow_add hn (1 / 3 + 1 / 100) (-(42 / 100))]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast h4)
      (by norm_num)) (abs_nonneg _)

/-- Uniform fourth-power tail for the maximum over the candidate counts. -/
theorem rho_max_tail (hf : UnitDensity f f') (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, 1 ≤ z →
      sampleLaw f n {X | ¬ (Inside X → ∀ m ∈ menu n,
        |rho f m (err f (cells c n) X) X| ≤ z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ))} ≤
        ENNReal.ofReal (K * (n:ℝ)^(-(7/100):ℝ) / z^4) :=
  rho_max_tail_of_resolution hf (standard hc)

/-- **On the whole menu.** -/
theorem rho_likely (hf : UnitDensity f f') (hc : 0 < c) : Likely f fun n X => ∀ m ∈ menu n,
    |rho f m (err f (cells c n) X) X| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) := by
  obtain ⟨K, _, hK⟩ := rho_max_tail hf hc
  have h1 : Likely f fun n X => Inside X → ∀ m ∈ menu n,
      |rho f m (err f (cells c n) X) X| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) := by
    refine tendsto_measure_of_le (u := fun n : ℕ => K * (n:ℝ) ^ (-(7 / 100) : ℝ)) ?_ ?_
    · have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7 / 100)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using this.const_mul K
    · filter_upwards [hK] with n hn
      simpa using hn 1 le_rfl
  refine ((h1.and (likely_inside hf.toUnitH1))).mono (.of_forall fun n X hX => hX.1 hX.2)

end OracleCount.RegularSecond.Spline
